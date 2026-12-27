#!/usr/bin/env python3
"""Inventory and display logical endpoints of leanexport format 3.1.0.

Standard library only. All indices and binder depths below come from
the export. The display does not use Lean or a pretty-printer's choice
of bound names. Type checking is done separately by check-exports.sh.
"""
import argparse
from array import array
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
BUNDLED = HERE / "exports" / "universal.ndjson.xz"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = [
    "Universal.Paper.theorem1", "Universal.Paper.theorem2",
    "Universal.Paper.proposition1", "Universal.Paper.proposition2",
    "Universal.Paper.original", "Universal.Paper.rigid_minimum", "Universal.Request.rigid_iff",
    "Universal.Paper.finite_area_one", "Universal.Paper.minimum_areas",
    "Universal.Article.by_program", "Universal.Article.diagonal",
    "Universal.Article.finite_necessary", "Universal.Article.construction",
    "Universal.RAM.program", "Universal.RAM.Executes.unique",
    "Universal.RAM.Steps.costed_eq", "Universal.Alg.proposition_two",
    "Universal.finite_packing", "Universal.orthogonal_packing",
    "Universal.main", "Universal.least_area", "Universal.three_tests",
] + ["Universal.Lemmas.lemma" + str(i) for i in range(1, 15)]
DEFINITIONS = [
    "Universal.Article." + x for x in
    ("rectangle", "placed", "Fits", "UniversalBox", "Test", "Realizes", "BoundFor")
] + ["Universal.RAM.Executes", "Universal.Request.Original",
     "Universal.Request.RigidPacking", "Universal.Request.AllFinite"]
DEFAULT = DEFINITIONS[:5] + MAIN[:4] + DEFINITIONS[5:]


def check(condition, why):
    if not condition:
        raise ValueError(why)


def roots(path):
    items = path.read_text(encoding="utf-8").splitlines()
    check(items and all(s.startswith("Universal.") and not re.search(r"\s", s)
                        for s in items), "invalid export target")
    check(len(items) == len(set(items)), "repeated export target")
    return set(items)


class Records:
    """Keep file offsets for expressions and parse only the ones requested."""

    def __init__(self, data):
        self.data = data
        self.offsets = array("Q")
        self.names = {0: ""}
        self.decls = {}
        self.levels = {0: 0}
        self.kinds = Counter()
        self.axioms = set()
        self.metadata = None
        self._scan()

    def _register(self, kind, rec):
        key = self.names[rec["name"]]
        check(key not in self.decls, "ambiguous declaration " + key)
        check(not rec.get("isUnsafe") and rec.get("safety", "safe") == "safe",
              "unexpected safety setting for " + key)
        self.kinds[kind] += 1
        self.decls[key] = (kind, rec)
        if kind == "axiom":
            self.axioms.add(key)

    def _scan(self):
        data = self.data
        index = re.compile(rb'"ie":(\d+)')
        pos = 0
        while pos < len(data):
            stop = data.index(b"\n", pos)
            expr = index.search(data, pos, stop)
            if expr is not None:
                check(int(expr[1]) == len(self.offsets), "expression sequence")
                self.offsets.append(pos)
            else:
                row = json.loads(data[pos:stop])
                if "in" in row:
                    part = row.get("str", row.get("num"))
                    base = self.names[part["pre"]]
                    atom = part["str"] if "str" in part else str(part["i"])
                    self.names[row["in"]] = base + ("." if base else "") + atom
                elif "il" in row:
                    self.levels[row["il"]] = row
                elif "inductive" in row:
                    for field in ("types", "ctors", "recs"):
                        for item in row["inductive"][field]:
                            self._register(field, item)
                elif "meta" in row:
                    check(pos == 0, "metadata must come first")
                    self.metadata = row["meta"]
                else:
                    check(len(row) == 1, "unexpected declaration record")
                    kind, decl = next(iter(row.items()))
                    check(kind in ("axiom", "quot", "def", "thm", "opaque"),
                          "unknown record kind " + kind)
                    self._register(kind, decl)
            pos = stop+1
        check(self.metadata and self.metadata["format"]["version"] == "3.1.0", "format")
        check(self.metadata["lean"]["githash"] ==
              "0b77e12952ad39077d80d8bd6b66d601f225c321", "Lean revision")
        check(self.axioms == ALLOWED, "unexpected axiom set " + repr(self.axioms))

    def verify(self, expected):
        missing = expected.difference(self.decls)
        check(not missing, "missing roots " + repr(sorted(missing)[:10]))
        for key in MAIN + DEFINITIONS:
            check(key in expected, "missing mandatory root " + key)
            kind, rec = self.decls[key]
            check(kind == ("thm" if key in MAIN else "def") and "value" in rec,
                  "missing proof or definition for " + key)
        print("Lean", self.metadata["lean"]["version"], "export", self.metadata["format"]["version"])
        print("Uncompressed SHA-256", sha256(self.data).hexdigest())
        print("Declaration records", sum(self.kinds.values()),
              "including inductive types, constructors and recursors")
        print("Roots present", len(expected), "including",
              sum(self.decls[k][0] == "thm" for k in expected), "theorems")
        print("Axioms", ", ".join(sorted(self.axioms)))

    @lru_cache(maxsize=8192)
    def expr(self, i):
        start = self.offsets[i]
        row = json.loads(self.data[start:self.data.index(b"\n", start)])
        check(row["ie"] == i, "expression offset")
        return row

    def term(self, i, depth=0):
        e = self.expr(i)
        if "bvar" in e:
            check(0 <= e["bvar"] < depth, "unbound variable")
            return "x" + str(depth-1-e["bvar"])
        if "sort" in e:
            return "Sort@" + str(e["sort"])
        if "const" in e:
            c = e["const"]
            return self.names[c["name"]]
        if "natVal" in e:
            return str(e["natVal"])
        if "strVal" in e:
            return json.dumps(e["strVal"], ensure_ascii=False)
        if "proj" in e:
            p = e["proj"]
            return ("proj", self.names[p["typeName"]], str(p["idx"]),
                    self.term(p["struct"], depth))
        if "app" in e:
            args = []
            while "app" in e:
                args.append(self.term(e["app"]["arg"], depth))
                i = e["app"]["fn"]
                e = self.expr(i)
            return (self.term(i, depth), *reversed(args))
        for tag in ("lam", "forallE", "letE"):
            if tag in e:
                q = e[tag]
                items = [tag, "x"+str(depth), self.term(q["type"], depth)]
                if tag == "letE":
                    items.append(self.term(q["value"], depth))
                return (*items, self.term(q["body"], depth+1))
        raise ValueError("cannot display " + str(e))

    def print_term(self, name):
        kind, rec = self.decls[name]
        which = "value" if kind == "def" else "type"
        print("\n" + kind, name, "(" + which + ")")
        print(layout(self.term(rec[which])))


def layout(node, level=0):
    if isinstance(node, str):
        return node
    inline = "(" + " ".join(layout(c, -100000) for c in node) + ")"
    if level + len(inline) <= 108:
        return inline
    br = "\n" + " " * (level+2)
    if node[0] in ("lam", "forallE", "letE"):
        return ("(" + node[0] + " " + node[1] + " " + layout(node[2], level+12)
                + br + br.join(layout(c, level+2) for c in node[3:]) + ")")
    return "(" + layout(node[0], level+1) + br + br.join(layout(c, level+2) for c in node[1:]) + ")"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?", default=BUNDLED)
    parser.add_argument("--roots", type=Path, default=HERE/"exports"/"roots.txt")
    parser.add_argument("--show", nargs="+", metavar="NAME", help="specific declaration names")
    parser.add_argument("--summary", action="store_true", help="skip the expression display")
    parser.add_argument("--unpack", type=Path, help="write a new uncompressed file for replay")
    args = parser.parse_args()
    if args.path.suffix == ".xz":
        with lzma.open(args.path, "rb") as f:
            data = f.read()
    else:
        data = args.path.read_bytes()
    rec = Records(data)
    rec.verify(roots(args.roots))
    if args.unpack:
        with args.unpack.open("xb") as f:
            f.write(data)
    if not args.summary:
        print("Binder names x0, x1, ... use actual de Bruijn indices.")
        print("All term arguments are explicit. Sort@ gives the level ID.")
        print("Universe instantiations of constants are omitted.")
        for name in (args.show or DEFAULT):
            rec.print_term(name)


if __name__ == "__main__":
    main()
