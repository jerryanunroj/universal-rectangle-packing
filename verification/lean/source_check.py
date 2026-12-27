#!/usr/bin/env python3
"""Check module coverage and the reproducible inputs to replay."""
import argparse
from pathlib import Path
import re
import subprocess
import json

BASE = Path(__file__).resolve().parent


def require(v, msg):
    if not v:
        raise SystemExit(msg)


def module(p):
    return ".".join(p.relative_to(BASE).with_suffix("").parts)


def inspect():
    files = sorted((BASE / "Universal").rglob("*.lean"))
    files.extend(BASE / (x+".lean") for x in ("Universal", "Paper", "Lemmas"))
    mods = {module(f): f for f in files}
    seen, external = set(), set()
    todo = ["Universal"]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        source = mods[m].read_text(encoding="utf-8")
        # A hygiene check only. The axiom audit and kernel replay are separate.
        forbidden = (r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|"
                     r"extern|run_cmd|run_tac|addDecl|partial|opaque|trustCompiler)\b")
        bad = re.findall(forbidden, source)
        require(not bad, m + " contains " + repr(bad))
        for dep in re.findall(r"^import\s+(\S+)", source, re.M):
            if dep.startswith("Mathlib."):
                external.add(dep)
            else:
                require(dep in mods, f"Unrecognized import {dep} from {m}")
                todo.append(dep)
    require(seen == set(mods), "Unimported source modules " + repr(sorted(set(mods)-seen)))
    expected = (BASE/"imports.txt").read_text().splitlines()
    require(sorted(external) == expected, "Direct Mathlib imports differ from imports.txt")
    print(f"All {len(mods)} proof modules reachable, {len(external)} direct Mathlib imports")
    return seen


def revisions():
    manifest = json.loads((BASE/"lake-manifest.json").read_text())
    for p in manifest["packages"]:
        path = BASE / manifest["packagesDir"] / p["name"]
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        require(rev == p["rev"], f"Unexpected revision of {p['name']} at {rev}")
        diff = subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=path)
        require(diff.returncode == 0, "Modified dependency " + p["name"])
    print("Git revisions and tracked files match for all", len(manifest["packages"]), "dependencies")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--replay-log", type=Path)
    ap.add_argument("--revisions", action="store_true")
    args = ap.parse_args()
    mods = inspect()
    if args.revisions:
        revisions()
    if args.replay_log:
        lines = args.replay_log.read_text(encoding="utf-8").splitlines()
        replayed = [s.removeprefix("replaying ") for s in lines if s.startswith("replaying ")]
        missing = mods.difference(replayed)
        extra = set(replayed).difference(mods)
        require(not missing and not extra and len(replayed) == len(mods),
                f"Kernel module mismatch, missing {sorted(missing)}, extra {sorted(extra)}")
        print(f"Lean kernel replay covered all {len(mods)} source modules")


if __name__ == "__main__":
    main()
