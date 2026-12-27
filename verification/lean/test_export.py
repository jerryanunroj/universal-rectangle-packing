"""Two negative controls for the proof export, using disposable copies only."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import lzma
import subprocess
import sys

sys.dont_write_bytecode = True
from inspect_export import BUNDLED, HERE, Records, check, roots

KEY = "Universal.Paper.theorem1"


def run(checker, path):
    return subprocess.run([checker, path], cwd=HERE, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def main():
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, text=True).strip()
    checker = Path(prefix)/"bin"/"con-leche"
    targets = roots(HERE/"exports"/"roots.txt")
    with lzma.open(BUNDLED, "rb") as f:
        data = f.read()
    inv = Records(data)
    inv.verify(targets)
    with TemporaryDirectory() as name:
        p = Path(name)/"control.ndjson"
        p.write_bytes(data)
        good = run(checker, p)
        check(good.returncode == 0 and "accepted" in good.stdout, good.stdout)
        print("PASS unmodified proof accepted")
        try:
            inv.verify(targets - {KEY})
        except ValueError as e:
            check(str(e) == "missing mandatory root " + KEY, str(e))
        else:
            raise RuntimeError("omitted root went undetected")
        print("PASS inventory rejected a list omitting " + KEY)

        # In this copy the theorem is its own proposed proof. The statement,
        # names, counts, preceding expressions and axiom set all stay fixed.
        kind, record = inv.decls[KEY]
        check(kind == "thm" and record["value"] != record["type"], "expected theorem")
        encode = lambda obj: json.dumps({"thm": obj}, separators=(",", ":")).encode() + b"\n"
        actual = encode(record)
        bad = encode(dict(record, value=record["type"]))
        check(data.count(actual) == 1, "could not locate the unique theorem record")
        altered = data.replace(actual, bad, 1)
        del inv, data
        with redirect_stdout(StringIO()):
            Records(altered).verify(targets)
        p.write_bytes(altered)
        wrong = run(checker, p)
        check(wrong.returncode != 0 and "type mismatch in theorem " + KEY in wrong.stdout,
              "expected a specific type error, got " + wrong.stdout)
        print("PASS con-leche rejected the changed proof at " + KEY)


if __name__ == "__main__":
    main()
