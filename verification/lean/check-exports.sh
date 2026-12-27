#!/usr/bin/env bash
# With --bundled, no Lake, Mathlib tree or local object files are used.
# With no argument, export the full list of roots from a source build.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--bundled) ;;
  *) echo "Usage: ./check-exports.sh [--bundled]" >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || exit 2
py="${PYTHON:-python3}"
unset LEAN_PATH
export LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
bin="$(lean --print-prefix)/bin"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
p="$d/proof.ndjson"
if [[ "${1:-}" == "--bundled" ]]; then
    "$py" inspect_export.py --summary --unpack "$p"
else
    lake build Universal
    "$py" source_check.py --revisions
    LEAN_PATH="$(lake env printenv LEAN_PATH)"
    export LEAN_PATH
    "$bin/lean" -DautoImplicit=false Roots.lean > "$d/inventory"
    head -3 "$d/inventory"
    awk '/^ROOT /{print $2}' "$d/inventory" > "$d/roots"
    test -s "$d/roots"
    cmp exports/roots.txt "$d/roots"
    list=()
    while IFS= read -r name; do list+=("$name"); done < "$d/roots"
    "$bin/leanexport" Universal -- "${list[@]}" > "$p"
    unset LEAN_PATH
    "$py" inspect_export.py "$p" --summary
fi
if [[ "${COMPARE_BUNDLE:-0}" == 1 ]]; then
    "$py" - "$p" <<'PY'
from pathlib import Path
import lzma,sys
with lzma.open("exports/universal.ndjson.xz","rb") as a, Path(sys.argv[1]).open("rb") as b:
    while True:
        x, y = a.read(1048576), b.read(1048576)
        if x != y:
            raise SystemExit("The exports differ")
        if not x:
            break
print("Byte-for-byte equality with the bundled proof")
PY
fi
echo "1/6 Nanoda"
"$bin/nanoda_bin" nanoda.json <"$p"
echo "2/6 Lean kernel"
"$bin/leanchecker" --from-export "$p"
echo "3/6 leanchecker-paranoid"
"$bin/leanchecker-paranoid" --from-export "$p"
echo "4/6 lean4lean"
"$bin/lean4lean" --import "$p"
echo "5/6 con-leche"
"$bin/con-leche" "$p"
echo "6/6 con-ron"
"$bin/con-ron" "$p"
echo "All six export checks passed"
if [[ -n "${SAVE_EXPORT:-}" ]]; then
    "$py" - "$p" "$SAVE_EXPORT" <<'PY'
from pathlib import Path
from shutil import copyfileobj
import sys
with Path(sys.argv[1]).open("rb") as src, Path(sys.argv[2]).open("xb") as dst:
    copyfileobj(src, dst, 1048576)
print("Saved checked uncompressed export to", sys.argv[2])
PY
fi
