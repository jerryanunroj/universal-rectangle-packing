#!/usr/bin/env bash
# Rebuild, audit and replay every project module. The optional --fresh
# additionally rechecks the imported libraries from an empty environment.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--fresh) ;;
  *) echo "Usage: ./kernel-check.sh [--fresh]" >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || exit 2
py="${PYTHON:-python3}"
unset LEAN_PATH
export LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
bin="$(lean --print-prefix)/bin"
lake build Universal
"$py" source_check.py --revisions
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
"$bin/lean" -DautoImplicit=false Audit.lean > "$d/signatures"
cat "$d/signatures"
"$bin/lean" -DautoImplicit=false Dependencies.lean
"$bin/lean" -DautoImplicit=false Roots.lean > "$d/inventory"
head -3 "$d/inventory"
awk '/^ROOT /{print $2}' "$d/inventory" > "$d/roots"
test -s "$d/roots"
cmp exports/roots.txt "$d/roots"
echo "Replaying the compiled modules"
if ! "$bin/leanchecker" --verbose Universal Paper Lemmas >"$d/replay" 2>&1; then
    cat "$d/replay" >&2
    exit 1
fi
"$py" source_check.py --replay-log "$d/replay"
if [[ "${1:-}" == "--fresh" ]]; then
    echo "Replaying the full import closure in a fresh kernel environment"
    "$bin/leanchecker" --verbose --fresh Universal
fi
echo "Source and kernel checks passed"
