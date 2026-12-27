#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
stem=universal-rectangle-packing
mkdir -p .build
if ! latexmk -pdf -interaction=nonstopmode -file-line-error -halt-on-error -outdir=.build "$stem.tex" >.build/latexmk.log 2>&1; then
    tail -65 .build/latexmk.log >&2
    exit 1
fi
cp ".build/$stem.pdf" "$stem.pdf"
printf 'Built %s.pdf\n' "$stem"
grep -A1 -Ei 'Warning:|Overfull|Underfull|Missing character|(^! )|Output written on' ".build/$stem.log" || true
