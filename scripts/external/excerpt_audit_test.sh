#!/usr/bin/env bash
# Planted control for excerpt_audit.py (run 2026-12-19T1827Z, annex LIV): a sweep record (families.tsv + gaps.txt)
# that names a DONE row must take that row off the NOT RUN list, and the row must be listed without it.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
row=O1
before=$(python3 scripts/external/excerpt_audit.py | sed -n 2p)
echo " $before " | grep -q " $row " || { echo "FAIL: $row (DONE, never swept) is not listed"; exit 1; }
d=runs/_excerpt_audit_test_$$/excerpt_gap
mkdir -p "$d"; trap 'rm -rf "runs/_excerpt_audit_test_$$"' EXIT   # a scratch folder this test made, removed by it
printf '%s\t000\tnone\tnone\n' "$row" > "$d/families.tsv"; printf '%s\tintro statements 0\tnot in excerpt 0\n' "$row" > "$d/gaps.txt"
after=$(python3 scripts/external/excerpt_audit.py | sed -n 2p)
echo " $after " | grep -q " $row " && { echo "FAIL: $row still listed after a planted sweep record"; exit 1; }
rm "$d/gaps.txt"
again=$(python3 scripts/external/excerpt_audit.py | sed -n 2p)
echo " $again " | grep -q " $row " || { echo "FAIL: a families.tsv without gaps.txt (no sweep output) counted as checked"; exit 1; }
echo "PASS: excerpt_audit_test ($row listed; unlisted with a sweep record; listed again without the sweep output)"
