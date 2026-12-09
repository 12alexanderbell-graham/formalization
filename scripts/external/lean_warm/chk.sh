#!/bin/bash
# Check a file with the warm server of scripts/external/lean_warm/lsp.py (run 2026-12-09T0428Z, annex LIV).
# usage: chk.sh <work dir> <file.lean> [max seconds, default 550] [lines, default 60]
G=$1; cp "$2" "$G/cur.lean.new" && mv "$G/cur.lean.new" "$G/cur.lean"; : > /dev/null
for i in $(seq 1 $(( ${3:-550} * 2 ))); do
  if [ -f "$G/cur.out" ] && [ "$G/cur.out" -nt "$G/cur.lean" ]; then grep -v "^.*info: \(propext\|'\)" "$G/cur.out" | head -${4:-60}; exit 0; fi
  sleep 0.5
done
echo TIMEOUT
