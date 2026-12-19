#!/usr/bin/env bash
# Planted control for drift_audit.py (run 2026-12-19T1627Z, annex LIV): a newer report for a DONE row's reading
# (O41, Readings.Hadwiger) listing a name classified `changed` (IsMulTorsionFree) and an unclassified name must put O41
# under DONE ROWS WITH OPEN DRIFT. Works on a scratch copy; the repository is not touched.
set -euo pipefail
root="$(git rev-parse --show-toplevel)"; cd "$root"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/scripts/external" "$T/validation"
cp scripts/external/drift_audit.py scripts/external/done_audit.py "$T/scripts/external/"
cp validation/external_replays.txt validation/EXTERNAL_O.md validation/ROW_CLAIMS.txt validation/ADJUDICATED.txt "$T/validation/"
for d in runs/*/drift; do mkdir -p "$T/$d"; cp -r "$d/." "$T/$d/"; done
grep -oE 'runs/[^ ]+\.lean' validation/external_replays.txt | sort -u | while read -r f; do
  [ -f "$f" ] && { mkdir -p "$T/$(dirname "$f")"; cp "$f" "$T/$f"; }; done
(cd "$T" && git init -q)
L=$(grep "^O-hadwiger " validation/external_replays.txt | grep -oE 'Readings\.[A-Za-z0-9_]+=[^ ]+' | head -1)
mkdir -p "$T/runs/2099-01-01T0000Z/drift"
printf '# Pin drift: %s (%s)\n\nDirect differences (read each before a closure of these readings counts at the pin):\n\n- `IsMulTorsionFree` (x)\n- `Planted.newName` (y)\n\nDepth 2 differences: none\n' \
  "${L%%=*}" "${L#*=}" > "$T/runs/2099-01-01T0000Z/drift/control.md"
before=$(python3 scripts/external/drift_audit.py | grep -c '^  O41:' || true)
out=$(python3 "$T/scripts/external/drift_audit.py")
echo "$out" | grep -q '^  O41: O-hadwiger:Readings.Hadwiger CHANGED' && [ "$before" = 0 ] \
  && echo "PASS: planted drift on O41 flagged (and O41 not flagged without it)" \
  || { echo "FAIL: control not flagged"; echo "$out" | head; exit 1; }
