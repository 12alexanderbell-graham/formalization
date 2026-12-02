#!/usr/bin/env bash
# Run pin_drift.sh on every distinct Readings module of validation/external_replays.txt (openai/math lines),
# this run's three families first; resumable (a written report is skipped).
cd "$(git rev-parse --show-toplevel)"
D=runs/2026-12-02T0028Z/drift
{ printf '%s\n' "Readings.sidorenko=runs/2026-11-27T1828Z/O/sidorenko/closure/Readings.lean" \
    "Readings.barnette=runs/2026-11-27T1828Z/O/barnette/closure/Readings.lean" \
    "Readings.immersion=runs/2026-11-27T1828Z/O/immersion/closure/Readings.lean" \
    "Readings.ptf=runs/2026-12-02T0028Z/O/ptf/closure/Readings.lean" \
    "Readings.lpdim=runs/2026-12-02T0028Z/O/lpdim/closure/Readings.lean" \
    "Readings.sparsecut=runs/2026-12-02T0028Z/O/sparsecut/closure/Readings.lean" \
    "Readings.halving=runs/2026-12-02T0028Z/O/halving/closure/Readings.lean" \
    "Readings.burnside=runs/2026-12-02T0028Z/O/burnside/closure/Readings.lean" \
    "Readings.foulkes=runs/2026-12-02T0028Z/O/foulkes/closure/Readings.lean"
  grep "openai/math.git" validation/external_replays.txt | tr ' ' '\n' | grep '^Readings\.' ; } | awk '!seen[$0]++' |
while read -r e; do
  f=${e#*=}; key=$(echo "$f" | sed 's|^runs/||; s|/closure/Readings.lean$||; s|/reading.lean$||; s|[/]|_|g')
  [ -s "$D/$key.md" ] && continue
  timeout 1200 bash scripts/external/pin_drift.sh /home/claude/ext/math/lean "$e" "$D/$key.md" >> "$D/sweep.log" 2>&1 || echo "FAILED $e" >> "$D/sweep.log"
done
echo SWEEPDONE >> "$D/sweep.log"
