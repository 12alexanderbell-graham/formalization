#!/usr/bin/env bash
# Run lib_hedge_scan.sh over the unexpired build artifacts of the listed manifest lines (run 2026-12-18T0827Z).
cd /home/claude/formalization
out=runs/2026-12-18T0827Z/hedge/scan.txt
for line in "$@"; do
  mod=$(grep "^$line |" validation/external_replays.txt | head -1 | awk -F' [|] ' '{print $5}')
  d=/home/claude/art/hs/$line
  echo "== $line ($mod)" >> $out
  if [ ! -d "$d/lib/lean" ]; then timeout 900 scripts/external/fetch_build.sh "$line" "$d" > /dev/null 2>&1 || { echo "no build (fetch failed or expired)" >> $out; rm -rf "$d"; continue; }; fi
  PIN=/home/claude/pin_oai ART=$d timeout 1200 scripts/external/lib_hedge_scan.sh "$mod" >> $out 2>&1 || echo "(scan exit $?)" >> $out
  rm -rf "$d"
done
echo "== DONE" >> $out
