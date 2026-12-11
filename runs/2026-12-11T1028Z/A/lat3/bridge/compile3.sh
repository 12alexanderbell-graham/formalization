#!/usr/bin/env bash
# Compile one bridge module with mk_module.sh, at most two compiles at a time on this 2-core, 7 GB machine
# (run 2026-12-11T1028Z: six writers share it; copied from run 0628Z's compile1.sh). Usage: compile3.sh <Module.Name> <absolute file>
L1=/tmp/bridge3_slot1.lock; L2=/tmp/bridge3_slot2.lock
run() { /home/claude/formalization/scripts/external/mk_module.sh /home/claude/lat-work "$1" "$2" /home/claude/pin-lat; }
exec 8>"$L1"; exec 9>"$L2"
while true; do
  if flock -n 8; then run "$1" "$2"; exit; fi
  if flock -n 9; then run "$1" "$2"; exit; fi
  sleep 5
done
