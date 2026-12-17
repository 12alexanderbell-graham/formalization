#!/usr/bin/env bash
# Test of heavy_gate.py (run 2026-12-17T2027Z): refuses at two active kernel-heavy runs, allows at one
# (light runs and finished heavy jobs do not count). Both directions, so a gate that always refuses fails too.
set -u
d="$(cd "$(dirname "$0")" && pwd)"; g="$d/../heavy_gate.py"; ok=1
python3 "$g" --fixture "$d/two_heavy.json" >/dev/null; [ $? = 1 ] && echo "PASS: two heavy runs REFUSED" || { echo "FAIL: two heavy runs not refused"; ok=0; }
python3 "$g" --fixture "$d/one_heavy.json" >/dev/null; [ $? = 0 ] && echo "PASS: one heavy run ALLOWED" || { echo "FAIL: one heavy run not allowed"; ok=0; }
python3 "$g" --fixture "$d/one_heavy.json" --max-runs 1 >/dev/null; [ $? = 1 ] && echo "PASS: limit 1 REFUSED" || { echo "FAIL: limit 1 not refused"; ok=0; }
[ $ok = 1 ]
