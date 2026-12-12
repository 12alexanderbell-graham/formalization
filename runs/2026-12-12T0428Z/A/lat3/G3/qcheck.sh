#!/usr/bin/env bash
# One-file check for the parallel writers of run 2026-12-12T0428Z (from run 2026-12-11T2228Z) (pattern of auditor 2028Z's kcheck.sh, annex LIV):
# compiles ONE file of this folder against /home/claude/lat-work, which holds every G3 module as committed (stubs) and is not rebuilt while the writers run (every QA module as committed
# with its stubs, plus Anthropic's PaperDefs and Readings.Lat3A, Closure.GatesA), so writers never see each other's
# half-written files. Two compile slots shared with qa_build.py (flock). Usage: qcheck.sh <File>.lean
set -uo pipefail
f=$(readlink -f "$1"); m=$(basename "$f" .lean)
LAT=/home/claude/outside/z23/lattices
LP=$(cat /home/claude/lat-work/.leanpath)
out=$(mktemp -d)
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH
export LEAN_PATH=/home/claude/lat-work:$LP
mkdir -p "$out/G3"; cp "$f" "$out/G3/$m.lean"
cmd=(lean -DautoImplicit=false --root="$out" -o "$out/G3/$m.olean" "$out/G3/$m.lean")
flock -n -E 200 /tmp/lat-compile-slot1 "${cmd[@]}" > "$out/log" 2>&1; rc=$?
if [ $rc -eq 200 ]; then flock /tmp/lat-compile-slot2 "${cmd[@]}" > "$out/log" 2>&1; rc=$?; fi
grep -v deprecated "$out/log" | head -150
n=$(grep -c "declaration uses .sorry." "$out/log")
echo "== qcheck $m: exit $rc, sorry warnings $n"
rm -rf "$out"
