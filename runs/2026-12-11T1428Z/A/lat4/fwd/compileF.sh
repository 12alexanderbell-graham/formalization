#!/usr/bin/env bash
# Compile ONE module into /home/claude/lat-work (its imports must already be compiled there), two slots.
#   compileF.sh Fwd4.<Name>      (the file is runs/2026-12-11T1428Z/A/lat4/fwd/<Name>.lean)
set -uo pipefail
MOD=$1; NAME=${MOD#Fwd4.}; HERE="$(cd "$(dirname "$0")" && pwd)"; F="$HERE/$NAME.lean"
W=/home/claude/lat-work; REL=${MOD//.//}
LP=$(cat $W/.leanpath); export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH"
mkdir -p "$W/$(dirname "$REL")"; rm -f "$W/$REL.olean"; cp "$F" "$W/$REL.lean" || { echo "FAIL: no $F"; exit 2; }
run() { LEAN_PATH="$W:$LP" lean -DautoImplicit=false --root="$W" -o "$W/$REL.olean" "$W/$REL.lean" > "$W/$REL.log" 2>&1; }
flock -n -E 200 /tmp/lat-compile-slot1 bash -c "$(declare -f run); W=$W; LP='$LP'; REL=$REL; run"; rc=$?
if [ $rc = 200 ]; then flock /tmp/lat-compile-slot2 bash -c "$(declare -f run); W=$W; LP='$LP'; REL=$REL; run"; rc=$?; fi
grep -v "has been deprecated\|depends on axioms: \[propext, Classical.choice, Quot.sound\]\|depends on axioms: \[propext\]\|depends on axioms: \[propext, Quot.sound\]\|does not depend on any axioms" "$W/$REL.log" | head -150
echo "exit $rc $MOD; olean: $([ -f "$W/$REL.olean" ] && echo yes || echo NO); axioms lines: $(grep -c 'depends on axioms' "$W/$REL.log"), non-standard: $(grep 'depends on axioms' "$W/$REL.log" | grep -vc '\[propext, Classical.choice, Quot.sound\]\|\[propext\]\|\[propext, Quot.sound\]')"
