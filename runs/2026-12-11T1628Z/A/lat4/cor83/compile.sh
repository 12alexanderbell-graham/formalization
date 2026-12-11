#!/usr/bin/env bash
# Compile ONE module into /home/claude/lat-work against the A-lat-papers2to4 replay build (artifact of run 48818586935,
# unpacked by scripts/external/fetch_build.sh into /home/claude/art/lat) and the pin env /home/claude/pin-lat.
# Two compile slots (flock): at most two compiles at a time on this 2-core, 7 GB machine. Run 2026-12-11T1628Z.
#   compile.sh Cor83.<Name> <absolute path of the .lean file>
set -uo pipefail
MOD=$1; F=$2; W=/home/claude/lat-work; REL=${MOD//.//}
LP=$(cat /home/claude/lat-work/.leanpath)
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH"
mkdir -p "$W/$(dirname "$REL")"; rm -f "$W/$REL.olean"
cp "$F" "$W/$REL.lean" || { echo "FAIL: cannot copy $F"; exit 2; }
run() { LEAN_PATH="$W:$LP" lean -DautoImplicit=false --root="$W" -o "$W/$REL.olean" "$W/$REL.lean" > "$W/$REL.log" 2>&1; }
export -f run; export W LP REL
flock -n -E 200 /tmp/lat-compile-slot1 bash -c run; rc=$?
if [ $rc = 200 ]; then flock /tmp/lat-compile-slot2 bash -c run; rc=$?; fi
grep -v "has been deprecated\|depends on axioms: \[propext, Classical.choice, Quot.sound\]\|depends on axioms: \[propext\]\|depends on axioms: \[propext, Quot.sound\]\|does not depend on any axioms" "$W/$REL.log" | head -150
echo "exit $rc $MOD; olean: $([ -f "$W/$REL.olean" ] && echo yes || echo NO); axioms lines: $(grep -c 'depends on axioms' "$W/$REL.log"), non-standard: $(grep 'depends on axioms' "$W/$REL.log" | grep -vc '\[propext, Classical.choice, Quot.sound\]\|\[propext\]\|\[propext, Quot.sound\]')"
