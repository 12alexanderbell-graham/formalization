#!/usr/bin/env bash
# Compile ONE module into /home/claude/lat-work against Anthropic's lattices build (run 2026-12-11T1228Z writers; copied from runs/2026-12-11T0828Z/A/lat4/machineB/compileB.sh).
#   compileB.sh Rev4.<Name> <absolute path of the .lean file>
# At most two compiles run at once on this machine (flock on two slots). Prints errors/warnings except deprecations
# and standard-axioms lines, then the exit code and the number of non-standard axioms lines.
set -uo pipefail
MOD=$1; F=$2; W=/home/claude/lat-work; REL=${MOD//.//}
LP=$(cat /home/claude/lat-work/.leanpath)
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH"
mkdir -p "$W/$(dirname "$REL")"
cp "$F" "$W/$REL.lean.new" || { echo "FAIL: cannot copy $F"; exit 2; }
run() {
  mv "$W/$REL.lean.new" "$W/$REL.lean"; rm -f "$W/$REL.olean"
  LEAN_PATH="$W:$LP" timeout 2400 lean -DautoImplicit=false --root="$W" -o "$W/$REL.olean" "$W/$REL.lean" > "$W/$REL.log" 2>&1
}
while true; do
  for s in 1 2; do
    exec {fd}>/tmp/lat-compile-slot$s
    if flock -n $fd; then run; rc=$?; flock -u $fd
      grep -v "has been deprecated\|depends on axioms: \[propext, Classical.choice, Quot.sound\]\|depends on axioms: \[propext\]\|depends on axioms: \[propext, Quot.sound\]\|does not depend on any axioms" "$W/$REL.log" | head -150
      nonstd=$(grep "depends on axioms" "$W/$REL.log" | grep -vc "\[propext, Classical.choice, Quot.sound\]\|\[propext\]\|\[propext, Quot.sound\]")
      echo "exit $rc $MOD; olean: $([ -f "$W/$REL.olean" ] && echo yes || echo NO); axioms lines: $(grep -c 'depends on axioms' "$W/$REL.log"), non-standard: $nonstd (full log $W/$REL.log)"
      exit $rc
    fi
    exec {fd}>&-
  done
  sleep 3
done
