#!/usr/bin/env bash
# Cold-build ONE module's .olean into a work dir that already holds the oleans it imports (run 2026-12-09T1228Z,
# annex LIV).
#   scripts/external/mk_module.sh <dir> <Module.Name> <file.lean> [<pin dir>, default /home/claude/pin]
# Why: compile_closure.sh rebuilds the readings and every listed closure module on each call (one Mathlib load,
# about 4 minutes, per module), so a closure chain of nine modules cost ~40 minutes to re-check after a one-line
# change in its last module. Run 2026-12-09T1228Z's workers used an ad-hoc copy of this that cut its output at 40
# lines; deprecation warnings filled them and the `#print axioms` lines were lost. This prints every line except
# deprecation warnings and standard-axioms lines, then the exit code and a count of non-standard axioms lines.
set -uo pipefail
D=$1; MOD=$2; F=$3; PIN=${4:-/home/claude/pin}; REL=${MOD//.//}
LP=$(cd "$PIN" && PATH="$HOME/.elan/bin:$PATH" lake env printenv LEAN_PATH)
TC=$(cat "$PIN/lean-toolchain"); export PATH="$HOME/.elan/toolchains/$(echo "$TC" | sed 's|/|--|; s|:|---|')/bin:$PATH"
# Run 2026-12-09T1828Z (annex LIV): a relative <file.lean> that did not resolve made `cp` fail silently (no `set -e`), and
# the stale copy already in <dir> was compiled and reported as the current file (worker W15). Fail loudly instead.
mkdir -p "$D/$(dirname "$REL")"; rm -f "$D/$REL.olean" "$D/$REL.lean"
cp "$F" "$D/$REL.lean" || { echo "FAIL: cannot copy $F (pass an absolute path); nothing compiled"; exit 2; }
LEAN_PATH="$D:$LP" lean -DautoImplicit=false --root="$D" -o "$D/$REL.olean" "$D/$REL.lean" > "$D/$REL.log" 2>&1; rc=$?
grep -v "has been deprecated\|depends on axioms: \[propext, Classical.choice, Quot.sound\]\|depends on axioms: \[propext\]\|depends on axioms: \[propext, Quot.sound\]\|does not depend on any axioms" "$D/$REL.log"
nonstd=$(grep "depends on axioms" "$D/$REL.log" | grep -vc "\[propext, Classical.choice, Quot.sound\]\|\[propext\]\|\[propext, Quot.sound\]")
echo "exit $rc $MOD; olean: $([ -f "$D/$REL.olean" ] && echo yes || echo NO); axioms lines: $(grep -c 'depends on axioms' "$D/$REL.log"), non-standard: $nonstd (full log $D/$REL.log)"
