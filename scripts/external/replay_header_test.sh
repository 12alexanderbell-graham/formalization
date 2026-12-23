#!/usr/bin/env bash
# Control for two replay.sh step-0 fixes of run 2026-12-20T0227Z (OpenAI 25d68c071, run 50570988468):
#  (1) imports are read from the module header only: an "import of our choice ..." line inside a doc comment is no
#      import (it had made six fake packages and a BLOCKER);
#  (2) a dotted option of an outside lakefile.lean is written as a bare TOML key, so Lake passes a hierarchical name
#      (a quoted key made Lean refuse -D«backward.inferInstanceAs.wrap.reuseSubInstances»).
# Extracts step 0 from replay.sh and runs it and lakefile_conf.py on planted projects; no Lean or network needed.
#  (3), (4) run 2026-12-20T0427Z: moreLeanArgs/weakLeanArgs, typed values, unreadable forms FAIL, per-library options.
set -u
H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); fail=0
awk '/^python3 - "\$SRC" "\$WORK" "\$SOL"/{f=1;next} f&&/^PY$/{exit} f' "$H/replay.sh" > "$T/step0.py"
# step 0b is scripts/external/lakefile_conf.py since run 2026-12-20T0427Z (it was an inline block of replay.sh)
grep -q 'lakefile_conf.py" "\$SRC" \.' "$H/replay.sh" || { echo "FAIL: replay.sh does not call lakefile_conf.py"; fail=1; }
printf '#!/bin/sh\nexec python3 %s "$1" "$(dirname "$0")/work"\n' "$H/lakefile_conf.py" > "$T/opts.sh"
mkdir -p "$T/src/Lib" "$T/work"
printf 'module\n/-! Doc\nimport of our choice frame access --\n-/\npublic import Lib.B -- note\nimport all Lib.C\n\n/-- doc -/\ntheorem t : True := trivial\nimport Nope.Z\n' > "$T/src/Lib/A.lean"
printf '/- import Fake.Q -/\nimport Lib.C\n' > "$T/src/Lib/B.lean"
printf 'def c := 1\n-- import Fake.R\n' > "$T/src/Lib/C.lean"
echo '{"packages": []}' > "$T/src/lake-manifest.json"
printf 'import Lake\nopen Lake DSL\npackage p where\n  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`backward.inferInstanceAs.wrap.reuseSubInstances, false⟩]\n' > "$T/src/lakefile.lean"
out=$(python3 "$T/step0.py" "$T/src" "$T/work" Lib.A 2>&1); rc=$?
[ $rc = 0 ] && echo "$out" | grep -q 'closure: 3 modules' || { echo "FAIL (1): rc=$rc $out"; fail=1; }
opts=$(sh "$T/opts.sh" "$T/src")
echo "$opts" | grep -qx 'backward.inferInstanceAs.wrap.reuseSubInstances = false' || { echo "FAIL (2) dotted: $opts"; fail=1; }
echo "$opts" | grep -qx 'autoImplicit = false' || { echo "FAIL (2) plain: $opts"; fail=1; }
# (3) run 2026-12-20T0427Z: moreLeanArgs / weakLeanArgs and `.ofBool`/typed values of a lakefile.lean are carried, a
#     commented-out option is not, and a form step 0b cannot read FAILS instead of being dropped.
printf 'import Lake\nopen Lake DSL\n-- leanOptions := #[⟨`pp.all, true⟩]\npackage p where\n  leanOptions := #[⟨`autoImplicit, .ofBool false⟩, ⟨`maxHeartbeats, (400000 : Nat)⟩]\n  moreLeanArgs := #["-DmaxRecDepth=2000", "--tstack=400000"]\n  weakLeanArgs := #["-Dlinter.all=false"]\n' > "$T/src/lakefile.lean"
opts=$(sh "$T/opts.sh" "$T/src" 2>/dev/null)
echo "$opts" | grep -qx 'autoImplicit = false' || { echo "FAIL (3) .ofBool: $opts"; fail=1; }
echo "$opts" | grep -qx 'maxHeartbeats = 400000' || { echo "FAIL (3) typed: $opts"; fail=1; }
echo "$opts" | grep -qx 'moreLeanArgs = \["-DmaxRecDepth=2000", "--tstack=400000"\]' || { echo "FAIL (3) moreLeanArgs: $opts"; fail=1; }
echo "$opts" | grep -qx 'weakLeanArgs = \["-Dlinter.all=false"\]' || { echo "FAIL (3) weakLeanArgs: $opts"; fail=1; }
echo "$opts" | grep -q 'pp.all' && { echo "FAIL (3) commented option carried: $opts"; fail=1; }
printf 'import Lake\nopen Lake DSL\ndef args := #["-DmaxRecDepth=2000"]\npackage p where\n  moreLeanArgs := args\n' > "$T/src/lakefile.lean"
opts=$(sh "$T/opts.sh" "$T/src" 2>/dev/null)
echo "$opts" | grep -qx 'moreLeanArgs = \["-DmaxRecDepth=2000"\]' || { echo "FAIL (3) moreLeanArgs through a definition: $opts"; fail=1; }
printf 'import Lake\nopen Lake DSL\npackage p where\n  moreLeanArgs := Elsewhere.args\n' > "$T/src/lakefile.lean"
sh "$T/opts.sh" "$T/src" >/dev/null 2>&1 && { echo "FAIL (3) unreadable moreLeanArgs accepted"; fail=1; }
printf 'import Lake\nopen Lake DSL\ndef opts : Array LeanOption := myOpts\npackage p where\n  leanOptions := opts\n' > "$T/src/lakefile.lean"
sh "$T/opts.sh" "$T/src" >/dev/null 2>&1 && { echo "FAIL (3) unreadable leanOptions accepted"; fail=1; }
# (4) run 2026-12-20T0427Z: options of ONE library stay on that library (Lake: package options plus those of the last
#     library whose roots or globs hold the module), in the outside order, with its roots and globs.
printf 'import Lake\nopen Lake DSL\ndef common : Array LeanOption := #[⟨`autoImplicit, false⟩]\npackage p where\n  leanOptions := common\n\n@[default_target]\nlean_lib OAI where\n  leanOptions := common\n\nlean_lib OAISha where\n  roots := #[`OAI.Sha]\n  globs := #[.submodules `OAI.Sha, .andSubmodules `OAI.Bun, `OAI.One, `OAI.Lit.+, `OAI.Star.*]\n  leanOptions := common ++ #[⟨`backward.inferInstanceAs.wrap.reuseSubInstances, false⟩]\n' > "$T/src/lakefile.lean"
opts=$(sh "$T/opts.sh" "$T/src" 2>/dev/null); libs=$(cat "$T/work/outside_libs.toml" 2>/dev/null)
echo "$opts" | grep -q reuseSubInstances && { echo "FAIL (4) a library option went to the package: $opts"; fail=1; }
echo "$opts" | grep -qx 'autoImplicit = false' || { echo "FAIL (4) package option via a definition: $opts"; fail=1; }
exp='[[lean_lib]]
name = "OAI"
leanOptions = { autoImplicit = false }
[[lean_lib]]
name = "OAISha"
roots = ["OAI.Sha"]
globs = ["OAI.Sha.+", "OAI.Bun.*", "OAI.One", "OAI.Lit.+", "OAI.Star.*"]
leanOptions = { autoImplicit = false, backward.inferInstanceAs.wrap.reuseSubInstances = false }'
[ "$libs" = "$exp" ] || { echo "FAIL (4) libraries: $libs"; fail=1; }
[ "$(cat "$T/work/outside_lib_names.txt")" = "$(printf 'OAI\nOAISha')" ] || { echo "FAIL (4) names"; fail=1; }
# (6) run 2026-12-20T0427Z: a definition whose array closes in column 0 (OpenAI's radcomOptions, probe 50583203370)
printf 'import Lake\nopen Lake DSL\n\nprivate def radcomOptions : Array LeanOption := #[\n  ⟨`backward.isDefEq.respectTransparency, false⟩,\n  ⟨`backward.inferInstanceAs.wrap.reuseSubInstances, false⟩\n]\n\npackage math where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n\nlean_lib OAI.NumberTheory.BSD.RADCOM where\n  globs := #[`OAI.NumberTheory.BSD.RADCOM.+]\n  leanOptions := radcomOptions\n' > "$T/src/lakefile.lean"
opts=$(sh "$T/opts.sh" "$T/src" 2>/dev/null); libs=$(cat "$T/work/outside_libs.toml" 2>/dev/null)
echo "$libs" | grep -qx 'leanOptions = { backward.isDefEq.respectTransparency = false, backward.inferInstanceAs.wrap.reuseSubInstances = false }' || { echo "FAIL (6) column-0 close: $libs"; fail=1; }
echo "$opts" | grep -q respectTransparency && { echo "FAIL (6) library option on the package: $opts"; fail=1; }
# (7) run 2026-12-20T0627Z: compile_closure.sh's local -D flags are what the replay gives OUR closure libraries
#     (package [leanOptions] only since run 2026-12-23T1827Z; our_lib_options.txt stays empty), from the same parser.
printf '%s\n' "$opts" > "$T/top.toml"
d=$(python3 "$H/lakefile_conf.py" --dflags "$T/top.toml" "$T/work/our_lib_options.txt")
# Run 2026-12-23T1827Z: our libraries get the package options only (a library's options stayed on our readings and
# closures, and failed reader B of TateDivisorsSurface in CI under RADCOM's options): the flags are the package's.
[ "$d" = "-DautoImplicit=false" ] || { echo "FAIL (7) closure -D flags (package options only): $d"; fail=1; }
[ -s "$T/work/our_lib_options.txt" ] && { echo "FAIL (7) our libraries given outside library options: $(cat "$T/work/our_lib_options.txt")"; fail=1; }
grep -q 'lakefile_conf.py" --dflags' "$H/compile_closure.sh" || { echo "FAIL (7) compile_closure.sh does not take its options from lakefile_conf.py"; fail=1; }
# (5) run 2026-12-20T0427Z: moreServerOptions reach only the language server (never `lake build`): not carried, named
#     in the log; an option pair outside every field read FAILS (the old step 0b took every pair of the file).
printf 'import Lake\nopen Lake DSL\npackage p where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n  moreServerOptions := #[⟨`backward.inferInstanceAs.wrap.reuseSubInstances, false⟩]\n\nlean_lib OAI\n' > "$T/src/lakefile.lean"
opts=$(sh "$T/opts.sh" "$T/src" 2>"$T/err"); libs=$(cat "$T/work/outside_libs.toml")
echo "$opts$libs" | grep -q reuseSubInstances && { echo "FAIL (5) server-only option carried into the build: $opts $libs"; fail=1; }
grep -q 'moreServerOptions (language server only' "$T/err" || { echo "FAIL (5) server-only option not named in the log"; fail=1; }
printf 'import Lake\nopen Lake DSL\ndef unused : Array LeanOption := #[⟨`pp.all, true⟩]\npackage p where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n' > "$T/src/lakefile.lean"
sh "$T/opts.sh" "$T/src" >/dev/null 2>&1 && { echo "FAIL (5) an option pair outside every field read was accepted"; fail=1; }
rm -rf "$T"
[ $fail = 0 ] && echo "replay_header_test: OK" || exit 1
