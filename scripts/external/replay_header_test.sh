#!/usr/bin/env bash
# Control for two replay.sh step-0 fixes of run 2026-12-20T0227Z (OpenAI 25d68c071, run 50570988468):
#  (1) imports are read from the module header only: an "import of our choice ..." line inside a doc comment is no
#      import (it had made six fake packages and a BLOCKER);
#  (2) a dotted option of an outside lakefile.lean is written as a bare TOML key, so Lake passes a hierarchical name
#      (a quoted key made Lean refuse -D«backward.inferInstanceAs.wrap.reuseSubInstances»).
# Extracts the two Python blocks from replay.sh and runs them on a planted project; no Lean or network needed.
set -u
H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); fail=0
awk '/^python3 - "\$SRC" "\$WORK" "\$SOL"/{f=1;next} f&&/^PY$/{exit} f' "$H/replay.sh" > "$T/step0.py"
awk '/^  python3 - "\$SRC" <<.PY2.$/{f=1;next} f&&/^PY2$/{exit} f' "$H/replay.sh" > "$T/opts.py"
mkdir -p "$T/src/Lib" "$T/work"
printf 'module\n/-! Doc\nimport of our choice frame access --\n-/\npublic import Lib.B -- note\nimport all Lib.C\n\n/-- doc -/\ntheorem t : True := trivial\nimport Nope.Z\n' > "$T/src/Lib/A.lean"
printf '/- import Fake.Q -/\nimport Lib.C\n' > "$T/src/Lib/B.lean"
printf 'def c := 1\n-- import Fake.R\n' > "$T/src/Lib/C.lean"
echo '{"packages": []}' > "$T/src/lake-manifest.json"
printf 'import Lake\nopen Lake DSL\npackage p where\n  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`backward.inferInstanceAs.wrap.reuseSubInstances, false⟩]\n' > "$T/src/lakefile.lean"
out=$(python3 "$T/step0.py" "$T/src" "$T/work" Lib.A 2>&1); rc=$?
[ $rc = 0 ] && echo "$out" | grep -q 'closure: 3 modules' || { echo "FAIL (1): rc=$rc $out"; fail=1; }
opts=$(python3 "$T/opts.py" "$T/src")
echo "$opts" | grep -qx 'backward.inferInstanceAs.wrap.reuseSubInstances = false' || { echo "FAIL (2) dotted: $opts"; fail=1; }
echo "$opts" | grep -qx 'autoImplicit = false' || { echo "FAIL (2) plain: $opts"; fail=1; }
rm -rf "$T"
[ $fail = 0 ] && echo "replay_header_test: OK" || exit 1
