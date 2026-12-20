#!/usr/bin/env bash
# Control for challenge_config.py (run 2026-12-20T0227Z): a good config resolves; an empty theorem list, a
# non-identifier module name and a missing config each fail; a line without @json passes through unchanged.
set -u
H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); mkdir -p "$T/ComparatorChallenges"; fail=0
echo '{"solution_module":"OAI.X.Main","theorem_names":["OAI.X.a","OAI.X.b"]}' > "$T/ComparatorChallenges/X.json"
echo '{"solution_module":"OAI.X.Main","theorem_names":[]}' > "$T/ComparatorChallenges/E.json"
echo '{"solution_module":"OAI.X.Main; echo","theorem_names":["a"]}' > "$T/ComparatorChallenges/B.json"
out=$(python3 "$H/challenge_config.py" "$T" ComparatorChallenges.X @json @json 2>/dev/null)
[ "$out" = $'X_SOL=OAI.X.Main\nX_THMS=OAI.X.a OAI.X.b' ] || { echo "FAIL: good config: $out"; fail=1; }
for c in E B Missing; do
  python3 "$H/challenge_config.py" "$T" ComparatorChallenges.$c @json @json >/dev/null 2>&1 && { echo "FAIL: $c accepted"; fail=1; }
done
out=$(python3 "$H/challenge_config.py" "$T" ComparatorChallenges.X A.B "t1 t2" 2>/dev/null)
[ "$out" = $'X_SOL=A.B\nX_THMS=t1 t2' ] || { echo "FAIL: pass-through: $out"; fail=1; }
rm -rf "$T"
[ $fail = 0 ] && echo "challenge_config_test: OK" || exit 1
