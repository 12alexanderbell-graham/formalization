#!/usr/bin/env bash
# Control for scripts/external/coverage_check.lean (run 2026-12-10T0028Z, annex LIV). Core Lean only, seconds.
#   bash scripts/external/coverage_control/run.sh [<checker.lean>]     (default: scripts/external/coverage_check.lean)
# Builds the control's challenge, readings and closures in a temporary copy, runs `#closure_coverage`, and compares
# the COVERAGE lines with expected.txt. Exit 0 iff identical. Each case and why it is there: README in
# runs/2026-12-10T0028Z/coverage/. A checker change that alters a line here must change expected.txt in the same
# commit, with the reason (the control exists because this run's first fix silently lost a case, R8).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
CHK="$(realpath "${1:-$HERE/../coverage_check.lean}")"
T="$(mktemp -d)"; cp -r "$HERE/Readings" "$HERE/Closure" "$HERE/ComparatorChallenges" "$T/"; cp "$CHK" "$T/CoverageCheck.lean"
cd "$T"
for m in ComparatorChallenges/Ctl ComparatorChallenges/Other Readings/Ctl Closure/Ctl CoverageCheck; do
  LEAN_PATH=. lean -o "$m.olean" "$m.lean" > "build_${m//\//_}.log" 2>&1 || { echo "FAIL: control module $m does not build"; cat "build_${m//\//_}.log"; exit 1; }
done
printf 'import Readings.Ctl\nimport Closure.Ctl\nimport CoverageCheck\n#closure_coverage ComparatorChallenges.Ctl\n' > _cov.lean
LEAN_PATH=. lean _cov.lean > out.log 2>&1 || { echo "FAIL: the checker does not run on the control"; cat out.log; exit 1; }
# one claim per line (the checker's notes may wrap), sorted
python3 - out.log > got.txt <<'PY'
import re, sys
txt = open(sys.argv[1]).read()
items = re.split(r'(?=COVERAGE )', txt.replace('\n', ' '))
for it in items:
    if it.startswith('COVERAGE ') and not it.startswith('COVERAGE input'):
        it = re.sub(r'\S+:\d+:\d+: info:', '', it)
        print(re.sub(r'\s+', ' ', it).strip())
PY
if diff <(sort "$HERE/expected.txt") <(sort got.txt) > diff.txt; then echo "coverage control: OK ($(wc -l < got.txt) lines as expected)"; rm -rf "$T"
else echo "FAIL: coverage control differs from expected.txt (< expected, > got):"; cat diff.txt; exit 1; fi
