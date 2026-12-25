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
for m in ComparatorChallenges/Ctl ComparatorChallenges/Other Readings/Ctl Closure/Ctl Readings/CtlTool Closure/CtlTool CoverageCheck; do
  LEAN_PATH=. lean -o "$m.olean" "$m.lean" > "build_${m//\//_}.log" 2>&1 || { echo "FAIL: control module $m does not build"; cat "build_${m//\//_}.log"; exit 1; }
done
# one claim per line (the checker's notes may wrap), sorted
lines() { python3 - "$1" <<'PY'
import re, sys
txt = open(sys.argv[1]).read()
items = re.split(r'(?=COVERAGE |COVTOOL )', txt.replace('\n', ' '))
for it in items:
    if (it.startswith('COVERAGE ') and not it.startswith('COVERAGE input')) or it.startswith('COVTOOL '):
        it = re.sub(r'\S+:\d+:\d+: info:', '', it)
        print(re.sub(r'\s+', ' ', it).strip())
PY
}
# case <name> <expected file> <imports> -- <coverage arguments>
case_() {
  local name="$1" exp="$2" imps="$3" args="$4"
  { for i in $imps; do echo "import $i"; done; echo "import CoverageCheck"; echo "#closure_coverage $args"; } > "_cov_$name.lean"
  LEAN_PATH=. lean "_cov_$name.lean" > "out_$name.log" 2>&1 || { echo "FAIL: the checker does not run on the control ($name)"; cat "out_$name.log"; exit 1; }
  lines "out_$name.log" > "got_$name.txt"
  if diff <(sort "$HERE/$exp") <(sort "got_$name.txt") > "diff_$name.txt"; then echo "coverage control $name: OK ($(wc -l < "got_$name.txt") lines as expected)"
  else echo "FAIL: coverage control $name differs from $exp (< expected, > got):"; cat "diff_$name.txt"; exit 1; fi
}
case_ main expected.txt "Readings.Ctl Closure.Ctl" "ComparatorChallenges.Ctl"
# Run 2026-12-25T1027Z (annex LIV): the tool marker. T1 another line's reading imported and marked: the count is the
# main case's plus one COVTOOL line; T2 the same imports unmarked: its two claims are counted; T3 a marked tool that
# is not imported in this environment (replay.sh's split environments) is reported, the count unchanged; T4 a marker
# naming a module that is not a Readings module must fail.
case_ tool expected_tool.txt "Readings.Ctl Closure.Ctl Readings.CtlTool Closure.CtlTool" "ComparatorChallenges.Ctl | Readings.CtlTool"
case_ notool expected_notool.txt "Readings.Ctl Closure.Ctl Readings.CtlTool Closure.CtlTool" "ComparatorChallenges.Ctl"
case_ absent expected_absent.txt "Readings.Ctl Closure.Ctl" "ComparatorChallenges.Ctl | Readings.CtlTool"
{ echo "import Readings.Ctl"; echo "import CoverageCheck"; echo "#closure_coverage ComparatorChallenges.Ctl | Closure.Ctl"; } > _cov_bad.lean
rc=0; LEAN_PATH=. lean _cov_bad.lean > out_bad.log 2>&1 || rc=$?
if [ "$rc" != 0 ] && grep -q "is not a Readings" out_bad.log; then echo "coverage control bad-tool: OK (refused)"
else echo "FAIL: a tool marker naming a non-Readings module was not refused (exit $rc)"; cat out_bad.log; exit 1; fi
rm -rf "$T"
