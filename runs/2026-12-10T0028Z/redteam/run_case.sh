#!/usr/bin/env bash
# Red-team harness for scripts/external/coverage_check.lean (run 2026-12-10T0028Z). Core Lean only.
#   bash run_case.sh <case dir>
# The case dir holds the modules and a file `case.cfg` with lines:
#   BUILD <module> ...        (build order; each built with `LEAN_PATH=. lean -o M.olean M.lean`, as coverage_control/run.sh)
#   IMPORTS <module> ...      (what the coverage file imports, before CoverageCheck)
#   ARGS <args>               (the #closure_coverage arguments; one run per ARGS line, may be empty)
#   GATE <module> <targets>   (optional: run scripts/external/module_axioms.lean on <module>, as replay.sh step 2b)
# Prints the checker's COVERAGE lines (and the gate's verdict lines). Nothing in the repository is written.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; CASE="$(cd "$1" && pwd)"
EXT="$HERE/../../../scripts/external"
T="$(mktemp -d)"; cp -r "$CASE"/. "$T/"; cp "${CHK:-$EXT/coverage_check.lean}" "$T/CoverageCheck.lean"   # CHK=<file> runs a patched copy
cd "$T"
for m in $(grep '^BUILD ' case.cfg | cut -d' ' -f2-) CoverageCheck; do
  LEAN_PATH=. lean -o "${m//.//}.olean" "${m//.//}.lean" > "build_$m.log" 2>&1 || { echo "FAIL: $m does not build"; cat "build_$m.log"; exit 1; }
done
grep '^ARGS' case.cfg | while read -r _ args; do
echo "=== #closure_coverage $args"
{ for m in $(grep '^IMPORTS ' case.cfg | cut -d' ' -f2-); do echo "import $m"; done
  echo "import CoverageCheck"; echo "#closure_coverage $args"; } > _cov.lean
LEAN_PATH=. lean _cov.lean > out.log 2>&1 || { echo "FAIL: checker run"; cat out.log; }
python3 - out.log <<'PY2'
import re, sys
txt = open(sys.argv[1]).read()
for it in re.split(r'(?=COVERAGE )', txt.replace('\n', ' ')):
    if it.startswith('COVERAGE '):
        print(re.sub(r'\s+', ' ', re.sub(r'\S+:\d+:\d+: (info|error|warning):', '', it)).strip())
PY2
done
grep '^GATE ' case.cfg | while read -r _ mod targets; do
  echo "--- gate (module_axioms.lean) on $mod, targets: $targets"
  LEAN_PATH=. lean --run "$EXT/module_axioms.lean" "$mod" $targets 2>&1 | grep -E "NON-STANDARD|AXIOM DECLARED|declarations checked|error" ; echo "gate exit ${PIPESTATUS[0]}"
done
rm -rf "$T"
