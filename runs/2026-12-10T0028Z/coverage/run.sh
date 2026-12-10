set -e
cd "$(dirname "$0")"
L="lean"
cp "$1" CoverageCheck.lean
for m in ComparatorChallenges/Ctl Readings/Ctl Closure/Ctl; do LEAN_PATH=. $L -o $m.olean $m.lean >/dev/null 2>&1 || { echo "build fail $m"; LEAN_PATH=. $L $m.lean | head; }; done
LEAN_PATH=. $L -o CoverageCheck.olean CoverageCheck.lean
printf 'import Readings.Ctl\nimport Closure.Ctl\nimport CoverageCheck\n#closure_coverage ComparatorChallenges.Ctl\n' > _cov.lean
LEAN_PATH=. $L _cov.lean 2>&1 | sed 's/^.*COVERAGE/COVERAGE/'
