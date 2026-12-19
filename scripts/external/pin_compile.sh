#!/usr/bin/env bash
# Compile one closure module at an outside project's pin, with that project's built library on the path
# (run 2026-12-05T0228Z, annex LIV; companion of fetch_build.sh and pin_env.sh).
#
#   PIN=<pin env dir> ART=<fetch_build.sh dest> [S=<scratch dir>] scripts/external/pin_compile.sh Closure.X path/X.lean
#
# Earlier closure modules are looked up in S first: Lean resolves a module root (`Closure`) in the FIRST path entry
# that has that directory, so every `Closure/*` olean of the artifact is linked into S/Closure once (otherwise a module
# compiled into S hides the artifact's other `Closure.*` modules: "object file ... does not exist").
# Prints errors (not `sorry` warnings), the `#print axioms` lines, and OK/FAILED with the exit code.
set -uo pipefail
mod=$1; file=$2; S=${S:-/tmp/pin_scratch}; rel=${mod//.//}
: "${PIN:?set PIN to a pin_env.sh project}"; : "${ART:?set ART to a fetch_build.sh directory}"
export PATH="$HOME/.elan/bin:$PATH"
# Run 2026-12-10T1428Z (annex LIV): a closure importing all of Mathlib plus a large outside build (O-smoothpoincare:
# 2,546 modules) maps three olean parts per module; past vm.max_map_count (65530 in this container) Lean fails with
# "failed to read file '<some Mathlib>.olean.private'", which reads like a broken cache (one run rebuilt that module
# for nothing). Raise the limit when allowed, otherwise say so.
if [ "$(cat /proc/sys/vm/max_map_count 2>/dev/null || echo 262144)" -lt 262144 ]; then
  sysctl -q -w vm.max_map_count=262144 2>/dev/null || echo "WARNING: vm.max_map_count < 262144 and not raisable: a large import may fail with 'failed to read file ... .olean.private'"
fi
LP=$(cd "$PIN" && lake env printenv LEAN_PATH)
# Outside packages of the build (run 2026-12-19T0827Z, as in lib_probe.sh): appended to LP so every call below sees them.
for d in "$ART"/packages/*/.lake/build/lib/lean; do if [ -d "$d" ]; then LP="$LP:$d"; fi; done
TC=$(cat "$PIN/lean-toolchain"); export PATH="$HOME/.elan/toolchains/$(echo "$TC" | sed 's|/|--|; s|:|---|')/bin:$PATH"
for root in "$ART"/lib/lean/*/; do
  r=$(basename "$root"); mkdir -p "$S/$r"
  find "$root" -maxdepth 1 -type f | while read -r f; do [ -e "$S/$r/$(basename "$f")" ] || ln -s "$f" "$S/$r/"; done
  find "$root" -mindepth 1 -maxdepth 1 -type d | while read -r d; do [ -e "$S/$r/$(basename "$d")" ] || ln -s "$d" "$S/$r/"; done
done
mkdir -p "$S/$(dirname "$rel")"; rm -f "$S/$rel.lean" "$S/$rel.olean"; cp "$file" "$S/$rel.lean"
LEAN_PATH="$S:$ART/lib/lean:$LP" timeout 1500 lean -DautoImplicit=false --root="$S" -o "$S/$rel.olean" "$S/$rel.lean" 2>&1 \
  | grep -v "declaration uses .sorry"; rc=${PIPESTATUS[0]}
[ -f "$S/$rel.olean" ] && echo "OK $mod (lean exit $rc)" || echo "FAILED $mod (lean exit $rc)"
# Run 2026-12-10T0228Z (annex LIV): COVERAGE="<challenge module> <target> ..." runs the statement-level count
# (coverage_check.lean) on the module just compiled and the Readings modules it imports, in the LIBRARY environment
# (no challenge import: the library restates the challenge's names), as replay.sh now does for such modules.
if [ -n "${COVERAGE:-}" ] && [ -f "$S/$rel.olean" ]; then
  cp "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)/scripts/external/coverage_check.lean" "$S/CoverageCheck.lean"
  LEAN_PATH="$S:$ART/lib/lean:$LP" lean --root="$S" -o "$S/CoverageCheck.olean" "$S/CoverageCheck.lean" > "$S/_cov_build.log" 2>&1 \
    || echo "FAILED CoverageCheck build (log $S/_cov_build.log)"
  { grep -E '^import Readings' "$S/$rel.lean"; echo "import $mod"; echo "import CoverageCheck"; echo "#closure_coverage $COVERAGE"; } > "$S/_coverage.lean"
  LEAN_PATH="$S:$ART/lib/lean:$LP" lean --root="$S" "$S/_coverage.lean" 2>&1 | grep -E "COVERAGE|error" | sed 's/^.*COVERAGE/COVERAGE/'
fi
