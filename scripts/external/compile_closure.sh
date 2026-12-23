#!/usr/bin/env bash
# Compile a target-O closure locally against the frozen challenge, with THIS repository's Mathlib
# (run 2026-11-27T1628Z, annex LIV: runs reinvented this recipe each time; ~10 min lost per run).
#
# Usage: scripts/external/compile_closure.sh <outside lean dir> <scratch dir> <Readings.mod=path> [Challenge ...] -- <closure.lean> [<closure2.lean> ...]
#   e.g. scripts/external/compile_closure.sh /home/claude/ext/oai/lean /tmp/x \
#          Readings.turing=runs/.../closure/Readings.lean DegreeRigidity -- runs/.../Closure.lean
# Each challenge `ComparatorChallenges/<Name>.lean` is copied from the outside dir and compiled to an .olean in the
# scratch dir, the readings file likewise under its module name; the closures are then elaborated with the scratch
# dir on LEAN_PATH (a closure named Closure/X.lean in the scratch dir may be imported by later closures as
# Closure.X: pass it as Closure.X=path before `--`). Prints errors and `#print axioms` lines only.
# Advisory, not a judge: the binding check is the replay at the outside project's own pin (external.yml).
# PIN=<lake project dir> (run 2026-12-02T0828Z, annex LIV): compile against that project's Lean and Mathlib instead
# of this repository's, for challenges that do not elaborate under our Mathlib (O93: `PMF.uniformOfFinset`; O97:
# a typeclass timeout in `RealSingularHomology`). Make one with scripts/external/pin_env.sh <outside lean dir> <dir>.
set -uo pipefail
root="$(git rev-parse --show-toplevel)"; cd "$root"
export PATH="$HOME/.elan/bin:$PATH"
OUT=$1; S=$2; shift 2
mkdir -p "$S/ComparatorChallenges"
if [ -n "${PIN:-}" ]; then
  LP=$(cd "$PIN" && lake env printenv LEAN_PATH)
  TC=$(cat "$PIN/lean-toolchain"); export PATH="$HOME/.elan/toolchains/$(echo "$TC" | sed 's|/|--|; s|:|---|')/bin:$PATH"
else
  LP=$(lake env printenv LEAN_PATH)
fi
# The outside project's leanOptions (run 2026-12-02T1228Z, annex LIV): replay.sh writes them into the replay's
# lakefile (OpenAI: autoImplicit false), so a closure that compiled here with Lean's default autoImplicit failed
# in the replay (O99 `fin2_eq`, O102 `pv_eq`: "Unknown identifier", closures then on sorryAx). Pass the same
# options as -D flags to every file elaborated here. LEANOPTS="" disables.
# Run 2026-12-20T0627Z (annex LIV): the options come from scripts/external/lakefile_conf.py, the parser replay.sh's
# step 0b uses since run 0427Z, not from a second regular expression here. A closure module is one of OUR libraries,
# which the replay builds with the package's [leanOptions] only (since run 2026-12-23T1827Z; before, every outside
# library's options were merged in, our_lib_options.txt), so a local compile uses exactly those. A lakefile the parser cannot read fails here as it
# fails step 0 of the replay, instead of compiling locally with options the replay will not use.
if [ -z "${LEANOPTS+x}" ]; then
  lcw=$(mktemp -d)
  if ! python3 "$(dirname "$0")/lakefile_conf.py" "$OUT" "$lcw" > "$lcw/top.toml" 2> "$lcw/err.txt"; then
    cat "$lcw/err.txt"; echo "FAILED: lakefile_conf.py could not read the outside lakefile (LEANOPTS=\"\" to compile without its options)"; exit 3
  fi
  LEANOPTS=$(python3 "$(dirname "$0")/lakefile_conf.py" --dflags "$lcw/top.toml" "$lcw/our_lib_options.txt")
  rm -rf "$lcw"
fi
echo "outside leanOptions: ${LEANOPTS:-none}"
build() { # module file
  local mod=$1 file=$2 rel=${1//.//}.lean
  mkdir -p "$S/$(dirname "$rel")"; cp "$file" "$S/$rel"
  rm -f "$S/${mod//.//}.olean"
  LEAN_PATH="$S:$LP" lean $LEANOPTS --root="$S" -o "$S/${mod//.//}.olean" "$S/$rel" > "$S/_build.log" 2>&1; local rc=$?
  grep -v "declaration uses .sorry" "$S/_build.log" || true
  report "$mod" "$rc"
  [ -f "$S/${mod//.//}.olean" ] || echo "FAILED: no olean for $mod (later files importing it will fail)"
}
# Run 2026-12-03T0628Z (annex LIV): every lean call was piped through grep with `|| true`, so a lean process killed by
# the out-of-memory killer (exit 137, no message) or stopped by a timeout printed nothing and read as success (O136's
# local compile, O135's pin build left no olean). Report every nonzero exit explicitly.
report() { # name exit-code
  case "$2" in
    0) ;;
    1) echo "FAILED: $1 (lean exit 1: errors above)" ;;
    137|9) echo "FAILED: $1 (lean exit $2: killed, probably out of memory; nothing above means nothing was checked)" ;;
    124) echo "FAILED: $1 (timeout)" ;;
    *) echo "FAILED: $1 (lean exit $2)" ;;
  esac
}
# Run 2026-12-03T0828Z (annex LIV): in this Mathlib `ContDiff 𝕜 ⊤` is ANALYTIC (`⊤ : WithTop ℕ∞` is ω); C^∞ is
# `ContDiff 𝕜 ∞` (`open scoped ContDiff`). Three readers of run 2026-12-02T1628Z and one prover brief of run
# 2026-12-03T0828Z wrote `⊤` meaning C^∞ (the prover proved that brief's statement false). Warn on every file passed.
smoothwarn() { # file
  grep -nE "(ContDiff|ContDiffOn|ContDiffAt|ContDiffWithinAt|ContMDiff|ContMDiffOn|ContMDiffAt|IsManifold)[^\n]*[[:space:]]⊤" "$1" \
    | head -5 | sed "s|^|WARNING ($1): '⊤' is analytic (ω) in this Mathlib, C^∞ is '∞': |" || true
}
# Run 2026-12-04T1428Z (annex LIV): in this Mathlib `Sym2.mk : α → α → Sym2 α` is CURRIED. `Sym2.mk (u, v)` is the
# function `fun b => s((u, v), b)`, and `edges.map Sym2.mk` a list of such functions, so "distinct as unordered
# edges" silently becomes "distinct as ordered pairs" (the graph may list (u, v) and (v, u)). Found twice in blind
# readings: O-planarl1 reader C (run 2026-12-03T0428Z) and O155 readers A, B, C (simple graphs and simple UG
# instances, found by run 2026-12-04T1428Z's converter fork). The unordered edge is `s(u, v)` / `Sym2.mk u v`.
sym2warn() { # file
  grep -nE "map Sym2\.mk([^ ]|$)|map Sym2\.mk[[:space:]]*\)|Sym2\.mk[[:space:]]*\([^()]*,[^()]*\)" "$1" \
    | head -5 | sed "s|^|WARNING ($1): Sym2.mk is curried in this Mathlib; a pair argument or 'map Sym2.mk' gives functions, not unordered edges: |" || true
}
# Run 2026-12-10T1228Z (annex LIV): a structure bound by `∃ c : ChartedSpace E S, …` (or `fun`/`let`) is a LOCAL
# INSTANCE in the rest of the statement, so every later `S` in it uses c, not the type's standard instance. O381
# reader A wrote "∃ c, … IsEmpty (S4With c ≃ₘ S4)" meaning the standard S⁴ on the right; the target S4 elaborated
# with c, the identity is a diffeomorphism and the reading is false (proved: A_reading_other_structure_false). Readers
# B (explicit `stdCharts`) and C (a type synonym) avoided it. Warn; the reader checks every later use of that type.
capwarn() { # file
  grep -nE "(∃|fun|let)[[:space:]]*\(?[[:alnum:]_']+[[:space:]]*:[[:space:]]*(ChartedSpace|TopologicalSpace|MeasurableSpace|UniformSpace|MetricSpace|NormedAddCommGroup|NormedSpace|InnerProductSpace|Module|Algebra|Group|AddGroup|Ring|CommRing|Field|PartialOrder|LinearOrder|Fintype|DecidableEq|IsManifold)[[:space:](]" "$1" \
    | head -5 | sed "s|^|WARNING ($1): an instance bound here becomes a local instance for the rest of the statement; a later bare use of the same type then means THIS structure, not the standard one: |" || true
}
for a in "$@"; do case "$a" in --) ;; *=*) smoothwarn "${a#*=}"; sym2warn "${a#*=}"; capwarn "${a#*=}" ;; *.lean) smoothwarn "$a"; sym2warn "$a"; capwarn "$a" ;; esac; done
# Run 2026-12-04T2228Z (annex LIV): modules were built in argument order, so a `Closure.X=path` that imports a
# challenge failed ("object file ... TriangleFace.olean does not exist") when the challenge name came after it on
# the command line. Challenges import only Mathlib: build every bare challenge name first, then the `Mod=path`
# modules in the order given (those may import each other, so their order is kept).
pre=()
while [ $# -gt 0 ] && [ "$1" != "--" ]; do pre+=("$1"); shift; done
for a in "${pre[@]}"; do case "$a" in *=*) ;; *) build "ComparatorChallenges.$a" "$OUT/ComparatorChallenges/$a.lean" ;; esac; done
for a in "${pre[@]}"; do case "$a" in *=*) build "${a%%=*}" "${a#*=}" ;; esac; done
# Run 2026-12-09T0428Z (annex LIV, auditor 0228Z proposal 4): the semantic form of sym2warn. A blind referee certified a
# curried-`Sym2.mk` reading as faithful, and the text pattern misses `map Sym2.mk` through a local abbreviation. Run
# `#fun_keys` (scripts/external/fun_keys.lean: Nodup/dedup/toFinset over a list of functions, under-applied Sym2.mk)
# on every built `Readings*` module's namespaces before any closure is elaborated (since run 2026-12-17T0427Z it also
# reports UNIVSPLIT: a theorem universe that only a hypothesis uses, O62 reader C). Advisory: a hit is a reading to
# read again, printed as WARNING; it does not stop the script.
fkbuilt=0
for a in "${pre[@]}"; do case "$a" in Readings*=*)
  mod="${a%%=*}"; [ -f "$S/${mod//.//}.olean" ] || continue
  if [ $fkbuilt = 0 ]; then
    cp "$root/scripts/external/fun_keys.lean" "$S/FunKeys.lean"
    LEAN_PATH="$S:$LP" lean --root="$S" -o "$S/FunKeys.olean" "$S/FunKeys.lean" > "$S/_fk_build.log" 2>&1 \
      || { echo "WARNING: fun_keys gate did not compile (see $S/_fk_build.log); gate skipped"; fkbuilt=2; }
    [ $fkbuilt = 0 ] && fkbuilt=1
  fi
  [ $fkbuilt = 1 ] || continue
  ns=$(grep -oE '^namespace [A-Za-z0-9_.]+' "${a#*=}" | awk '{print $2}' | sort -u | tr '\n' ' ')
  [ -n "$ns" ] || { echo "WARNING: fun_keys: no namespace in ${a#*=}; gate skipped for $mod"; continue; }
  printf 'import %s\nimport FunKeys\n#fun_keys %s\n' "$mod" "$ns" > "$S/_fk.lean"
  LEAN_PATH="$S:$LP" lean --root="$S" "$S/_fk.lean" > "$S/_fk.log" 2>&1; rc=$?
  grep -E "FUNKEY" "$S/_fk.log" | sed "s|^|WARNING (fun_keys, $mod): |" || true
  grep -oE "fun_keys: [0-9]+ declarations scanned, [0-9]+ hits" "$S/_fk.log" | sed "s|^|$mod: |" || true
  report "fun_keys $mod" "$rc"
;; esac; done
[ "${1:-}" = "--" ] && shift
# Run 2026-12-10T0628Z (annex LIV): COVERAGE counts only modules built before `--`; a closure passed only after `--`
# is elaborated but invisible to the count, so its readings read NOT CLOSED (a closure writer lost a compile round on
# this, O9). Say so instead of letting the count look like a failed closure.
if [ -n "${COVERAGE:-}" ]; then
  for f in "$@"; do
    inpre=0; for a in "${pre[@]}"; do [ "${a#*=}" = "$f" ] && inpre=1; done
    [ $inpre = 1 ] || echo "WARNING: $f is not passed as Closure.X=$f before '--': COVERAGE does not count its theorems"
  done
fi
for f in "$@"; do
  echo "== $f"
  cp "$f" "$S/_check.lean"
  LEAN_PATH="$S:$LP" lean $LEANOPTS --root="$S" "$S/_check.lean" > "$S/_check.log" 2>&1; rc=$?
  grep -E "error|depends on axioms|^  |^⊢" "$S/_check.log" | head -80 || true
  report "$f" "$rc"
done
# Run 2026-12-10T0228Z (annex LIV): the binding coverage count (statement level, coverage_check.lean) was only seen
# after a CI dispatch (about 6 minutes per line plus queueing; the 135-line sweep of run 0028Z queued for over an
# hour). COVERAGE="<challenge module> <target> [<target> ...]" runs the same `#closure_coverage` here on every
# `Readings*=path` and `Closure*=path` module built above (pass closures before `--` so they are built). Advisory,
# like the rest of this script: the binding count is the replay's, at the outside project's pin.
if [ -n "${COVERAGE:-}" ]; then
  cp "$root/scripts/external/coverage_check.lean" "$S/CoverageCheck.lean"
  LEAN_PATH="$S:$LP" lean --root="$S" -o "$S/CoverageCheck.olean" "$S/CoverageCheck.lean" > "$S/_cov_build.log" 2>&1; rc=$?
  report "CoverageCheck (build; log $S/_cov_build.log)" "$rc"
  if [ "$rc" = 0 ]; then
    chal=${COVERAGE%% *}
    { echo "import $chal"
      for a in "${pre[@]}"; do case "$a" in Readings*=*|Closure*=*) echo "import ${a%%=*}" ;; esac; done
      echo "import CoverageCheck"
      echo "#closure_coverage $COVERAGE"; } > "$S/_coverage.lean"
    LEAN_PATH="$S:$LP" lean --root="$S" "$S/_coverage.lean" > "$S/_coverage.log" 2>&1; rc=$?
    grep -E "COVERAGE|error" "$S/_coverage.log" | sed 's/^.*COVERAGE/COVERAGE/' || true
    report "coverage (statement level, local; log $S/_coverage.log)" "$rc"
  fi
fi
