#!/usr/bin/env bash
# Build a chain of closure modules (Mod=path pairs, in import order) into a scratch dir, with this repository's
# Mathlib or, with PIN=<pin_env.sh dir>, an outside pin's (run 2026-12-10T1828Z, annex LIV). Outside modules that
# are not ComparatorChallenges (Anthropic's `MainResults`) go in the list like any other: MainResults=<path>.
#   scripts/external/chain_build.sh <scratch dir> Mod1=path1 Mod2=path2 ...
# Why: compile_closure.sh copies challenges from ComparatorChallenges/ only; run 2026-12-10T1628Z built the A-eth chain
# by hand at the pin, and this run needed the same chain at two toolchains. Stops at the first module that fails
# (prints its errors, not sorry warnings), prints `#print axioms` lines and OK per module. Already built modules whose
# source is unchanged are skipped (CHAIN_FORCE=1 rebuilds).
set -uo pipefail
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
export PATH="$HOME/.elan/bin:$PATH"
S=$1; shift; mkdir -p "$S"
if [ -n "${PIN:-}" ]; then
  LP=$(cd "$PIN" && lake env printenv LEAN_PATH)
  TC=$(cat "$PIN/lean-toolchain"); export PATH="$HOME/.elan/toolchains/$(echo "$TC" | sed 's|/|--|; s|:|---|')/bin:$PATH"
else
  LP=$(cd "$root" && lake env printenv LEAN_PATH)
fi
for pair in "$@"; do
  mod=${pair%%=*}; file=${pair#*=}; [ -f "$file" ] || file="$root/$file"; rel=${mod//.//}
  mkdir -p "$S/$(dirname "$rel")"
  if [ -z "${CHAIN_FORCE:-}" ] && [ -f "$S/$rel.olean" ] && cmp -s "$file" "$S/$rel.lean"; then echo "skip $mod (unchanged)"; continue; fi
  cp "$file" "$S/$rel.lean"; rm -f "$S/$rel.olean"
  LEAN_PATH="$S:$LP" timeout 3000 lean -DautoImplicit=false --root="$S" -o "$S/$rel.olean" "$S/$rel.lean" > "$S/_log.$mod" 2>&1; rc=$?
  grep -v "declaration uses .sorry" "$S/_log.$mod" | grep -v "^warning: .*linter\|^note: this linter" | head -${CHAIN_LOG_LINES:-80}
  if [ $rc -ne 0 ] || [ ! -f "$S/$rel.olean" ]; then echo "FAILED $mod (exit $rc)"; exit 1; fi
  echo "OK $mod"
done
