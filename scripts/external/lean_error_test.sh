#!/usr/bin/env bash
# Test of replay.sh's lean_diag_error (run 2026-12-19T1227Z, annex LIV): a closure module whose declarations are named
# with "error" (Closure.SmoothZero: error_entropy_le) must pass; every form of Lean error diagnostic must fail.
#   bash scripts/external/lean_error_test.sh      (exit 0 = all cases as expected)
set -uo pipefail
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
eval "$(sed -n '/^lean_diag_error() {/,/^}/p' "$root/scripts/external/replay.sh")"
type lean_diag_error >/dev/null 2>&1 || { echo "FAIL: lean_diag_error not found in replay.sh"; exit 1; }
t=$(mktemp -d); bad=0
check() { # expected (error|clean), text
  printf '%s\n' "$2" > "$t/log"
  if lean_diag_error "$t/log"; then got=error; else got=clean; fi
  if [ "$got" = "$1" ]; then echo "PASS ($1): $(head -1 "$t/log" | cut -c1-90)"; else echo "FAIL (expected $1, got $got): $2"; bad=1; fi
}
check clean "'SmoothZero.error_entropy_le' depends on axioms: [propext, Classical.choice, Quot.sound]"
check clean "'SmoothZero.rate_le_add_error' depends on axioms: [propext, Classical.choice, Quot.sound]"
check clean "Closure/SmoothZero.lean:333:18: warning: \`dif_pos\` has been deprecated: Use \`dite_eq_left\` instead"
check clean "theorem errorCode_bound : errors_small"
check error "Closure/SmoothZero.lean:232:49: error: unsolved goals"
check error "/home/claude/ext/s/Closure/SmoothZero.lean:72:13: error(lean.synthInstanceFailed): failed to synthesize instance of type class"
check error "error: unknown module prefix 'RellichKondrachov'"
check error "$(printf 'ok line\nClosure/X.lean:1:0: error: unknown identifier')"
rm -rf "$t"
[ "$bad" = 0 ] && echo "lean_error_test: all cases as expected" || { echo "lean_error_test: FAILED"; exit 1; }
