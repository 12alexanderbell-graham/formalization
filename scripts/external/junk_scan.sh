#!/usr/bin/env bash
# Junk-prone operations reached by frozen statements (run 2026-12-18T1427Z, annex LIV; the why is in junk_scan.lean).
#
#   PIN=<pin_env.sh dir> ART=<fetch_build.sh dir> scripts/external/junk_scan.sh <Module> <theorem> [...]
#   scripts/external/junk_scan.sh --control          (PIN only: the planted control must FAIL-then-PASS as expected)
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
: "${PIN:?set PIN to a pin_env.sh project}"
export PATH="$HOME/.elan/bin:$PATH"
LP=$(cd "$PIN" && lake env printenv LEAN_PATH)
TC=$(cat "$PIN/lean-toolchain"); LEAN="$HOME/.elan/toolchains/$(echo "$TC" | sed 's|/|--|; s|:|---|')/bin/lean"
if [ "${1:-}" = "--control" ]; then
  T=$(mktemp -d); cp "$here/junk_scan_control/JunkCtl.lean" "$T/JunkCtl.lean"
  LEAN_PATH="$LP:$T" "$LEAN" --root="$T" -o "$T/JunkCtl.olean" "$T/JunkCtl.lean" >/dev/null || { echo "control: compile failed"; exit 2; }
  p=$(LEAN_PATH="$LP:$T" "$LEAN" --run "$here/junk_scan.lean" JunkCtl JunkCtl.planted)
  c=$(LEAN_PATH="$LP:$T" "$LEAN" --run "$here/junk_scan.lean" JunkCtl JunkCtl.clean)
  rm -rf "$T"
  echo "$p"; echo "$c"
  if echo "$p" | grep -q $'JunkCtl.planted\tFilter.limUnder\tJunkCtl.limOf' && echo "$p" | grep -q $'JunkCtl.planted\tSupSet.sSup\tJunkCtl.supOf' && echo "$c" | grep -q '^# 0 junk'; then
    echo "control PASSED (planted limUnder reported through the structure and the definition; clean statement: none)"; exit 0
  fi
  echo "control FAILED"; exit 1
fi
: "${ART:?set ART to a fetch_build.sh directory}"
LEAN_PATH="$LP:$ART/lib/lean" "$LEAN" --run "$here/junk_scan.lean" "$@"
