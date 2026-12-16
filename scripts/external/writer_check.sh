#!/usr/bin/env bash
# Writer-subagent compile helpers against a pin environment and a scratch dir of compiled modules
# (run 2026-12-16T1427Z, annex LIV: every run rebuilt an ad-hoc check.sh for its writers; three parallel writers on a
# 2-core / 7 GB container ran out of memory when their elaborations overlapped).
#   PIN=/home/claude/pin scripts/external/writer_check.sh check <scratch dir> <abs file.lean>
#       elaborate one file (errors, warnings, #print output; then "exit N"); at most two elaborations at once
#   PIN=/home/claude/pin scripts/external/writer_check.sh mk <scratch dir> <Module.Name> <abs file.lean>
#       compile a module into the scratch dir as an .olean, so later files (and writers) can import it
# Make the pin with scripts/external/pin_env.sh; seed the scratch dir with compile_closure.sh (same PIN, same dir).
# Options: the outside project's leanOptions are NOT read here; LEANOPTS defaults to -DautoImplicit=false (OpenAI).
set -uo pipefail
mode=$1; S=$2; shift 2
PIN=${PIN:?set PIN to the pin lake project}
TC=$(cat "$PIN/lean-toolchain"); export PATH="$HOME/.elan/toolchains/$(echo "$TC" | sed 's|/|--|; s|:|---|')/bin:$HOME/.elan/bin:$PATH"
LP=$(cd "$PIN" && lake env printenv LEAN_PATH)
OPTS=${LEANOPTS--DautoImplicit=false}
case "$mode" in
  check)
    run() { LEAN_PATH="$S:$LP" timeout 1500 lean $OPTS "$1" 2>&1 | grep -v "declaration uses .sorry\|deprecated" | head -100; echo "exit ${PIPESTATUS[0]}"; }
    exec 8>"$S/.slotA" 9>"$S/.slotB"
    while true; do
      if flock -n 8; then run "$1"; exit; fi
      if flock -n 9; then run "$1"; exit; fi
      sleep 3
    done ;;
  mk)
    mod=$1; file=$2; rel=${mod//.//}; mkdir -p "$S/$(dirname "$rel")"; cp "$file" "$S/$rel.lean"
    LEAN_PATH="$S:$LP" lean $OPTS --root="$S" -o "$S/$rel.olean" "$S/$rel.lean" 2>&1 | grep -v "declaration uses .sorry\|deprecated" | grep -i "error" | head
    rc=${PIPESTATUS[0]}; echo "mk $mod exit $rc"; exit $rc ;;
  *) echo "usage: $0 check|mk ..."; exit 2 ;;
esac
