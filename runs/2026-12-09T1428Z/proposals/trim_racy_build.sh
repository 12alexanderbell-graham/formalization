#!/usr/bin/env bash
# Drop the most recently written modules of a restored Lake build so that Lake rebuilds them (run 2026-12-09T1428Z,
# auditor proposal, annex LIV).
#   scripts/external/trim_racy_build.sh <.lake/build dir> <seconds>
# Why: external.yml packed `.lake/build` while the timed-out replay's lake and lean processes were still writing it
# (tar: "file changed as we read it", runs 47461021919 and 48212466312), so the newest modules of such an archive may
# hold an .olean read half-written next to a complete .trace and .olean.hash, which Lake would take as up to date.
# Every module whose .olean is within <seconds> of the newest .olean loses all its files in lib/lean (.olean,
# .olean.private, .olean.server, .ilean, .ir, .trace and their .hash files). Older modules were finished long before
# the archive was read. Prints how many modules it dropped.
set -euo pipefail
B=$1; WIN=$2
lib="$B/lib/lean"
[ -d "$lib" ] || { echo "trim: no $lib"; exit 0; }
newest=$(find "$lib" -name '*.olean' -printf '%T@\n' | sort -n | tail -1)
[ -n "$newest" ] || { echo "trim: no .olean"; exit 0; }
cut=$(( ${newest%.*} - WIN ))
n=0
while IFS= read -r -d '' f; do
  stem=${f%.olean}
  rm -f "$stem".*
  n=$((n + 1))
done < <(find "$lib" -name '*.olean' -newermt "@$cut" -print0)
echo "trim: dropped $n module(s) whose .olean is within $WIN s of the newest ($(date -u -d "@${newest%.*}" +%FT%TZ)); $(find "$lib" -name '*.olean' | wc -l) kept"
