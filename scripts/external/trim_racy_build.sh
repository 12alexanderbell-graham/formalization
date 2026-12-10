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
# Run 2026-12-09T1828Z (annex LIV): on GitHub the old-format artifact arrives through actions/download-artifact, which
# resets every file time to the download, so the time window below dropped all 376 restored modules of O-planarpacking
# (run 48350353940: "dropped 376 ... 0 kept") and the resume did nothing. When `lean` is available, check contents
# instead: drop exactly the modules whose .olean does not hash to the value Lake recorded (`verify_build.lean`,
# Lake.Hash.ofByteArray = <stem>.olean.hash). A half-written .olean fails that check whatever its time.
HERE=$(cd "$(dirname "$0")" && pwd)
if command -v lean > /dev/null 2>&1 && out=$(lean --run "$HERE/verify_build.lean" "$lib" 2> /dev/null) && echo "$out" | grep -q '^checked '; then
  n=0
  while IFS= read -r stem; do rm -f "$stem".*; n=$((n + 1)); done < <(echo "$out" | awk '/^BAD /{print $2}')
  echo "trim (content check): $(echo "$out" | tail -1); dropped $n module(s); $(find "$lib" -name '*.olean' | wc -l) kept"
  exit 0
fi
# Run 2026-12-10T0428Z (annex LIV): verify_build.lean stopped compiling under Lean 4.35 (`String.trim`, `dropRight`
# removed), so this branch printed "no lean" while lean was present, fell back to the time window and dropped every
# restored module of O-planarpacking again (run 48415876348: "0 kept", then the 320-minute timeout). Say which it was.
if command -v lean > /dev/null 2>&1; then
  echo "trim: WARNING: content check FAILED to run (lean present): $(lean --run "$HERE/verify_build.lean" "$lib" 2>&1 | head -3 | tr '\n' ' ')"
fi
echo "trim: content check unavailable; falling back to the time window"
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
