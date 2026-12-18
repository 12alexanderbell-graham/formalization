#!/usr/bin/env bash
# List every declaration name of an outside library build once, then search the list by the LAST name component
# (run 2026-12-18T1627Z, annex LIV; companion of fetch_build.sh and lib_probe.sh).
#
#   PIN=<pin env> scripts/external/lib_names.sh <manifest line> [<regex on the last component> ...]
#   e.g. PIN=/home/claude/ext/pin scripts/external/lib_names.sh O-finfty 'higman|embed|recurs'
#   (the build must be at $ARTROOT/<line>, default /home/claude/ext/art/<line>, from fetch_build.sh)
#
# Why: a library search with lib_probe.sh -s costs about 40 s per call (it loads Mathlib and the build) and matches
# full-name substrings, so `-s embed` on O-finfty listed 2,280 `OAI.UniversalFInfinity.*` names (every name contains
# "Universal...") and the decisive one, `OAI.Higman.NormalWords.embeds_presentation` (Higman's embedding theorem, which
# the 2026-11-27 adjudication said was "not in Lean"), was found only by filtering the last name component by hand.
# This script dumps the names once per build (cached in $NAMES_DIR/<line>.txt, auto-generated helpers dropped) and
# greps the last component, case-insensitive. Then print the statements with lib_probe.sh -p.
set -uo pipefail
LINE=$1; shift
: "${PIN:?set PIN to a pin_env.sh project}"
root="$(git rev-parse --show-toplevel)"; cd "$root"
ART=${ART:-${ARTROOT:-/home/claude/ext/art}/$LINE}
NAMES_DIR=${NAMES_DIR:-${TMPDIR:-/tmp}/lib_names}; mkdir -p "$NAMES_DIR"
out="$NAMES_DIR/$LINE.txt"
if [ ! -s "$out" ]; then
  mod=$(grep "^$LINE |" validation/external_replays.txt | awk -F' [|] ' '{print $5}')
  [ -n "$mod" ] || { echo "no manifest line $LINE"; exit 2; }
  [ -d "$ART/lib/lean" ] || { echo "no build at $ART (run scripts/external/fetch_build.sh $LINE $ART)"; exit 2; }
  top=$(echo "$mod" | cut -d. -f1)
  PIN="$PIN" ART="$ART" timeout 900 scripts/external/lib_probe.sh "$mod" -s "$top" 2>&1 \
    | grep -E "^$top\.[^ ]+ :" | awk '{print $1}' \
    | grep -v -E '\._|match_[0-9]|\.eq_[0-9]|proof_[0-9]|\.rec$|\.recOn$|\.casesOn$|\.below$|\.brecOn$|congr_simp|\.elim$|\.injEq$|\.inj$|noConfusion|sizeOf|ctorIdx|proxyType' \
    | sort -u > "$out"
fi
echo "$(wc -l < "$out") declarations of $LINE ($out)"
for re in "$@"; do
  echo "== last component ~ /$re/i"
  awk -F. '{print $NF"\t"$0}' "$out" | grep -i -E "^[^	]*($re)" | cut -f2
done
