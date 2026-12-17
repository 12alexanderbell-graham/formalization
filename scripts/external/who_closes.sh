#!/usr/bin/env bash
# Which closure modules on the manifest already state a closure of a reading claim (run 2026-12-16T2227Z, annex LIV).
#   scripts/external/who_closes.sh ReaderB.reading_cor12_exists_homogeneous [more claims ...]
# Why: run 2026-12-16T2227Z dispatched a writer for O123's `DetXDivides` from a 2026-12-12T0228Z adjudication that
# called it "next work"; the same run 0228Z had already closed it later (`ClosureDetX.lean`, on line O-hypercone),
# and the row said so, past the part that was read. Run this before planning any closure: it lists every
# `type_of% @<claim>` in the files the manifest names (Closure.*), with the manifest lines that carry them.
set -uo pipefail
# Run 2026-12-17T1627Z: the message held `_of` in backticks inside double quotes, so bash ran `_of` as a command
# ("_of: command not found") and printed an empty name. Reader namespaces repeat across families (ReaderB.readingExistsUnique
# is both O140's and O-brenier's claim): check the printed manifest line is the family's own before trusting a hit.
root="$(git rev-parse --show-toplevel)"; cd "$root"
[ $# -ge 1 ] || { echo "usage: $0 <Reader.claim> ..."; exit 2; }
for c in "$@"; do
  found=0
  while IFS='|' read -r name _ _ _ _ _ _ extra; do
    for kv in $extra; do
      mod=${kv%%=*}; f=${kv#*=}
      case "$mod" in Closure.*) ;; *) continue ;; esac
      [ -f "$f" ] || continue
      while IFS= read -r hit; do
        echo "$c: CLOSURE STATED (read its hypotheses: an '_of' closure is conditional) in $f:${hit%%:*} (line ${name// /}, module $mod)"; found=1
      done < <(grep -n "type_of% @$c\b" "$f" | grep -v '^[0-9]*:\s*--' || true)
    done
  done < <(grep -v '^#' validation/external_replays.txt)
  [ $found = 0 ] && echo "$c: no closure stated in any manifest module"
done
exit 0
