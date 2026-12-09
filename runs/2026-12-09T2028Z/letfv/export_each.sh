#!/usr/bin/env bash
S=/tmp/claude-0/-home-claude-formalization/5d1db8d9-096b-5b97-943e-fb084170f4a5/scratchpad
source ~/.elan/env; cd $S
export LEAN_PATH=$S/mods:$(lean --print-libdir)
i=0
for n in $(cat letnames.txt); do
  i=$((i+1))
  timeout 120 $S/l4e/.lake/build/bin/lean4export ExpStd -- $n > stdx/$i.ndjson 2>/dev/null || { rm -f stdx/$i.ndjson; continue; }
  echo "$i $n $(wc -l < stdx/$i.ndjson) $(grep -c letE stdx/$i.ndjson)" >> stdx/index.txt
done
echo DONE >> stdx/index.txt
