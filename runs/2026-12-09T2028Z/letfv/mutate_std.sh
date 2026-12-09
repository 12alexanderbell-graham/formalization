#!/usr/bin/env bash
# run mutate.py on each per-declaration Std export under 40k lines (run 2026-12-09T2028Z)
S=/tmp/claude-0/-home-claude-formalization/5d1db8d9-096b-5b97-943e-fb084170f4a5/scratchpad; cd $S
LC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker
M=/home/claude/formalization/runs/2026-12-09T2028Z/letfv/mutate.py
done_n=0
while true; do
  while read -r i n lines lets; do
    [ "$i" = DONE ] && { echo ALLDONE; exit 0; }
    [ -e stdm2/$i.log ] && continue
    mkdir -p stdm2
    if [ "$lines" -gt 60000 ] || [ "$lets" -eq 0 ]; then echo "skip $lines $lets" > stdm2/$i.log; continue; fi
    ONLY="$n" nice -n 19 python3 $M stdx/$i.ndjson stdm2/out_$i $LC nanoda_up/target/release/nanoda_bin nanoda_pt/target/release/nanoda_bin 8 20 > stdm2/$i.log 2>&1
    echo "$i $n rc=$? $(grep -m1 'mutants:' stdm2/$i.log) $(grep -m1 disagreements stdm2/$i.log)"
  done < stdx/index.txt
  sleep 20
done
