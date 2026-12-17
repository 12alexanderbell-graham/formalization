#!/usr/bin/env bash
S=/tmp/claude-0/-home-claude-formalization/b5e99aa4-5b80-5f42-a953-f0045b5c6e45/scratchpad
cd $S/probe; t0=$(date +%s)
$S/nan/target/release/nanoda_bin nanoda.json > $S/probe/nanoda.log 2>&1 & pid=$!
: > $S/probe/nanoda.rss
while kill -0 $pid 2>/dev/null; do r=$(ps -o rss= -p $pid | tr -d ' '); [ -n "$r" ] || break
  echo "$(( $(date +%s)-t0 )) $((r/1024))" >> $S/probe/nanoda.rss
  [ $((r/1024)) -gt 5800 ] && { kill -9 $pid; echo "KILLED at 5200 MB" >> $S/probe/nanoda.log; break; }
  sleep 5; done
wait $pid; echo "rc=$? secs=$(( $(date +%s)-t0 )) peak=$(sort -k2 -n $S/probe/nanoda.rss | tail -1)" >> $S/probe/nanoda.log
