#!/usr/bin/env bash
S=${KPROBE_DIR:?set KPROBE_DIR: holds oai/ (OpenAI checkout), pin/ (pin_env.sh), work/.lake/build (replay artifact), l4e/, nan/, probe/ (ListConsts.lean, nanoda.json)}
cd $S/probe; t0=$(date +%s)
$S/nan/target/release/nanoda_bin nanoda.json > $S/probe/nanoda.log 2>&1 & pid=$!
: > $S/probe/nanoda.rss
while kill -0 $pid 2>/dev/null; do r=$(ps -o rss= -p $pid | tr -d ' '); [ -n "$r" ] || break
  echo "$(( $(date +%s)-t0 )) $((r/1024))" >> $S/probe/nanoda.rss
  [ $((r/1024)) -gt 5800 ] && { kill -9 $pid; echo "KILLED at 5200 MB" >> $S/probe/nanoda.log; break; }
  sleep 5; done
wait $pid; echo "rc=$? secs=$(( $(date +%s)-t0 )) peak=$(sort -k2 -n $S/probe/nanoda.rss | tail -1)" >> $S/probe/nanoda.log
