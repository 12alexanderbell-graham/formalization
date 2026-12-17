#!/usr/bin/env bash
# memrun.sh <tag> <cap_MB> <file> <lean args...> : run lean at the OpenAI pin, sample RSS every 5 s, kill above cap
S=${KPROBE_DIR:?set KPROBE_DIR: holds oai/ (OpenAI checkout), pin/ (pin_env.sh), work/.lake/build (replay artifact), l4e/, nan/, probe/ (ListConsts.lean, nanoda.json)}
tag=$1; cap=$2; f=$3; shift 3
export PATH=$HOME/.elan/bin:$PATH
cd $S/pin
LP=$(lake env printenv LEAN_PATH):$S/work/.lake/build/lib/lean
t0=$(date +%s)
LEAN_PATH=$LP lean -DautoImplicit=false "$@" "$f" > $S/mem_$tag.out 2>&1 &
pid=$!
: > $S/mem_$tag.rss
while kill -0 $pid 2>/dev/null; do
  r=$(ps -o rss= -p $pid 2>/dev/null | tr -d ' '); [ -n "$r" ] || break
  echo "$(( $(date +%s) - t0 )) $((r/1024))" >> $S/mem_$tag.rss
  if [ $((r/1024)) -gt $cap ]; then kill -9 $pid; echo "KILLED at cap $cap MB after $(( $(date +%s) - t0 )) s" >> $S/mem_$tag.out; break; fi
  sleep 5
done
wait $pid; echo "rc=$? secs=$(( $(date +%s) - t0 )) peak=$(sort -k2 -n $S/mem_$tag.rss | tail -1)" >> $S/mem_$tag.out
