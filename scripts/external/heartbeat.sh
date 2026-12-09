#!/usr/bin/env bash
# Keep a lock's heartbeat fresh while the session waits on long subagent calls (run 2026-12-02T1228Z, annex LIV).
#
#   scripts/external/heartbeat.sh <LOCKFILE> <minutes> <stop-file> [<now-file>] &
#                                                    e.g. EXTERNAL_LOCK 15 <scratchpad>/hb.stop <scratchpad>/now
#
# Why: the orchestrator blocks while its readers and closure writers run (each 10-90 min). Run 2026-12-02T1228Z
# waited 95 min on three closure agents; its EXTERNAL_LOCK heartbeat reached 39 min (the takeover threshold is 40)
# and run 1428Z almost took the external test over from a live run. A heartbeat that depends on the orchestrator
# being free cannot survive a long subagent call; this loop does not.
# How: it works in its own clone (no index locks shared with the session's clone): every <minutes> it pulls, rewrites
# the "Heartbeat HH:MMZ" field of <LOCKFILE> (only that field), commits with the skip marker and pushes. It stops
# when <stop-file> exists or when <LOCKFILE> no longer exists on origin/main (the lock was released). While it runs
# the session must not edit the heartbeat field itself (it may edit the rest of the lock; a rebase keeps both).
set -uo pipefail
LOCKF=$1; MIN=$2; STOP=$3; NOWF=${4:-}
# Auditor 2026-12-09T0628Z (annex LIV, proposed): the holder's current step was invisible to concurrent runs (the LOCK
# line names a plan, not the step), so an auditor and the holder proved the same lemma in the same hour. With a
# <now-file>, every beat copies its first line into a "Now: ... (HH:MMZ)" line of the lock files this run holds; the
# session only rewrites that local file when it starts a step (echo 'closing reader A cor:plane' > <now-file>).
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
url="$(git -C "$root" remote get-url origin)"
dir="$(mktemp -d)/hb"
git clone -q --depth 20 "$url" "$dir" || exit 1
cd "$dir"
git config user.name "$(git -C "$root" config user.name || echo Claude)"
git config user.email "$(git -C "$root" config user.email || echo noreply@anthropic.com)"
while [ ! -e "$STOP" ]; do
  sleep $((MIN * 60))
  [ -e "$STOP" ] && break
  git pull -q --rebase origin main || { git rebase --abort 2>/dev/null; git reset -q --hard origin/main; continue; }
  [ -f "$LOCKF" ] || { echo "heartbeat: $LOCKF released on origin/main, stopping"; break; }
  t=$(date -u +%H:%M)
  sed -i "s/Heartbeat [0-9:]*Z/Heartbeat ${t}Z/" "$LOCKF"
  if [ -n "$NOWF" ] && [ -s "$NOWF" ]; then
    now="$(head -1 "$NOWF" | tr -d '\r')"
    sed -i '/^Now: /d' "$LOCKF"; printf 'Now: %s (%sZ)\n' "$now" "$t" >> "$LOCKF"
  fi
  git add "$LOCKF"
  # Run 2026-12-09T0428Z (annex LIV, auditor 0228Z proposal 5): a run holding both locks kept only EXTERNAL_LOCK
  # fresh, so by 48.4 its LOCK looked dead after 150 min while the run was alive. Refresh every other lock file
  # held by the same run too.
  me="$(grep -o 'Run [0-9TZ-]*' "$LOCKF" | head -1)"
  for other in LOCK EXTERNAL_LOCK; do
    [ "$other" = "$LOCKF" ] && continue
    [ -f "$other" ] && [ -n "$me" ] && [ "$(grep -o 'Run [0-9TZ-]*' "$other" | head -1)" = "$me" ] || continue
    sed -i "s/Heartbeat [0-9:]*Z/Heartbeat ${t}Z/" "$other"
    if [ -n "$NOWF" ] && [ -s "$NOWF" ]; then
      sed -i '/^Now: /d' "$other"; printf 'Now: %s (%sZ)\n' "$now" "$t" >> "$other"
    fi
    git add "$other"
  done
  git commit -q -m "$(head -c 40 "$LOCKF" | grep -o 'Run [0-9TZ-]*'): heartbeat ${t}Z (scripts/external/heartbeat.sh) [skip ci]" || continue
  for i in 1 2 3; do git push -q origin HEAD:main && break; git pull -q --rebase origin main; done
  echo "heartbeat ${t}Z pushed"
done
