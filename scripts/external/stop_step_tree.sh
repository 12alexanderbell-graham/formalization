#!/usr/bin/env bash
# Stop EVERY process an earlier step of this job left behind (run 2026-12-17T1427Z, annex LIV), not only the ones
# whose names we thought of.
#   sudo bash scripts/external/stop_step_tree.sh [cgroup dir]      (default /sys/fs/cgroup/replay-build)
# Exit 0 when nothing is left; exit 1 (and the names of what is left) otherwise.
#
# Why: when GitHub stops a step at its time limit, the step's shell dies but the processes it started keep running.
# The workflow killed them by name (leanchecker, xargs, lc_batch; lake, lean, nanoda), never the `replay.sh` shell
# itself. So the first attempt's replay.sh, in its one-module-at-a-time retry loop, started the NEXT module's
# leanchecker a second after the kill, and its memory watchdog (a subshell of replay.sh, also alive) counted that
# process plus the second attempt's own and killed the larger as "parallel". Evidence, run 50064969282 (O-fourexp
# shards 3, 6, 8, 14, first attempts stopped at 42 min inside the retry loop): "before the second attempt:
# leanchecker processes 0", then one second later lc_run_test.sh counted a live leanchecker that none of its fakes
# was (shards 3, 8, 14: test FAIL, second attempt never ran); in shard 6 the test passed and the second attempt's
# BaseTransport and DOrdinary died with exit 137 while the cgroup's oom_kill count stayed 0 and no watchdog line of
# the second attempt was printed: the orphan watchdog killed them. Run 2026-12-17T1227Z had read the same symptom
# (run 50013734008) as a leanchecker left behind by a killed `timeout`; that fix was right but not the cause.
#
# How: every process the earlier step started is in the step's memory cgroup (build_cgroup.sh moves the step's shell
# there before anything starts, whatever process group `timeout` puts its child in), so the cgroup is the complete
# list: cgroup.kill (Linux >= 5.14), else SIGKILL to every pid in cgroup.procs, repeated until it is empty. Without a
# cgroup (NOT CAPPED), the replay.sh shells and their children are killed by name, as before plus replay.sh itself.
# Then wait until no replay.sh, lc_batch, xargs, timeout-of-lake, lake, lean, leanchecker or nanoda process is alive
# for 5 s in a row (zombies hold no memory and are not counted).
# Test: scripts/external/stop_step_tree_test.sh (an orphaned fake replay.sh that keeps starting leancheckers).
set -u
cg=${1:-${STOP_CGROUP:-/sys/fs/cgroup/replay-build}}
say() { echo "stop_step_tree: $*"; }
live() { # processes that belong to a replay, by name or command line; zombies excluded
  { pgrep -f 'scripts/external/replay\.sh' ; pgrep -f 'lc_batch' ; pgrep -x xargs ; pgrep -x lake ; pgrep -x lean ;
    pgrep -x leanchecker ; pgrep -x nanoda ; } 2>/dev/null | sort -u | while read -r p; do
    [ "$p" = "$$" ] && continue
    s=$(ps -o stat= -p "$p" 2>/dev/null) || continue
    case "$s" in Z*) continue ;; esac
    echo "$p $(ps -o comm= -p "$p" 2>/dev/null)"
  done
}
if [ -d "$cg" ] && [ -r "$cg/cgroup.procs" ]; then
  n0=$( { grep -c . "$cg/cgroup.procs" 2>/dev/null || true; } | head -1)
  say "cgroup $cg holds ${n0:-0} processes of the earlier step"
  for i in $(seq 1 30); do
    procs=$(cat "$cg/cgroup.procs" 2>/dev/null | grep -v "^$$\$" || true)
    [ -z "$procs" ] && break
    if [ -w "$cg/cgroup.kill" ]; then echo 1 > "$cg/cgroup.kill" 2>/dev/null || kill -9 $procs 2>/dev/null
    else kill -9 $procs 2>/dev/null; fi
    sleep 1
  done
  say "cgroup $cg now holds $( { grep -c . "$cg/cgroup.procs" 2>/dev/null || true; } | head -1) processes"
else
  say "no cgroup at $cg: stopping by name"
fi
# By name too (a step that ran without the cgroup cap, or a process started outside it). replay.sh first, so its
# loops cannot start another child after the children are killed.
pkill -9 -f 'scripts/external/replay\.sh' 2>/dev/null; pkill -9 -f 'lc_batch' 2>/dev/null; pkill -9 -x xargs 2>/dev/null
pkill -9 -x leanchecker 2>/dev/null; pkill -9 -x lake 2>/dev/null; pkill -9 -x lean 2>/dev/null; pkill -9 -x nanoda 2>/dev/null
quiet=0
for i in $(seq 1 60); do
  left=$(live)
  if [ -z "$left" ]; then quiet=$((quiet + 1)); [ "$quiet" -ge 5 ] && break
  else quiet=0; pkill -9 -f 'scripts/external/replay\.sh' 2>/dev/null; kill -9 $(echo "$left" | awk '{print $1}') 2>/dev/null; fi
  sleep 1
done
left=$(live)
if [ -n "$left" ]; then say "FAIL: still alive after 60 s: $(echo "$left" | tr '\n' ';')"; exit 1; fi
say "nothing of the earlier step is alive (5 s quiet)"
