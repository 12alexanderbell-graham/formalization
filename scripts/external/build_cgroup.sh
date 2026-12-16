#!/usr/bin/env bash
# Put a step's shell (and so every lake, lean, leanchecker and nanoda process it starts) into a memory cgroup capped
# below the runner's RAM (run 2026-12-16T1827Z, annex LIV). Used by the replay and leanchecker jobs of external.yml.
#   sudo bash scripts/external/build_cgroup.sh <pid> [reserve MB]     (default reserve 2560 MB)
# prints the cgroup path on its last line (empty when no cap could be set).
#
# Why: OpenAI's transcendence closures have single modules that need 12-14 GB and more on the 16 GB runner. Every
# guard so far (pause the other lean processes, one lean slot, 20 GB swap, kill the largest when swap is nearly full)
# works on the build, and the runner was still lost with no log: O-fourexp 49703447838, 49735790674 and 49797288389
# ("The hosted runner lost communication with the server", 78 min in, swap file 20 GB), O-schanuel 49720307510,
# O-padicschanuel 49742375130 and O-schdiff 49744191593 (replay jobs). The cause the guards cannot reach: once one
# process outgrows RAM, the kernel reclaims pages machine-wide, the runner agent's own pages included, and an agent
# that is swapped out misses its heartbeats. A cgroup with memory.max below RAM makes the kernel reclaim (swap) only
# the build's pages when the build is at its limit, so the agent keeps its RAM; the build is slower under the cap,
# never different (same modules, same commands, same checks). Swap stays unlimited for the cgroup.
#
# The replay.sh watchdogs read the cgroup's headroom (memory.max minus its anonymous memory) through
# REPLAY_CGROUP, so "MemAvailable" in their lines is the smaller of the machine's and the cgroup's.
# Test (CG_ROOT=<dir> with fake files, no root needed): scripts/external/build_cgroup_test.sh.
set -u
pid=${1:?pid}; reserve=${2:-${BUILD_CG_RESERVE_MB:-2560}}
root=${CG_ROOT:-/sys/fs/cgroup}
cg="$root/replay-build"
say() { echo "build_cgroup: $*" >&2; }
if [ ! -f "$root/cgroup.controllers" ] || ! grep -qw memory "$root/cgroup.controllers"; then
  say "NOT CAPPED: no cgroup v2 memory controller at $root (the build runs as before, without the cap)"; echo ""; exit 0
fi
grep -qw memory "$root/cgroup.subtree_control" 2>/dev/null || echo "+memory" > "$root/cgroup.subtree_control" 2>/dev/null \
  || { say "NOT CAPPED: could not enable the memory controller below $root"; echo ""; exit 0; }
mkdir -p "$cg" || { say "NOT CAPPED: could not create $cg"; echo ""; exit 0; }
total_kb=$(awk '/^MemTotal:/{print $2}' "${MEMINFO:-/proc/meminfo}")
max_b=$(( (total_kb / 1024 - reserve) * 1024 * 1024 ))
[ "$max_b" -gt $((2 * 1024 * 1024 * 1024)) ] || { say "NOT CAPPED: RAM $((total_kb / 1024)) MB leaves no room after the ${reserve} MB reserve"; echo ""; exit 0; }
echo "$max_b" > "$cg/memory.max" || { say "NOT CAPPED: could not write $cg/memory.max"; echo ""; exit 0; }
[ -f "$cg/memory.swap.max" ] && echo max > "$cg/memory.swap.max" 2>/dev/null
echo "$pid" > "$cg/cgroup.procs" || { say "NOT CAPPED: could not move pid $pid into $cg"; echo ""; exit 0; }
say "pid $pid in $cg: memory.max $((max_b / 1024 / 1024)) MB of $((total_kb / 1024)) MB RAM (${reserve} MB kept for the runner agent), swap $(cat "$cg/memory.swap.max" 2>/dev/null || echo '?')"
echo "$cg"
