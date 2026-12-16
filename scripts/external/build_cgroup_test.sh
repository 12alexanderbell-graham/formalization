#!/usr/bin/env bash
# Test of build_cgroup.sh and replay.sh's mem_avail_mb against a fake cgroup tree (run 2026-12-16T1827Z). No root needed.
#   bash scripts/external/build_cgroup_test.sh        -> "build_cgroup_test: OK" or the first failing check
set -u
here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
fail() { echo "build_cgroup_test: FAIL: $*"; exit 1; }
printf 'MemTotal:       16384000 kB\nMemAvailable:    9000000 kB\n' > "$t/meminfo"

# 1. no cgroup v2 controller file: not capped, empty path, exit 0
mkdir -p "$t/none"
out=$(CG_ROOT="$t/none" MEMINFO="$t/meminfo" bash "$here/build_cgroup.sh" 4242 2>"$t/err"); rc=$?
[ "$rc" = 0 ] && [ -z "$out" ] && grep -q "NOT CAPPED" "$t/err" || fail "missing controller: rc=$rc out='$out'"

# 2. controller present: cgroup made, memory.max = (16000 - 2560) MB, pid written, swap unlimited
mkdir -p "$t/v2/replay-build"; echo "cpu io memory pids" > "$t/v2/cgroup.controllers"; echo "cpu io memory pids" > "$t/v2/cgroup.subtree_control"
: > "$t/v2/replay-build/memory.swap.max"
out=$(CG_ROOT="$t/v2" MEMINFO="$t/meminfo" bash "$here/build_cgroup.sh" 4242 2>"$t/err"); rc=$?
[ "$rc" = 0 ] && [ "$out" = "$t/v2/replay-build" ] || fail "capped: rc=$rc out='$out' err=$(cat "$t/err")"
[ "$(cat "$t/v2/replay-build/memory.max")" = $(( (16000 - 2560) * 1048576 )) ] || fail "memory.max $(cat "$t/v2/replay-build/memory.max")"
[ "$(cat "$t/v2/replay-build/cgroup.procs")" = 4242 ] || fail "cgroup.procs"
[ "$(cat "$t/v2/replay-build/memory.swap.max")" = max ] || fail "memory.swap.max"

# 3. too little RAM for the reserve: not capped
printf 'MemTotal:        3000000 kB\nMemAvailable:    2000000 kB\n' > "$t/small"
out=$(CG_ROOT="$t/v2" MEMINFO="$t/small" bash "$here/build_cgroup.sh" 4242 2>"$t/err"); [ -z "$out" ] || fail "small RAM capped"

# 4. mem_avail_mb: the smaller of MemAvailable (8789 MB) and memory.max - anon
src=$(sed -n '/^mem_avail_mb() {/,/^}/p' "$here/replay.sh"); [ -n "$src" ] || fail "mem_avail_mb not found in replay.sh"
eval "$src"
c="$t/v2/replay-build"
printf 'anon %d\nfile 999999999\n' $(( 10000 * 1048576 )) > "$c/memory.stat"
v=$(MEMINFO="$t/meminfo" REPLAY_CGROUP="$c" mem_avail_mb); [ "$v" = $(( 13440 - 10000 )) ] || fail "cgroup headroom $v"
printf 'anon %d\n' $(( 1000 * 1048576 )) > "$c/memory.stat"
v=$(MEMINFO="$t/meminfo" REPLAY_CGROUP="$c" mem_avail_mb); [ "$v" = 8789 ] || fail "machine headroom $v"
v=$(MEMINFO="$t/meminfo" REPLAY_CGROUP="" mem_avail_mb); [ "$v" = 8789 ] || fail "no cgroup $v"
echo max > "$c/memory.max"
v=$(MEMINFO="$t/meminfo" REPLAY_CGROUP="$c" mem_avail_mb); [ "$v" = 8789 ] || fail "memory.max=max $v"
echo "build_cgroup_test: OK"
