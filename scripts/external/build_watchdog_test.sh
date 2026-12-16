#!/usr/bin/env bash
# Test of replay.sh's build_watchdog and lc_watchdog (run 2026-12-16T2027Z, annex LIV): a lean (leanchecker) process
# running ALONE under memory pressure must be left to swap while swap is free, and killed only when free swap is
# below BUILD_MIN_SWAP_FREE_MB (LC_MIN_SWAP_FREE_MB).
# The old code killed it whatever the swap (O-schanuel 49797288389: eight kills of four 14 GB modules, 16-19 GB of
# swap free). No root, no real memory pressure: MemAvailable comes from a fake meminfo (MEMINFO), swap from a fake
# `free` on PATH, and the "lean" process is a small C program that sleeps.
#   bash scripts/external/build_watchdog_test.sh        prints PASS or FAIL lines; exit 1 on any FAIL
set -u
here="$(cd "$(dirname "$0")" && pwd)"
t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT
mkdir -p "$t/bin"
awk '/^mem_avail_mb\(\) \{/,/^}/' "$here/replay.sh" > "$t/fns.sh"
awk '/^build_watchdog\(\) \{/,/^}/' "$here/replay.sh" >> "$t/fns.sh"
awk '/^  lc_watchdog\(\) \{/,/^  }/' "$here/replay.sh" >> "$t/fns.sh"
grep -q '^  lc_watchdog() {' "$t/fns.sh" || { echo "FAIL: lc_watchdog not found in replay.sh"; exit 1; }
printf '#include <unistd.h>\nint main(){ sleep(40); return 0; }\n' > "$t/lean.c"
cc -o "$t/bin/lean" "$t/lean.c" || { echo "FAIL: no C compiler for the fake lean"; exit 1; }
cp "$t/bin/lean" "$t/bin/leanchecker"
cat > "$t/bin/free" <<'EOF'
#!/bin/sh
echo "              total        used        free"
echo "Mem:          16000       15300        700"
echo "Swap:         20480        $((20480 - FAKE_SWAP_FREE))        ${FAKE_SWAP_FREE}"
EOF
chmod +x "$t/bin/free"
printf 'MemTotal: 16384000 kB\nMemAvailable: 700000 kB\n' > "$t/meminfo"
fail=0
case_() { # swap_free_mb expected(ALIVE|KILLED) [process name, watchdog function]
  local got proc=${3:-lean} wd=${4:-build_watchdog}
  got=$(cd "$t" && export PATH="$t/bin:$PATH" MEMINFO="$t/meminfo" FAKE_SWAP_FREE="$1" LC_MIN_AVAIL_MB=1200 LC_MAX_SWAP_MB=2000
    mkdir -p lc_running; "$t/bin/$proc" X.lean & lp=$!
    . ./fns.sh; : > build_watchdog_kills.txt
    ( "$wd" ) > wd.log 2>&1 & w=$!
    sleep 25; kill "$w" 2>/dev/null
    if kill -0 "$lp" 2>/dev/null; then echo ALIVE; kill "$lp"; else echo KILLED; fi) 2>/dev/null
  if [ "$got" = "$2" ]; then echo "PASS: lone $proc ($wd), MemAvailable 683 MB, swap free $1 MB: $got"
  else echo "FAIL: lone $proc ($wd), MemAvailable 683 MB, swap free $1 MB: $got (expected $2)"; fail=1; fi
}
case_ 19980 ALIVE
case_ 800 KILLED
case_ 19980 ALIVE leanchecker lc_watchdog
case_ 800 KILLED leanchecker lc_watchdog
exit $fail
