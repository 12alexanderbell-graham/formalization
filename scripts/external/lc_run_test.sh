#!/usr/bin/env bash
# Test of replay.sh's lc_run (run 2026-12-17T1227Z, annex LIV): when the `timeout` (or `lake`) above a leanchecker
# process is killed (exit 137, as the cgroup OOM killer did to the first module of three O-fourexp shard retries in
# run 50013734008), the leanchecker below it must not keep running into the next module's one-at-a-time retry.
# No root, no Lean: `lake` is a fake on PATH whose `lake env leanchecker M` starts a child named leanchecker (a
# small C program that sleeps) and waits for it.
#   bash scripts/external/lc_run_test.sh        prints PASS or FAIL lines; exit 1 on any FAIL
# Positive twin: a leanchecker that exits 0 returns 0 and leaves nothing behind; a rejection (exit 1) returns 1.
# Live processes only: on the hosted runner a killed process whose parent also died stays a zombie for a while (the
# first CI run of this test, job of run 50055274663, counted it in cases 2-4); a zombie holds no memory.
set -u
here="$(cd "$(dirname "$0")" && pwd)"
t="$(mktemp -d)"; trap 'pkill -9 -f "$t/bin/" 2>/dev/null; rm -rf "$t"' EXIT
mkdir -p "$t/bin"
awk '/^lc_run\(\) \{/,/^}/' "$here/replay.sh" > "$t/fns.sh"
grep -q '^lc_run() {' "$t/fns.sh" || { echo "FAIL: lc_run not found in replay.sh"; exit 1; }
printf '#include <unistd.h>\n#include <stdlib.h>\nint main(int c, char**v){ sleep(atoi(getenv("LC_SLEEP"))); return atoi(getenv("LC_RC")); }\n' > "$t/lc.c"
cc -o "$t/bin/leanchecker" "$t/lc.c" || { echo "FAIL: no C compiler for the fake leanchecker"; exit 1; }
cat > "$t/bin/lake" <<EOF2
#!/usr/bin/env bash
# fake: lake env leanchecker M  ->  run the fake leanchecker as a child and wait (not exec), like lake does
shift; "$t/bin/\$@" & c=\$!; wait \$c
EOF2
chmod +x "$t/bin/lake"
fail=0
# Run 2026-12-17T1427Z: count this test's own fake leancheckers only. Counting every leanchecker on the machine made
# the test fail in run 50064969282 on an orphaned first attempt's leanchecker (a real one, not lc_run's): the machine
# is now cleared and checked by stop_step_tree.sh before this test runs, so this test judges lc_run alone.
nlc() { pgrep -f "$t/bin/leanchecker" | while read -r p; do ps -o stat= -p "$p" 2>/dev/null; done | grep -vc '^Z'; }
check() { if [ "$2" = "$3" ]; then echo "PASS: $1: $2"; else echo "FAIL: $1: $2 (expected $3)"; fail=1; fi; }
# 1. the timeout above leanchecker is SIGKILLed 2 s in: lc_run returns 137 and no leanchecker is left
out=$(cd "$t" && export PATH="$t/bin:$PATH" LC_SLEEP=60 LC_RC=0 LC_TIMEOUT=100; . ./fns.sh
  ( sleep 2; pkill -9 -x timeout ) & lc_run M 2> err.log; rc=$?; sleep 1
  echo "$rc $(nlc)"; cat err.log >&2)
check "timeout killed under a running leanchecker (rc, leanchecker left)" "$out" "137 0"
# 2. positive twin: leanchecker succeeds
out=$(cd "$t" && export PATH="$t/bin:$PATH" LC_SLEEP=1 LC_RC=0 LC_TIMEOUT=100; . ./fns.sh
  lc_run M; echo "$? $(nlc)")
check "leanchecker accepts (rc, leanchecker left)" "$out" "0 0"
# 3. a rejection still fails
out=$(cd "$t" && export PATH="$t/bin:$PATH" LC_SLEEP=1 LC_RC=1 LC_TIMEOUT=100; . ./fns.sh
  lc_run M 2>/dev/null; echo "$? $(nlc)")
check "leanchecker rejects (rc, leanchecker left)" "$out" "1 0"
# 4. timeout still applies (rc 124)
out=$(cd "$t" && export PATH="$t/bin:$PATH" LC_SLEEP=60 LC_RC=0 LC_TIMEOUT=2; . ./fns.sh
  lc_run M 2>/dev/null; echo "$? $(nlc)")
check "time limit (rc, leanchecker left)" "$out" "124 0"
exit $fail
