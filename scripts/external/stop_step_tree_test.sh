#!/usr/bin/env bash
# Test of stop_step_tree.sh (run 2026-12-17T1427Z, annex LIV). No root, no Lean, no cgroup: the by-name path.
#   bash scripts/external/stop_step_tree_test.sh      PASS/FAIL lines; exit 1 on any FAIL
# Reproduces the CI condition of run 50064969282: an earlier step's replay.sh is orphaned (its step's shell is gone)
# inside its one-module-at-a-time retry loop, with its memory watchdog subshell alive. Killing the children by name
# (what the workflow did) leaves the loop, which starts the next "leanchecker" within a second: the control must see
# one. stop_step_tree.sh must leave nothing that starts again.
# Run it only when no real replay is running on the machine (it kills every scripts/external/replay.sh).
set -u
t="$(mktemp -d)"; trap 'pkill -9 -f "$t/" 2>/dev/null; rm -rf "$t"' EXIT
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$t/bin" "$t/scripts/external"
# A process whose name is leanchecker: a small C program. A copy of `sleep` ran no fake on the hosted runner (first CI
# run of this test, job 154390611198: control 0 of 1; probably a multicall coreutils that dispatches on its own name,
# not verified), so the control failed and the test proved nothing there.
printf '#include <unistd.h>\n#include <stdlib.h>\nint main(int c, char**v){ sleep(c > 1 ? atoi(v[1]) : 30); return 0; }\n' > "$t/lc.c"
cc -o "$t/bin/leanchecker" "$t/lc.c" || { echo "FAIL: no C compiler for the fake leanchecker"; exit 1; }
cat > "$t/scripts/external/replay.sh" <<EOF
#!/usr/bin/env bash
# fake replay.sh: a watchdog subshell, and a retry loop that runs one "leanchecker" after another
( while sleep 1; do :; done ) &
for m in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do "$t/bin/leanchecker" 30 || true; done
EOF
chmod +x "$t/scripts/external/replay.sh"
fail=0
check() { if [ "$2" = "$3" ]; then echo "PASS: $1: $2"; else echo "FAIL: $1: $2 (expected $3)"; fail=1; fi; }
nlc() { pgrep -f "$t/bin/leanchecker" | while read -r p; do ps -o stat= -p "$p" 2>/dev/null; done | grep -vc '^Z'; }
orphan() { # start the fake replay.sh detached from this shell (its parent exits at once: an orphan, as on CI)
  ( cd "$t" && setsid bash "$t/scripts/external/replay.sh" > /dev/null 2>&1 < /dev/null & ) ; sleep 2
}
# Control: the old by-name kill (the workflow before this run). The loop starts another leanchecker.
orphan
check "control: orphan running (leanchecker processes)" "$(nlc)" "1"
pkill -9 -f 'lc_batch'; pkill -9 -x xargs; pkill -9 -f "$t/bin/leanchecker"; sleep 3
check "control: old kill by name leaves the loop, which starts the next leanchecker" "$(nlc)" "1"
pkill -9 -f "$t/"; sleep 1
# The fix: stop_step_tree.sh (no cgroup here: by-name path) leaves nothing that comes back.
orphan
out=$(STOP_CGROUP="$t/no-cgroup" bash "$here/stop_step_tree.sh" 2>&1); rc=$?
echo "$out" | sed 's/^/  | /'
check "stop_step_tree exit" "$rc" "0"
sleep 3
check "nothing started again after stop_step_tree (leanchecker processes)" "$(nlc)" "0"
check "no fake replay.sh left" "$(pgrep -f "$t/scripts/external/replay.sh" | grep -c .)" "0"
exit $fail
