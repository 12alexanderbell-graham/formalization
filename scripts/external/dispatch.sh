#!/usr/bin/env bash
# Dispatch external.yml for some manifest lines, only once the remote holds exactly the local manifest
# (run 2026-12-04T0228Z, annex LIV).
#
#   scripts/external/dispatch.sh O-indepsets [O-other ...]
#   COVERAGE_ONLY=1 scripts/external/dispatch.sh O-x ...   (coverage re-check only, not a replay verdict)
#   LC_SHARDS=20 scripts/external/dispatch.sh O-x ...      (more leanchecker shards for a large closure)
#   NANODA_SHARE=30 scripts/external/dispatch.sh O-x ...   (upstream nanoda's share of the step; the let-fvar fallback gets the rest)
#   KERNEL_SKIP=1 scripts/external/dispatch.sh O-x ...     (one-kernel replay of a validation/kernel_heavy.txt line; never PASSED)
#   LC_FROM_RUN=<run id> LC_SHARDS=<that run's n> [LC_ONLY_SHARDS='5 8'] KERNEL_SKIP=1 scripts/external/dispatch.sh O-x ...
#                                                          (leanchecker shards only, on that run's build artifact)
#   LC_FROM_RUN=<id> LC_SHARDS=32 LC_ONLY_SHARDS='25 29' LC_RETRY_MINUTES=290 scripts/external/dispatch.sh O-x
#                                                          (a heavy module's small shard with a long second attempt;
#                                                           shard numbers from scripts/external/shard_of.py; run 2026-12-19T1227Z)
#   Kernel-heavy dispatches (KERNEL_SKIP=1 or LC_FROM_RUN) pass heavy_gate.py first: at most 2 such runs active
#   (HEAVY_QUEUE_OK=1 overrides; run 2026-12-17T2027Z).
#
# Why: run 2026-12-04T0228Z pushed a manifest change, the push was rejected (the heartbeat loop had pushed a lock
# refresh a second earlier), the `git push -q ... | tail -1` pipeline hid the failure, and the dispatch ran at the
# heartbeat commit with the OLD line (run 47262127957, cancelled). The workflow reads the manifest at the head of
# main when it starts, so a dispatch is only meaningful after the manifest change is on origin/main.
# How: pull --rebase and push (three tries), refuse unless HEAD == origin/main and the remote manifest equals the
# local one, then dispatch and print the new run id (the newest workflow_dispatch run at that head).
set -uo pipefail
[ $# -ge 1 ] || { echo "usage: $0 <manifest name> [...]"; exit 2; }
root="$(git rev-parse --show-toplevel)"; cd "$root"
# Run 2026-12-17T0627Z (annex LIV): O-fourexp, O-padicschanuel, O-schdiff and O-schanuel were dispatched at least
# five times in two days, 5.5 runner-hours each, and every replay timed out on the same modules: the official Lean
# kernel needs more than 34 GB for single declarations of OpenAI's Deep/ modules (validation/kernel_heavy.txt has
# the measurements). A watchdog or swap change cannot fix that. Refuse those lines unless the caller states that
# the run has the memory (KERNEL_HEAVY_OK=1, e.g. a larger runner).
# Run 2026-12-17T0827Z (annex LIV): KERNEL_SKIP=1 dispatches the one-kernel replay of such lines (external.yml input
# kernel_skip: heavy outside modules compiled with the Lean kernel skipped and checked by nanoda alone; job
# "replay-nanoda-only (NAME)", status PASSED-NANODA-ONLY, never PASSED). Only for lines of kernel_heavy.txt.
for n in "$@"; do
  if [ "${KERNEL_SKIP:-0}" = 1 ]; then
    grep -q "^$n |" validation/kernel_heavy.txt 2>/dev/null || { echo "REFUSED: KERNEL_SKIP=1 for $n, which is not in validation/kernel_heavy.txt"; exit 1; }
  elif [ "${KERNEL_HEAVY_OK:-0}" != 1 ] && grep -q "^$n |" validation/kernel_heavy.txt 2>/dev/null; then
    echo "REFUSED: $n is in validation/kernel_heavy.txt (Lean kernel needs more memory than the runner has; KERNEL_HEAVY_OK=1 to override, or KERNEL_SKIP=1 for the one-kernel replay)"; exit 1
  fi
done
repo="$(git remote get-url origin | sed -E 's#.*github.com[:/]##; s#\.git$##')"
for i in 1 2 3; do
  git pull -q --rebase --autostash && git push -q && break  # --autostash: run 2026-12-10T1228Z, a modified status page made every pull refuse
  sleep 5
done
git fetch -q origin
if [ "$(git rev-parse HEAD)" != "$(git rev-parse origin/main)" ]; then
  echo "REFUSED: HEAD $(git rev-parse --short HEAD) != origin/main $(git rev-parse --short origin/main)"; exit 1
fi
if ! git diff --quiet origin/main -- validation/external_replays.txt; then
  echo "REFUSED: validation/external_replays.txt differs from origin/main"; exit 1
fi
for n in "$@"; do
  grep -q "^$n |" validation/external_replays.txt || { echo "REFUSED: no manifest line named $n"; exit 1; }
done
# Run 2026-12-17T2027Z (annex LIV): three kernel-heavy leanchecker runs dispatched together held all 20 runners for
# 5+ hours and the small decisive replays of two runs waited behind them; see heavy_gate.py.
if { [ "${KERNEL_SKIP:-0}" = 1 ] || [ -n "${LC_FROM_RUN:-}" ]; } && [ "${HEAVY_QUEUE_OK:-0}" != 1 ]; then
  python3 scripts/external/heavy_gate.py || exit 1
fi
head=$(git rev-parse origin/main)
# Run 2026-12-09T1628Z (annex LIV): two dispatches in a row at the same head printed the same run id (the second
# found the first's run before its own was listed). Remember the runs already at this head and print only a new one.
before=" $(gh api "repos/$repo/actions/workflows/external.yml/runs?event=workflow_dispatch&per_page=20" \
  --jq ".workflow_runs[] | select(.head_sha == \"$head\") | .id" | tr '\n' ' ') "
# COVERAGE_ONLY=1 (run 2026-12-10T0028Z): statement-level coverage re-check only, jobs named "coverage (NAME)";
# not a replay verdict (see external.yml, input coverage_only).
co=false; [ "${COVERAGE_ONLY:-0}" = 1 ] && co=true
# LC_SHARDS=n (run 2026-12-10T1028Z): leanchecker shards per line (default 4); for a closure of M modules choose
# n >= M/200 (O-gausssum, 3,595 modules: 4 shards of 900 all timed out in run 48495878063; use 20).
# Run 2026-12-18T2227Z (annex LIV): run 2026-12-18T1627Z dispatched O-erdosap (about 3,450 modules) without LC_SHARDS,
# so with 4 shards of 830-900 modules; all four timed out at 110 minutes on their second attempt (run 50339316982,
# 7 runner-hours), although the line had PASSED with 8 shards on 2026-12-10 (run 48526481334). The shard count was
# the caller's memory. When LC_SHARDS is not given, use the largest shard count any requested line last ran with
# (validation/EXTERNAL_REPLAY_STATUS.md keeps a PASSED row over a later partial one), at least 4.
if [ -z "${LC_SHARDS:-}" ] && [ -z "${LC_FROM_RUN:-}" ]; then
  LC_SHARDS=$(python3 - "$@" <<'PY'
import re, sys
best = 4
try:
    for l in open('validation/EXTERNAL_REPLAY_STATUS.md'):
        f = [x.strip() for x in l.split('|')]
        if len(f) > 4 and f[1] in sys.argv[1:]:
            best = max(best, len(re.findall(r'\b\d+:', f[4])))
except OSError:
    pass
print(best)
PY
)
  [ "$LC_SHARDS" != 4 ] && echo "LC_SHARDS not given: using $LC_SHARDS (the largest shard count these lines last ran with)"
fi
ls_=${LC_SHARDS:-4}
# Run 2026-12-16T0027Z (annex LIV): LC_SHARDS=40 was accepted here and the workflow's list job then failed
# ("lc_shards 40 outside 1-32", run 49684578297) after the dispatch had already been reported. Refuse before dispatch.
if ! [ "$ls_" -ge 1 ] 2>/dev/null || [ "$ls_" -gt 32 ]; then echo "REFUSED: LC_SHARDS=$ls_ outside 1-32 (external.yml limit)"; exit 1; fi
gh api -X POST "repos/$repo/actions/workflows/external.yml/dispatches" -f ref=main -f "inputs[only]=$*" -f "inputs[coverage_only]=$co" -f "inputs[lc_shards]=$ls_" -f "inputs[nanoda_share]=${NANODA_SHARE:-67}" -f "inputs[kernel_skip]=$([ "${KERNEL_SKIP:-0}" = 1 ] && echo true || echo false)" \
  -f "inputs[lc_from_run]=${LC_FROM_RUN:-}" -f "inputs[lc_only_shards]=${LC_ONLY_SHARDS:-}" -f "inputs[lc_retry_minutes]=${LC_RETRY_MINUTES:-110}" || exit 1
for i in $(seq 1 12); do
  sleep 5
  id=$(gh api "repos/$repo/actions/workflows/external.yml/runs?event=workflow_dispatch&per_page=5" \
    --jq ".workflow_runs[] | select(.head_sha == \"$head\") | .id" | while read -r x; do
      case "$before" in *" $x "*) ;; *) echo "$x";; esac; done | head -1)
  [ -n "$id" ] && { echo "dispatched: run $id at ${head:0:8} for: $*"; exit 0; }
done
echo "dispatched at ${head:0:8}, run id not yet listed (read it with gh api .../external.yml/runs)"
