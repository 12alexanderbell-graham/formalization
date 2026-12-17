#!/usr/bin/env bash
# List every unfinished external.yml run with the jobs that HAVE finished (run 2026-12-17T2027Z, annex LIV).
#
#   scripts/external/live_runs.sh
#
# Why: a run's status stays `queued` while any of its jobs waits for a runner. Run 2026-12-17T1827Z read the run
# status of 50107719003 (O140) and 50114137096 (O83) at 19:55Z, wrote "still queued", and left both verdicts for
# the next run; their `replay (...)` jobs had succeeded at 18:41Z and 18:48Z with COVERAGE 7/10 and 3/3 (only the
# leanchecker shards were waiting). Read jobs, not runs: this prints, per unfinished run, the finished replay and
# coverage jobs with their conclusion, and the count of queued / running jobs.
set -uo pipefail
repo=12alexanderbell-graham/formalization
for st in queued in_progress; do
  gh api "repos/$repo/actions/workflows/external.yml/runs?status=$st&per_page=50" --jq '.workflow_runs[] | "\(.id) \(.display_title)"'
done | sort -u | while read -r id title; do
  jobs=$(gh api "repos/$repo/actions/runs/$id/jobs?per_page=100" --jq '.jobs[] | "\(.status)\t\(.conclusion)\t\(.name)"')
  q=$(printf '%s\n' "$jobs" | awk -F'\t' '$1=="queued"' | wc -l); r=$(printf '%s\n' "$jobs" | awk -F'\t' '$1=="in_progress"' | wc -l)
  echo "run $id ($title): $q queued, $r running"
  printf '%s\n' "$jobs" | awk -F'\t' '$1=="completed" && $3 ~ /^(replay|replay-nanoda-only|coverage) \(/ {print "   finished: " $3 " -> " $2}'
done
