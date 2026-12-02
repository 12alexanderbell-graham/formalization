#!/usr/bin/env bash
# Re-run the lost leanchecker shards of one external.yml run (run 2026-12-02T1628Z, annex LIV).
#   rerun_seq.sh <run id>
# Waits until the run is completed, then, if every failed job of its latest attempt is a leanchecker shard,
# re-runs them all at once (POST .../runs/<id>/rerun-failed-jobs; same run, same build artifact). A failed
# replay job is not re-run here (its re-run would re-run every shard of the run): dispatch that line with `only`.
# Why not one job at a time: GitHub allows a single-job re-run only for jobs of the current attempt, and the
# first single-job re-run starts a new attempt (`Only jobs from the current attempt can be re-run`, 18:42Z).
R=$1; REPO=12alexanderbell-graham/formalization
api() { local i out; for i in 1 2 3 4 5 6; do out=$(gh api "$@" 2>/dev/null) && { printf '%s\n' "$out"; return 0; }; sleep 20; done; return 1; }  # the API answered 502 often on 2026-12-02
while [ "$(api repos/$REPO/actions/runs/$R --jq .status)" != completed ]; do sleep 120; done
F=""; for p in 1 2 3 4; do
  J=$(api "repos/$REPO/actions/runs/$R/jobs?per_page=50&page=$p&filter=latest" --jq '.jobs[] | select(.conclusion=="failure" or .conclusion=="cancelled") | .name') || { echo "API unreachable"; exit 2; }
  F="$F$J"$'\n'
done; F=$(printf '%s' "$F" | sed '/^$/d' | sort -u)
echo "$(date -u +%H:%MZ) run $R failed jobs:"; echo "$F"
if [ -z "$F" ]; then echo "nothing to re-run"; exit 0; fi
if echo "$F" | grep -qv '^leanchecker ('; then echo "a non-shard job failed: not re-run (dispatch the line with only)"; exit 1; fi
api -X POST repos/$REPO/actions/runs/$R/rerun-failed-jobs && echo "re-run requested"
