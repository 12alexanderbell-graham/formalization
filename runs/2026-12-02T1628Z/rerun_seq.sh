#!/usr/bin/env bash
# Re-run lost leanchecker shards of one external.yml run one at a time (GitHub refuses a second job re-run
# while the run is in progress). Usage: rerun_seq.sh <run id> "<line>, <k>" ...   (run 2026-12-02T1628Z)
R=$1; shift
REPO=12alexanderbell-graham/formalization
for n in "$@"; do
  while [ "$(gh api repos/$REPO/actions/runs/$R --jq .status)" != completed ]; do sleep 120; done
  J=$(gh api "repos/$REPO/actions/runs/$R/jobs?per_page=100&filter=all" --jq ".jobs[] | select(.name==\"leanchecker ($n)\") | .id" | tail -1)
  echo "$(date -u +%H:%MZ) rerun $n job $J"; gh api -X POST repos/$REPO/actions/jobs/$J/rerun
  sleep 60
done
