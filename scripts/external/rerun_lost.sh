#!/usr/bin/env bash
# Re-run the lost leanchecker shards of recent external.yml runs (run 2026-12-04T1828Z, annex LIV).
#
#   scripts/external/rerun_lost.sh [number of recent runs to read, default 40] [--dry]
#
# Why: runs 1428Z, 1628Z and 1828Z of 2026-12-04 each found shards whose runner was lost ("lost communication",
# log 404, the leanchecker step with no conclusion), five in 1628Z-1828Z alone, after both memory watchdogs were in
# place; every one passed when its run's failed jobs were re-run, and each run re-ran them by hand, one at a time,
# when it happened to read that run. This does it for every recent run at the start of a run.
# How: for each completed external.yml run with conclusion failure, list the latest attempt's failed jobs; if
# every failed job is a `leanchecker (...)` shard and each has a step with no conclusion (the lost-runner signature;
# a shard that FAILED on the proof has a concluded failing step and is never re-run), POST rerun-failed-jobs
# (same run, same build artifact, only the failed shards). Anything else is listed and left alone. A run whose
# failed lines all appear in a newer run (runs are read newest first) is superseded and skipped.
set -uo pipefail
N=${1:-40}; DRY=${2:-}
root="$(git rev-parse --show-toplevel)"; cd "$root"
repo="$(git remote get-url origin | sed -E 's#.*github.com[:/]##; s#\.git$##')"
runs=$(gh api "repos/$repo/actions/workflows/external.yml/runs?per_page=$N" \
  --jq '.workflow_runs[] | "\(.id) \(.status)/\(.conclusion) \(.display_title)"')
seen=" "
lines_of() { sed -E 's/^(replay|leanchecker) \(([^,)]*).*/\2/' | sort -u; }
while read -r r st title; do
  all=$(gh api "repos/$repo/actions/runs/$r/jobs?per_page=100&filter=latest" \
    --jq '.jobs[] | "\(.id)\t\(.name)\t\(.conclusion)\t\([.steps[] | select(.conclusion==null)] | length)"')
  newer="$seen"
  for l in $(echo "$all" | cut -f2 | grep -E '^(replay|leanchecker) \(' | lines_of); do seen="$seen$l "; done
  [ "$st" = "completed/failure" ] || continue
  jobs=$(echo "$all" | awk -F'\t' '$3=="failure"{print $1"\t"$2"\t"$4}')
  [ -z "$jobs" ] && continue
  sup=1
  for l in $(echo "$jobs" | cut -f2 | lines_of); do case "$newer" in *" $l "*) ;; *) sup=0 ;; esac; done
  [ "$sup" = 1 ] && { echo "superseded $r: $(echo "$jobs" | cut -f2 | tr '\n' ';')"; continue; }
  ok=1; gone=""
  # Run 2026-12-16T0627Z (auditor proposal, annex LIV): check the run's build artifacts BEFORE re-running a lost
  # shard. The check below only caught the second re-run (a shard whose re-run already said "Artifact not found").
  # A-lat-papers2to4 shard 2 of 48938746407 lost its runner on 2026-12-12 and was re-run on 2026-12-16, two days
  # after its `ext-build-A-lat-papers2to4` artifact (retention two days) had expired: the shard rebuilt 3,026
  # modules inside the 42-minute leanchecker step, timed out, failed again in the resumed build, and cost 2 h 19 min
  # of runner time and one more run before anyone could see that no re-run could pass. Unexpired artifacts of the run:
  # Run 2026-12-20T1027Z (annex LIV): a leanchecker-only dispatch (dispatch.sh with LC_FROM_RUN; title "External
  # replay: leanchecker shards of run N (...)") restores the build of run N and uploads none of its own, so its
  # own artifact list is always empty: 50594124960 (O-shaav, one shard timed out, not lost) was printed as
  # "RE-DISPATCH ... build artifact gone", which would have sent a run to rebuild 5,494 modules (about two hours)
  # while ext-build-O-shaav of 50584079620 had two days left. Read the source run's artifacts too, and check them
  # only for a lost shard (a shard that concluded its failure is left alone below whatever the artifacts say).
  src=$(echo "$title" | sed -nE 's/.*leanchecker shards of run ([0-9]+).*/\1/p')
  live=" $(for a in $r $src; do gh api "repos/$repo/actions/runs/$a/artifacts?per_page=100" </dev/null 2>/dev/null \
    --jq '.artifacts[] | select(.expired == false) | .name'; done | tr '\n' ' ') "
  while IFS=$'\t' read -r jid name lost; do
    case "$name" in leanchecker*) [ "$lost" -gt 0 ] || ok=0 ;; *) ok=0 ;; esac
    case "$name" in leanchecker*) l=$(echo "$name" | lines_of)
      [ "$lost" -gt 0 ] && case "$live" in *" ext-build-$l "*) ;; *) ok=0; gone="$gone $l" ;; esac ;; esac
    # Run 2026-12-09T0028Z (annex LIV): a lost shard re-run after the line's build artifact expired (two days) and
    # its cache entry was evicted fails with "Artifact not found" and an empty cache key (O-minuncut-capxc shard 4,
    # 47481310220, re-run on 2026-12-09); re-running it again can never pass. Name such lines for a fresh dispatch. (grep without -q: under pipefail
    # grep -q closes the pipe early and the SIGPIPE of gh made the test false.)
    case "$name" in leanchecker*) if [ "$lost" -eq 0 ] && gh api "repos/$repo/actions/jobs/$jid/logs" </dev/null 2>/dev/null \
        | grep "Artifact not found for name: ext-build-" >/dev/null; then gone="$gone $(echo "$name" | lines_of)"; fi ;; esac
  done <<< "$jobs"
  [ -n "$gone" ] && echo "RE-DISPATCH $r (build artifact gone or expired; re-running cannot pass): scripts/external/dispatch.sh$(echo $gone | tr ' ' '\n' | sort -u | sed 's/^/ /' | tr -d '\n')"
  names=$(echo "$jobs" | cut -f2 | tr '\n' ';')
  if [ "$ok" = 1 ]; then
    if [ "$DRY" = "--dry" ]; then echo "would re-run $r: $names"
    else gh api -X POST "repos/$repo/actions/runs/$r/rerun-failed-jobs" >/dev/null && echo "re-run $r (lost shards): $names" \
      || echo "could not re-run $r: $names"; fi
  elif [ -z "$gone" ]; then
    echo "left alone $r (a failure that is not a lost shard): $names"
  fi
done <<< "$runs"
