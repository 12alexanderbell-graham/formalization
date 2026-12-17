#!/usr/bin/env bash
# Read a one-kernel (KERNEL_SKIP) replay run of external.yml (run 2026-12-17T0827Z, annex LIV).
#
#   scripts/external/read_kskip.sh <run id> [<run id> ...]
#
# For every `replay-nanoda-only (NAME)` job: conclusion; the `kernel skipped:` lines (which modules rest on nanoda
# alone); the planted control line(s); whether the let-fvar nanoda fallback ran (its control is in replay.sh only from
# 8c0fdb06 on: a fallback pass in an older run needs a re-dispatch); the program-module nanoda lines; the final status
# line or the first FAIL. For every leanchecker shard of the line: conclusion and its "left out" list, which must equal
# the replay job's skipped modules (shards stopped skipping in 8c0fdb06: a longer list in an older run means a shard
# skipped a module that no nanoda checked, so the run is not a PASSED-NANODA-ONLY). Prints VERDICT per line.
set -uo pipefail
repo="$(git remote get-url origin | sed -E 's#.*github.com[:/]##; s#\.git$##')"
for run in "$@"; do
  sha=$(gh api "repos/$repo/actions/runs/$run" --jq .head_sha)
  echo "== run $run at ${sha:0:8}"
  jobs=$(gh api "repos/$repo/actions/runs/$run/jobs?per_page=100&filter=latest" --jq '.jobs[] | "\(.id)\t\(.name)\t\(.status)\t\(.conclusion)"')
  echo "$jobs" | awk -F'\t' '$2 ~ /^replay-nanoda-only \(/' | while IFS=$'\t' read -r id name st concl; do
    line=${name#replay-nanoda-only (}; line=${line%)}
    echo "-- $line: replay job $st/$concl (job $id)"
    [ "$st" = completed ] || { echo "   VERDICT $line: RUNNING"; continue; }
    log=$(gh api "repos/$repo/actions/jobs/$id/logs" 2>/dev/null | sed -E 's/^[0-9T:.-]+Z //')
    ks=$(echo "$log" | grep -E '^ +kernel skipped: ' | sed -E 's/^ +kernel skipped: //' | sort -u)
    echo "$log" | grep -E 'kernel_skip_control: ok|FAIL: kernel_skip_control' | sed 's/^/   /' | head -3
    fb=$(echo "$log" | grep -c 'running nanoda with the program.s let-fvar patch' || true)
    echo "$log" | grep -E '^nanoda: (program module|the export)' | sed 's/^/   /' | cut -c1-220
    echo "$ks" | sed 's/^/   skipped: /'
    fin=$(echo "$log" | grep -m1 -E '^== external replay PASSED-NANODA-ONLY|^== one-kernel job|^== external replay PASSED:|^FAIL|^BLOCKER' )
    echo "   result: ${fin:0:220}"
    [ "$fb" = 0 ] || echo "   let-fvar fallback ran ($fb)"
    bad=""
    # Run 2026-12-17T1027Z (annex LIV): the shards of a run start only after every replay job of the run has finished,
    # so a line read early has no shard job at all; the loop below then found nothing wrong and the line read
    # PASSED-NANODA-ONLY with leanchecker never run (O-fourexp, O-cfourexp, O-padicschanuel at 10:40Z; a shard of
    # O-fourexp failed later). No shard job is not a pass.
    nsh=$(echo "$jobs" | awk -F'\t' -v l="leanchecker ($line, " 'index($2, l) == 1' | wc -l)
    [ "$nsh" -gt 0 ] || bad="$bad no-leanchecker-shard-job-yet(shards start after every replay job of the run)"
    for sid in $(echo "$jobs" | awk -F'\t' -v l="leanchecker ($line, " 'index($2, l) == 1 {print $1}'); do
      sc=$(echo "$jobs" | awk -F'\t' -v i="$sid" '$1 == i {print $3 "/" $4}')
      lo=$(gh api "repos/$repo/actions/jobs/$sid/logs" 2>/dev/null | grep -o 'left out (Lean kernel skipped, nanoda only): .*' | head -1 | sed 's/.*: //' | tr ' ' '\n' | sort -u)
      extra=$(comm -13 <(echo "$ks" | cut -d' ' -f1 | sort -u) <(echo "$lo" | grep -v '^$') | tr '\n' ' ')
      [ "$sc" = completed/success ] || bad="$bad shard-$sid:$sc"
      [ -z "$extra" ] || bad="$bad shard-$sid-left-out-extra:[$extra]"
    done
    case "$concl:$fin" in
      success:*PASSED-NANODA-ONLY*) v="PASSED-NANODA-ONLY" ;;
      success:*) v="PASSED (no module skipped; re-dispatch without kernel_skip for the two-kernel verdict)" ;;
      *) v="FAILED" ;;
    esac
    if [ "$fb" != 0 ] && [ "$(echo "$log" | grep -c '^kernel_skip_control: ok' || true)" -lt 2 ]; then v="$v, BUT the let-fvar fallback ran without its control: re-dispatch"; fi
    [ -z "$bad" ] || v="NOT PASSED (replay job: $v); shards:$bad"
    echo "   VERDICT $line: $v"
  done
done
