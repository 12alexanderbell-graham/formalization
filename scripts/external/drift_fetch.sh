#!/usr/bin/env bash
# Fetch the pin-drift reports of finished `drift.yml` runs into a run folder (run 2026-12-02T0428Z, annex LIV).
#
# Usage: scripts/external/drift_fetch.sh <out dir> <drift run id> [<drift run id> ...]
#   e.g. scripts/external/drift_fetch.sh runs/2026-12-02T0428Z/drift/ci 46815216565 46815226412
# Why: each run dispatched `drift.yml` with `only`, then found and unzipped its `drift-*` artifacts by hand with
# several gh api calls; the reports are the evidence a DONE verdict cites, so the step is now one command. It prints
# every report's "Direct differences" block, which the run classifies in its CLASSIFICATION.md (kept / changed).
set -euo pipefail
out=$1; shift
mkdir -p "$out"
tmp=$(mktemp -d)
for run in "$@"; do
  st=$(gh api "repos/12alexanderbell-graham/formalization/actions/runs/$run" --jq '.status + " " + (.conclusion // "")')
  echo "== drift run $run: $st"
  for a in $(gh api "repos/12alexanderbell-graham/formalization/actions/runs/$run/artifacts" --jq '.artifacts[] | select(.name|startswith("drift")) | .id'); do
    gh api "repos/12alexanderbell-graham/formalization/actions/artifacts/$a/zip" > "$tmp/$a.zip"
    (cd "$tmp" && mkdir -p "$a" && cd "$a" && unzip -o -q "../$a.zip")
    for f in "$tmp/$a"/*.md; do
      [ -e "$f" ] || continue
      cp "$f" "$out/"
      echo "-- $(basename "$f")"
      sed -n '/^Direct differences/,/^Depth 2/p' "$f" | grep '^- ' || true
    done
  done
done
rm -rf "$tmp"
