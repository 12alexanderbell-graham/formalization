#!/usr/bin/env bash
# Run each line of queries.txt through ReadOlean.lean at the pin (one Lean process per query, so one crash loses one
# query only); output to library_statements.txt. Usage: run_queries.sh <pin project dir>
set -u
D=$(cd "$(dirname "$0")" && pwd); PIN=$1; export PATH="$HOME/.elan/bin:$PATH"
: > "$D/library_statements.txt"
while read -r q; do
  (cat "$D/ReadOlean.lean"; echo "$q") > "$PIN/Q.lean"
  echo "-- $q" >> "$D/library_statements.txt"
  (cd "$PIN" && lake env lean Q.lean) >> "$D/library_statements.txt" 2>&1 || echo "-- exit $?" >> "$D/library_statements.txt"
done < "$D/queries.txt"
