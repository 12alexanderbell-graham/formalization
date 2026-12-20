#!/usr/bin/env bash
# Print declarations of ONE module of an outside build without importing its closure (run 2026-12-20T1227Z, annex LIV).
#   PIN=<pin_env.sh project> ART=<fetch_build.sh dir> scripts/external/read_olean.sh <Module> '<Name or Prefix.*> ...'
#   PIN=... ART=... scripts/external/read_olean.sh <Module> --names        (every declaration name of the module)
#   PIN=... ART=... scripts/external/read_olean.sh <Module> --kinds        (kinds from <Module>.olean.private)
# Types print in about 30 s (Mathlib's import time). Kinds read from the public .olean say `axiom` for every theorem of
# a `module` file (statements only): use --kinds, which reads the .olean.private after the public one (reading a
# .olean.private alone crashed Lean, exit 139). See scripts/external/read_olean.lean, ilean_refs.py.
set -uo pipefail
: "${PIN:?set PIN}"; : "${ART:?set ART}"
MOD=$1; shift
F="$ART/lib/lean/$(echo "$MOD" | tr . /).olean"
[ -f "$F" ] || { echo "no $F"; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
Q="$PIN/_read_olean_$$.lean"
cp "$(dirname "$0")/read_olean.lean" "$Q"
case "${1:-}" in
  --names) echo "#olean_names \"$F\"" >> "$Q" ;;
  --kinds) echo "#olean_kinds \"$F.private\"" >> "$Q" ;;
  *) printf '#olean_types "%s"' "$F" >> "$Q"; for n in $1; do printf ' "%s"' "$n" >> "$Q"; done; echo >> "$Q" ;;
esac
(cd "$PIN" && lake env lean "$(basename "$Q")"); rc=$?
rm -f "$Q"; exit $rc
