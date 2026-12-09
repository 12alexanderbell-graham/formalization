#!/usr/bin/env bash
# Resume scan_all.sh after an interrupted session: input lines "<index> <Readings file>" (run 2026-12-09T0228Z).
set -uo pipefail
root="$(git rev-parse --show-toplevel)"; cd "$root"
S=$1; LIST=$2
source "$HOME/.elan/env"
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH="$LP:$S/lp" lean -o "$S/lp/FunKeys.olean" runs/2026-12-09T0228Z/funkeys/FunKeys.lean || exit 1
scan_one() {
  local i=$1 f=$2 out="$S/fk_$1.log"
  echo "FILE $f" > "$out"
  if ! LEAN_PATH="$LP:$S/lp" timeout 900 lean -o "$S/lp/FK/R$i.olean" "$f" > "$S/fk_${i}_compile.log" 2>&1; then
    echo "COMPILE-FAILED (this Mathlib; try at the pin)" >> "$out"; grep -m3 'error' "$S/fk_${i}_compile.log" >> "$out"; return
  fi
  local ns; ns=$(grep -oE '^namespace [A-Za-z0-9_.]+' "$f" | awk '{print $2}' | sort -u | tr '\n' ' ')
  printf 'import FK.R%s\nimport FunKeys\n#fun_keys %s\n' "$i" "$ns" > "$S/fk_$i.lean"
  LEAN_PATH="$LP:$S/lp" timeout 600 lean "$S/fk_$i.lean" >> "$out" 2>&1
}
while read -r i f; do
  scan_one "$i" "$f" &
  while [ "$(jobs -rp | wc -l)" -ge 2 ]; do sleep 2; done
done < "$LIST"
wait
echo done
