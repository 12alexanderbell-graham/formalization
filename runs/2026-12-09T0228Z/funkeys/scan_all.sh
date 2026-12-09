#!/usr/bin/env bash
# Run the #fun_keys gate over every committed target-O Readings concatenation (run 2026-12-09T0228Z, auditor).
# Usage: scan_all.sh <scratch dir> <list of Readings.lean files>   (each compiled with this repository's Mathlib)
set -uo pipefail
root="$(git rev-parse --show-toplevel)"; cd "$root"
S=$1; LIST=$2
source "$HOME/.elan/env"
LP=$(lake env printenv LEAN_PATH)
mkdir -p "$S/lp/FK"
LEAN_PATH="$LP:$S/lp" lean -o "$S/lp/FunKeys.olean" runs/2026-12-09T0228Z/funkeys/FunKeys.lean || exit 1
i=0
scan_one() {
  local f=$1 i=$2
  local mod="FK.R$i"
  local out="$S/fk_$i.log"
  echo "FILE $f" > "$out"
  if ! LEAN_PATH="$LP:$S/lp" timeout 900 lean -o "$S/lp/FK/R$i.olean" "$f" > "$S/fk_${i}_compile.log" 2>&1; then
    echo "COMPILE-FAILED (this Mathlib; try at the pin)" >> "$out"; grep -m3 'error' "$S/fk_${i}_compile.log" >> "$out"; return
  fi
  local ns; ns=$(grep -oE '^namespace [A-Za-z0-9_.]+' "$f" | awk '{print $2}' | sort -u | tr '\n' ' ')
  printf 'import %s\nimport FunKeys\n#fun_keys %s\n' "$mod" "$ns" > "$S/fk_$i.lean"
  LEAN_PATH="$LP:$S/lp" timeout 600 lean "$S/fk_$i.lean" >> "$out" 2>&1
}
while read -r f; do
  i=$((i+1)); scan_one "$f" "$i" &
  while [ "$(jobs -rp | wc -l)" -ge 2 ]; do sleep 2; done
done < "$LIST"
wait
cat "$S"/fk_[0-9]*.log | grep -v '^$' > "$S/fk_all.txt"
grep -c FUNKEY "$S/fk_all.txt"
