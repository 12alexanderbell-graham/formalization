#!/usr/bin/env bash
# Test of replay.sh's lc_light_first (run 2026-12-17T1827Z): the one-at-a-time leanchecker retry checks the smallest
# .olean first. Control: the input order (the old behaviour) must differ from the expected order, so the test bites.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
sed -n '/^lc_light_first() {/,/^}/p' "$root/scripts/external/replay.sh" > "$t/f.sh"
grep -q 'lc_light_first' "$t/f.sh" || { echo "FAIL: lc_light_first not found in replay.sh"; exit 1; }
# shellcheck disable=SC1091
source "$t/f.sh"
mkdir -p "$t/p/.lake/build/lib/lean/OAI/Deep"
head -c 300000 /dev/zero > "$t/p/.lake/build/lib/lean/OAI/Deep/Big.olean"
head -c 2000 /dev/zero > "$t/p/.lake/build/lib/lean/OAI/Deep/Mid.olean"
head -c 10 /dev/zero > "$t/p/.lake/build/lib/lean/OAI/Small.olean"
input="OAI.Deep.Big OAI.Deep.Mid OAI.Small OAI.Missing OAI.Deep.Mid"
got=$(cd "$t/p" && lc_light_first $input | tr '\n' ' ')
want="OAI.Missing OAI.Small OAI.Deep.Mid OAI.Deep.Big "
[ "$got" = "$want" ] && echo "PASS: order: $got" || { echo "FAIL: order: got '$got', want '$want'"; exit 1; }
[ "$input " != "$want" ] && echo "PASS: control: the input order differs from the expected order" || { echo "FAIL: control"; exit 1; }
n=$(cd "$t/p" && lc_light_first | wc -l)
[ "$n" = 0 ] && echo "PASS: empty input gives no module" || { echo "FAIL: empty input gave $n lines"; exit 1; }
