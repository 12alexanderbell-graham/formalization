#!/usr/bin/env bash
# Pin-drift gate (run 2026-12-02T0028Z, annex LIV; validation/EXTERNAL_BLOCKERS.md, O45 reader C).
#
# Usage: scripts/external/pin_drift.sh <outside lean dir> <Readings.mod=path/to/Readings.lean> [<out report>]
#
# Readers write and compile readings against THIS repository's Mathlib; the binding replay elaborates the same
# text at the outside project's pin. This gate lists every definition the readings use (directly: depth 1; and
# transitively) whose fingerprint (scripts/external/drift_fingerprints.lean: type, value of definitions,
# constructor types of structures; proofs not followed) differs between the two Mathlib versions, or which does
# not exist at the pin. Every DIRECT difference must be read before a closure of these readings counts at the
# pin: a definition that is weaker at the pin can make a closure pass for a reading its reader did not mean.
# Control: O45's readings (runs/2026-11-27T1428Z/O/zerodiv/closure/Readings.lean) report `IsMulTorsionFree`
# (unique roots at OpenAI's d13f23b, commuting roots here) among 5 direct differences.
#
# The outside pin's environment (toolchain + Mathlib at the outside lake-manifest's revision, with the Mathlib
# cache) is built once in $PIN_ROOT/<mathlib rev> (default /home/claude/ext/pins) and reused.
set -euo pipefail
root="$(git rev-parse --show-toplevel)"; cd "$root"
export PATH="$HOME/.elan/bin:$PATH"
OUT=$1; MOD=${2%%=*}; FILE=${2#*=}; REPORT=${3:-}
REV=$(python3 -c "import json,sys; m=json.load(open(sys.argv[1])); print([p['rev'] for p in m['packages'] if p['name']=='mathlib'][0])" "$OUT/lake-manifest.json")
TC=$(cat "$OUT/lean-toolchain")
PIN=${PIN_ROOT:-/home/claude/ext/pins}/${REV:0:12}
if [ ! -f "$PIN/.ready" ]; then
  mkdir -p "$PIN"; echo "$TC" > "$PIN/lean-toolchain"
  printf 'name = "pin"\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\nrev = "%s"\n' "$REV" > "$PIN/lakefile.toml"
  (cd "$PIN" && lake update > update.log 2>&1 && lake exe cache get > cache.log 2>&1) || { echo "FAIL: pin environment"; exit 1; }
  touch "$PIN/.ready"
fi
S=$(mktemp -d); trap 'rm -rf "$S"' EXIT
rel=${MOD//.//}.lean; mkdir -p "$S/$(dirname "$rel")"; cp "$FILE" "$S/$rel"
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH="$S:$LP" lean --root="$S" -o "$S/${MOD//.//}.olean" "$S/$rel" > "$S/build.log" 2>&1 || true
grep -q "error" "$S/build.log" && { grep error "$S/build.log" | head; echo "FAIL: readings do not build here"; exit 1; }
LEAN_PATH="$S:$LP" lean --run scripts/external/drift_fingerprints.lean collect "$MOD" > "$S/ours.tsv"
(cd "$PIN" && lake env lean --run "$root/scripts/external/drift_fingerprints.lean" names "$S/ours.tsv" Mathlib) > "$S/pin.tsv"
# Run 2026-12-19T1627Z (annex LIV): the report names what it measured, so drift_audit.py can tell a current report
# from a stale one: the readings file's git blob hash and the outside revision whose manifest gave the pin
# (OUTREV, set by drift.yml; the 2026-12-02/03 sweeps used the first OpenAI line's revision for every line).
BLOB=$(git hash-object "$FILE")
python3 - "$S/ours.tsv" "$S/pin.tsv" "$MOD" "$FILE" "$REV" "$TC" "${REPORT:-/dev/stdout}" "$BLOB" "${OUTREV:-unknown}" <<'PY'
import re, sys
ours, pin, mod, path, rev, tc, rep, blob, outrev = sys.argv[1:]
a = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(ours)}
b = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(pin)}
aux = re.compile(r'_proof_|_private|_hyg|\.match_\d|_@|\._sunfold|\.proof_\d|\._simp_|\.eq_\d')
diff = [(n, a[n][1], int(a[n][3]), b.get(n, ['', 'MISSING'])[1]) for n in a
        if n in b and a[n][2] != b[n][2] and not aux.search(n)]
direct = sorted([d for d in diff if d[2] <= 1])
with open(rep, 'w') as f:
    f.write(f'# Pin drift: {mod} ({path})\n\nReaders\' Mathlib: this repository. Outside pin: {tc}, Mathlib {rev}.\n')
    f.write(f'Readings blob: {blob}. Outside revision: {outrev}.\n')
    f.write(f'Constants used (transitively): {len(a)}; fingerprint differs or missing at the pin: {len(diff)} '
            f'(compiler auxiliaries excluded); used DIRECTLY by the readings: {len(direct)}.\n\n')
    f.write('Direct differences (read each before a closure of these readings counts at the pin):\n\n')
    for n, k, d, kp in direct:
        f.write(f'- `{n}` ({k} here, {kp} at the pin)\n')
    if not direct:
        f.write('- none\n')
    f.write('\nDepth 2 differences: ' + (', '.join(f'`{n}`' for n, k, d, kp in sorted(diff) if d == 2) or 'none') + '\n')
print(f'DRIFT {mod}: {len(direct)} direct, {len(diff)} total of {len(a)}')
PY
