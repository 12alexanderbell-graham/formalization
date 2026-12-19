#!/usr/bin/env bash
# Provenance gate for an outside Lean project's toolchain and Mathlib pin (run 2026-12-16T0228Z, auditor; wired into
# replay.sh before step 0 by run 2026-12-16T0627Z, annex LIV).
#
# Why: replay.sh builds the outside closure against `leanprover-community/mathlib4` at the rev named in the project's
# lake-manifest.json, and the compare step, the readers' closures and both kernels all run INSIDE that Mathlib. If the
# rev is not upstream Mathlib, every judge can pass on modified definitions (`FermatLastTheorem`, `Nat.Prime`,
# `riemannZeta`): compare sees the same modified name on both sides, the closures compile against it, the kernels check
# consistency, not meaning. Lake checks out ANY commit reachable from the upstream URL, including other branches and
# the heads of pull requests from forks (`refs/pull/N/head`): shown in this run with batteries (README, "Lake test").
# Anyone on GitHub can open a PR, so "the URL is leanprover-community" is no guarantee.
#
# Rule: PASS iff
#   (1) lean-toolchain is an official release `leanprover/lean4:vX.Y.Z` or `-rcN` (elan also accepts any
#       `owner/repo:tag`, i.e. a toolchain built by anyone), and
#   (2) the Mathlib rev is an ancestor of upstream master, or every file it changes relative to its merge-base with
#       master is `lean-toolchain` (Mathlib's point releases v4.33.1, v4.34.1 are exactly that: one commit).
# Mathlib's own dependencies (batteries, aesop, ...) are then fixed by Mathlib's manifest at that rev: replay.sh
# requires only mathlib, so `lake update` takes them from there.
#
# Usage: mathlib_pin_check.sh <outside project lean root>    (exit 0 PASS, 1 FAIL, 2 could not check)
# Env: MATHLIB_GIT (a scratch clone to reuse; default $TMPDIR/mathlib_pin_git).
set -uo pipefail
ROOT=$1
UP=https://github.com/leanprover-community/mathlib4.git
G=${MATHLIB_GIT:-${TMPDIR:-/tmp}/mathlib_pin_git}
TC=$(tr -d '[:space:]' < "$ROOT/lean-toolchain" 2>/dev/null) || { echo "PIN CHECK: no lean-toolchain in $ROOT"; exit 2; }
read -r URL REV < <(python3 - "$ROOT/lake-manifest.json" <<'PY'
import json, sys
try:
    m = json.load(open(sys.argv[1]))
except Exception as e:
    print("- -"); sys.exit()
p = [p for p in m.get('packages', []) if p.get('name') == 'mathlib']
print((p[0].get('url') or '-') + ' ' + (p[0].get('rev') or '-') if p else '- -')
PY
)
bad=0
verdict() { if [ "$1" = 0 ]; then echo "PIN CHECK PASSED: $ROOT"; exit 0; else echo "PIN CHECK FAILED: $ROOT"; exit 1; fi; }
if [[ "$TC" =~ ^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]]; then
  echo "toolchain: $TC (official release)"
else
  echo "FAIL toolchain: '$TC' is not an official leanprover/lean4 release"; bad=1
fi
if [ "$REV" = - ]; then
  echo "mathlib: not in the manifest (nothing to check; replay.sh would stop at step 0 if the closure imports Mathlib)"
  verdict $bad
fi
echo "mathlib: $REV (manifest url $URL; replay.sh fetches it from $UP)"
if [ ! -d "$G/.git" ]; then git init -q "$G" && git -C "$G" remote add origin "$UP"; fi
# Commit graph of master only (no trees, no blobs): small, and enough for ancestry.
timeout 600 git -C "$G" fetch -q --filter=tree:0 origin +refs/heads/master:refs/remotes/origin/master \
  || { echo "PIN CHECK: could not fetch upstream master"; exit 2; }
if git -C "$G" merge-base --is-ancestor "$REV" origin/master 2>/dev/null; then
  echo "mathlib ok: $REV is on upstream master"; verdict $bad
fi
# Run 2026-12-19T0027Z (annex LIV): one failed fetch of the rev was reported as a provenance FAIL (replay
# 50420271169, O-conjpoints: the same rev had been fetched and checked 30 minutes earlier in 50413963103, and again
# later). A network failure is not evidence about the rev: retry three times, and if every fetch fails say so with
# exit 2 (replay.sh then prints "could not be checked (network?)"), never the provenance verdict.
fetched=0
for attempt in 1 2 3; do
  if timeout 600 git -C "$G" fetch -q --filter=blob:none origin "$REV" 2>/dev/null; then fetched=1; break; fi
  echo "PIN CHECK: fetch of $REV failed (attempt $attempt of 3)"; sleep $((attempt * 20))
done
if [ "$fetched" = 0 ]; then
  # A rev the server does not have is refused at once; a timeout is the network. Tell them apart by asking the
  # server whether any ref names the rev, and keep the FAIL for the case where the server answered and has no
  # such commit reachable (ls-remote succeeded).
  if git -C "$G" ls-remote origin >/dev/null 2>&1; then
    echo "FAIL mathlib: $REV cannot be fetched from $UP (the server answered; three fetches failed)"; verdict 1
  fi
  echo "PIN CHECK: could not reach $UP to fetch $REV"; exit 2
fi
MB=$(git -C "$G" merge-base "$REV" origin/master) || { echo "FAIL mathlib: $REV shares no history with master"; verdict 1; }
N=$(git -C "$G" rev-list --count "$MB..$REV")
FILES=$(git -C "$G" diff --name-only "$MB" "$REV")
TAGS=$(git -C "$G" ls-remote --tags origin 2>/dev/null | awk -v r="$REV" '$1==r{sub("refs/tags/","",$2); printf "%s ", $2}')
echo "mathlib $REV is off master: $N commit(s) beyond merge-base $MB; tags at it: ${TAGS:-none}"
if [ "$FILES" = lean-toolchain ]; then
  echo "mathlib ok: off-master commits change only lean-toolchain (a toolchain point release of master $MB)"; verdict $bad
fi
echo "FAIL mathlib: off-master commits change $(echo "$FILES" | wc -l) file(s), e.g.:"; echo "$FILES" | head -10 | sed 's/^/  /'
verdict 1
