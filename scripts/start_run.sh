#!/usr/bin/env bash
# Start-of-run setup for a scheduled run (run 2026-11-21T0028Z, annex LIV; see LEDGER).
#
# Why: eleven runs in a row (2026-11-20T0028Z ... 2026-11-21T0028Z) found the session's clone on a stale
# divergent `main` (tip fa47717, whose commits are on origin/wip/leanchecker-shards), reset it by hand with
# slightly different commands, and then installed elan and the Mathlib cache step by step. This script does
# the mechanical part the same way every time and prints what is left (the judge's build needs a short-lived
# artifact URL that only the GitHub MCP tools can produce).
#
# Usage:  scripts/start_run.sh            (from anywhere inside the clone)
# Safe:   it never pushes and never discards commits that exist only locally: if local main has commits
#         that no remote branch contains, it stops and lists them.
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cd "$root"

echo "== git"
git fetch --quiet origin
if [ -f .git/shallow ]; then git fetch --quiet --unshallow origin || true; fi
cur="$(git rev-parse --abbrev-ref HEAD)"
if [ "$cur" != "main" ]; then git checkout --quiet main 2>/dev/null || git checkout --quiet -B main origin/main; fi
only_local="$(git rev-list main --not --remotes=origin | head -5)"
if [ -n "$only_local" ]; then
  echo "STOP: local main has commits on no origin branch (not reset):"
  git log --oneline main --not --remotes=origin | head -10
  exit 3
fi
if [ "$(git rev-parse main)" != "$(git rev-parse origin/main)" ]; then
  echo "local main $(git rev-parse --short main) -> origin/main $(git rev-parse --short origin/main) (every local commit is on an origin branch)"
  git checkout --quiet -B main origin/main
fi
# Run 2026-12-26T1027Z (annex LIV): bash reads a script while it runs, so when the checkout above replaces this file
# (a stale local main holds an older start_run.sh), the rest of the run reads the NEW file at the OLD byte offset:
# run 1027Z's start (stale main 6e4ba175 of 2026-12-24) skipped the "== Memory" section added on 2026-12-26, so the
# session had no swap although the script on main adds it. Re-run the current file once after any checkout.
if [ -z "${START_RUN_REEXEC:-}" ]; then export START_RUN_REEXEC=1; exec bash "$root/scripts/start_run.sh" "$@"; fi
git log --oneline -1 | cut -c1-120

# Run 2026-12-18T1227Z (annex LIV): STATE.md's "## Exact next step" section held a 2026-12-09 step for nine days while
# every run wrote its real next step into the "Last updated" paragraph, so a run reading the section was pointed at
# work long done. The section is now rewritten every run; print it here, and say when it names an older run than the
# "Last updated" line does.
echo "== STATE.md: exact next step"
sed -n '/^## Exact next step/,/^## /p' STATE.md | sed '1d;/^## /d' | cut -c1-400 | head -20
lu="$(grep -m1 -o '^Last updated: [0-9-]*, run 20[0-9-]*T[0-9]*Z' STATE.md | grep -o '20[0-9-]*T[0-9]*Z' || true)"
ns="$(sed -n '/^## Exact next step/,/^## /p' STATE.md | grep -m1 -io 'run 20[0-9-]*T[0-9]*Z' | grep -o '20[0-9-]*T[0-9]*Z' || true)"
if [ -n "$lu" ] && [ "$ns" != "$lu" ]; then echo "WARNING: the exact-next-step section names run ${ns:-none}, the last update is run $lu: the section may be stale"; fi
# Run 2026-12-24T1227Z (annex LIV): run 1027Z's step planned closing a reading claim (FunctionFieldBSD reader B's leading
# term) that run 0827Z's referee had judged FALSE AS STATED; the verdict sat in a REFEREE.md nobody reopened. Print the
# non-FAITHFUL referee verdicts of every family the next step names (`O/<family>/`), before any closure is planned.
echo "== referee verdicts other than FAITHFUL, for the families the next step names (never plan a closure of these claims)"
fams="$(sed -n '/^## Exact next step/,/^## /p' STATE.md | grep -o 'O/[a-z0-9]*/' | sed 's|O/||; s|/||' | sort -u | tr '\n' ' ' || true)"
[ -n "$fams" ] && python3 scripts/external/referee_verdicts.py $fams || echo "(no O/<family>/ path in the next step)"

echo "== LOCK (48.4)"
if [ -f LOCK ]; then cat LOCK; else echo "no LOCK"; fi
# Run 2026-11-25T0028Z (annex LIV): run 2026-11-21T1828Z died holding the LOCK with a compiled-looking witness
# generator and its output in its runs folder and no README; for four days nothing pointed at it. When the LOCK's
# run has no run README, list what it left so the next run can recover it instead of redoing it.
if [ -f LOCK ]; then
  lrun="$(grep -o 'Run 20[0-9-]*T[0-9]*Z' LOCK | head -1 | cut -d' ' -f2)"
  if [ -n "$lrun" ] && [ ! -f "runs/$lrun/README.md" ]; then
    echo "== LOCK holder $lrun has no run README: what it left (recover before redoing)"
    if [ -d "runs/$lrun" ]; then find "runs/$lrun" -type f | sort | head -40; fi
    git log --format='%h %s' --grep="Run $lrun" origin/main | cut -c1-160 | head -20
  fi
fi

# Run 2026-12-09T0028Z (annex LIV): run 2026-12-05T0228Z wrote its README and records at 04:23Z, kept working, closed
# eight more readings and committed them (04:35Z-05:10Z), then its session ended holding both locks; its README said
# "lock released" and EXTERNAL_O.md never mentioned the later closures. For every dead lock holder WITH a README, list
# its commits after the last commit that touched that README (heartbeats excluded): those results are unrecorded.
for lf in LOCK EXTERNAL_LOCK; do
  [ -f "$lf" ] || continue
  lrun="$(grep -o 'Run 20[0-9-]*T[0-9]*Z' "$lf" | head -1 | cut -d' ' -f2)"
  [ -n "$lrun" ] && [ -f "runs/$lrun/README.md" ] || continue
  last="$(git log -1 --format=%H -- "runs/$lrun/README.md")"
  late="$(git log --format='%h %s' "$last"..origin/main --grep="Run $lrun" | { grep -v heartbeat || true; } | cut -c1-160)"
  [ -n "$late" ] && { echo "== $lf holder $lrun committed after its README (unrecorded results: add them to the records)"; echo "$late"; }
done

# Run 2026-12-03T1028Z (annex LIV): auditor runs (48.4) may not edit the manifest, so they propose replacement lines in
# runs/<run>/MANIFEST_LINES.txt; nothing pointed the next lock holder at them (runs 0828Z, 1028Z). List unapplied ones.
echo "== auditor manifest lines (apply when holding EXTERNAL_LOCK, then check_manifest.py and dispatch external.yml)"
python3 scripts/external/pending_manifest.py . || true
# Run 2026-12-04T0228Z (annex LIV): auditors' other proposed record updates (EXTERNAL_O rows, blocker lines, PROMPT notes).
python3 scripts/external/pending_records.py . || true
# Run 2026-12-04T2228Z (annex LIV): hand-written target-O verdict rows still waiting on replays that have finished
# (12 rows on 2026-12-04, e.g. O2 "leanchecker pending" with O-catalan PASSED since 2026-11-27). Compared against the
# generated status page; regenerate it first (replay_status.py) when it is older than the newest replay run.
echo "== target-O verdict rows behind the CI record (lock holder: re-read, then update EXTERNAL_O.md)"
python3 scripts/external/stale_verdicts.py || true
# Run 2026-12-17T0227Z (annex LIV): "Mathlib lacks X" was treated as terminal; three such links (O123, O52, O127)
# closed in under an hour each once examined. List them as a queue (count only; the script prints the clauses).
# Run 2026-12-20T1227Z (annex LIV): the library search itself was the bottleneck (importing a 14,695-module closure
# did not load in 30 minutes); read the solution module's .ilean references and print single modules instead.
echo "== rows resting on \"Mathlib lacks X\" (re-examine: outside library search + length estimate)"
echo "   library search without importing the closure: python3 scripts/external/ilean_refs.py <art> <solution module> [--grep W]; PIN=... ART=... scripts/external/read_olean.sh <Module> '<Name>' (30 s)"
# Run 2026-12-20T1427Z (annex LIV): run 1227Z filed E(Q)_tors finiteness as absent from Mathlib after a SHAPE search
# (IsOfFinAddOrder next to Affine.Point); Mathlib states it as finite_torsion (AddCommGroup.torsion) under
# NumberTheory/Height. Before writing "Mathlib lacks X", and before proving a named bridge, search the concept.
echo "   Mathlib at the pin, by concept (all words, 2 s): python3 scripts/external/mathlib_concept.py <word> [<word> ...]  (e.g. torsion WeierstrassCurve)"
# Run 2026-12-20T1627Z (annex LIV): open items sized "several runs"/"large" before their pieces were listed (four
# such estimates in two days were each finished in under 75 minutes).
echo "== open items sized as long work (list the pieces with mathlib_concept.py before deferring; scripts/size_claims.py)"
python3 scripts/size_claims.py 2>&1 | head -12
python3 scripts/external/lacks_queue.py | tail -1 || true
# Run 2026-12-18T0027Z (annex LIV): O27 reader B's reading was filed twice as "not a consequence of the frozen statement"
# with OpenAI's witness kept fixed; changing the witness (its closure) closed it. Queue such clauses (count only).
echo "== rows resting on \"does not follow from the frozen statement\" (re-try: transform the witness, or refute in Lean)"
python3 scripts/external/underived_queue.py | tail -1 || true
# Run 2026-12-18T0427Z (annex LIV): O83 and O157 had claims filed as "no frozen counterpart, not closable" that OpenAI's
# library proves; adjudications had searched the challenge only. List such rows with the builds available to search now.
echo "== rows resting on a claim with no frozen counterpart (search the release's library first: fetch_build.sh + lib_probe.sh)"
python3 scripts/external/lib_search_queue.py | grep -v "library search RECORDED;" || true
# Run 2026-12-18T1827Z (annex LIV): O150's five reader-C bridges were called "provable" in their docstrings on 2026-12-03/04
# and stayed open two weeks; proved in about 70 minutes once taken. List named bridge Props no file under runs/ proves.
echo "== named bridge Props called provable or open and proved nowhere (prove them, then close without them)"
python3 scripts/external/provable_queue.py | tail -6 || true
# Run 2026-12-17T2027Z (annex LIV): O51's blocker was fixed generally on 2026-12-04 and its row sat NOT DONE for 13 days.
echo "== NOT DONE rows whose blocker line says FIXED (re-try queue)"
python3 scripts/external/fixed_blockers.py | tail -8 || true
# Run 2026-12-19T1627Z (annex LIV): the pin-drift gate (pin_drift.sh, drift.yml) was dispatched by hand and lapsed after
# 2026-12-03, so readings added later (64 of 207 files) had never been measured at the pin, DONE rows included.
echo "== pin drift: readings not measured at their line's pin, or with unclassified direct names (a row is not DONE while listed)"
python3 scripts/external/drift_audit.py | cut -c1-400 | head -40 || true
# Run 2026-12-19T1827Z (annex LIV): the excerpt check (excerpt_gap.py, part of the coverage policy) ran once, on the 45
# families DONE on 2026-12-09; 66 rows promoted later never had it, while O69 was held NOT DONE for lacking it.
echo "== excerpt check: DONE rows never compared with the whole introduction (excerpt_gap.py; needs the manuscripts)"
python3 scripts/external/excerpt_audit.py | cut -c1-600 | head -6 || true
# Run 2026-12-17T2227Z (annex LIV): run 2026-12-17T2227Z rebuilt a finite-alphabet stack machine that run 2026-12-10T2028Z
# had built (`StackMachineG`); 2,400+ Lean files under runs/ had no catalogue. Regenerate it and print the count.
echo "== general Lean tools (validation/TOOLS.md; search before building: tool_index.py <word> ...)"
python3 scripts/external/tool_index.py | tail -1 || true
# Run 2026-12-10T1228Z (annex LIV): OpenAI's release added family 381 (a Lean disproof of the smooth 4-D Poincaré
# conjecture) on 2026-12-04 and Anthropic's formal-math repository five new projects; every run cloned the pinned
# revision and none saw them for six days. MOVED = new commits past every pin; UNTARGETED = Lean projects with no line.
echo "== outside releases past their pins (new targets: brief, readings, manifest line)"
timeout 600 python3 scripts/external/release_watch.py || true
# Run 2026-12-17T2027Z (annex LIV): a run's status stays `queued` while any job waits; run 1827Z read run status and
# missed two finished replays (O140, O83). Print the finished replay/coverage jobs of every unfinished run.
echo "== unfinished external.yml runs: jobs already finished (read these, not the run status)"
timeout 300 scripts/external/live_runs.sh || true
# Run 2026-12-04T1828Z (annex LIV): lost leanchecker shards (no log, step without conclusion) were re-run by hand each
# run, one run at a time; re-run every recent run whose only failures are lost shards (superseded runs skipped).
echo "== lost leanchecker shards (re-run)"
scripts/external/rerun_lost.sh 40 || true

# Run 2026-12-26T0827Z (annex LIV): the session has 8 GB and NO swap, while CI jobs get add_swap.sh. Local compiles
# of the O176 universe modules sit near the limit: run 0427Z compiled Closure.UnivTateBAssembly, run 0827Z had the
# same file killed twice (exit 137, about 4.7 GB RSS sampled before the kill, in its first declaration); with 8 GB
# of swap it ran. A memory kill is a signal runs bisect on (PROMPT notes), so a compile that now pages instead of
# dying must be watched: `free -m` showing swap use past ~2 GB is the old exit 137.
echo "== Memory"
if [ -z "$(swapon --show 2>/dev/null)" ]; then
  # Run 2026-12-26T1227Z (annex LIV): this line was `| head -1`; head closed the pipe after one line, add_swap.sh
  # died of SIGPIPE writing `swapon --show`, and under `set -euo pipefail` the whole script stopped right after
  # "swap file added" (no Lean install, no cache, no hook). `sed -n 1p` reads all of its input, so no SIGPIPE.
  SWAP_GB=8 SWAP_KEEP_FREE_GB=20 bash "$(dirname "$0")/external/add_swap.sh" 2>&1 | sed -n 1p
else
  swapon --show
fi
echo "== Lean"
if ! command -v lake >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/lake" ]; then
  tmp="$(mktemp -d)"
  curl -sSfL --retry 5 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$tmp/elan-init.sh"
  sh "$tmp/elan-init.sh" -y --default-toolchain none >/dev/null
  rm -rf "$tmp"
fi
# shellcheck disable=SC1091
source "$HOME/.elan/env"
lean --version
# Run 2026-11-25T1228Z (annex LIV): the session clone had a partial Mathlib build directory (Log/Base.olean
# missing), so the old existence test skipped the cache and the first compile failed. `cache get` is idempotent
# and takes about half a minute when everything is present: always run it.
lake exe cache get 2>&1 | tail -2
pip install -q --break-system-packages markdown-it-py==4.2.0 cmarkgfm==2024.11.20 mpmath sympy >/dev/null 2>&1 || true

# Run 2026-11-26T2228Z (annex LIV): run 2026-11-26T2028Z's final push failed CI on check_headline_mentions (a run
# README line naming a headline), the same failure as run 2026-11-25T0028Z, although check_commit_msg.py --final
# reruns that check: the check is a manual step and was not run on the last edit. Install it as the clone's
# commit-msg hook so every commit runs it: a message with the skip token is checked as --skip (fast), any other
# as --final (index, headline mentions, CLAIMS freshness). CHECK_COMMIT_MSG_HOOK=0 at commit time bypasses it.
# Run 2026-12-10T0428Z (annex LIV): scripts/external/verify_build.lean (run by CI with `lean --run`) stopped compiling
# when the toolchain moved to Lean 4.35, and the CI step that used it read the failure as "no lean" for a day, so four
# large replays restarted from zero (run README 2026-12-10T0428Z). Elaborate every standalone `lean --run` helper here.
echo "== standalone Lean helper scripts (must elaborate under the current toolchain)"
for f in $(grep -l '^def main' scripts/*.lean scripts/*/*.lean 2>/dev/null); do
  # Run 2026-12-10T2028Z (annex LIV): ShardMain.lean imports lean4export's `Export` and is compiled inside the
  # lean4export checkout by scripts/nanoda_shard.sh, never standalone; checking it alone printed a false FAIL every run.
  if grep -q '^import Export' "$f"; then echo "skip $f (imports lean4export's Export; compiled by scripts/nanoda_shard.sh)"; continue; fi
  if PATH="$HOME/.elan/bin:$PATH" timeout 300 lean "$f" > /tmp/_helper_check.log 2>&1; then echo "ok $f"
  else echo "FAIL $f (fix before relying on it):"; grep -m3 error /tmp/_helper_check.log; fi
done
echo "== commit-msg hook"
cat > .git/hooks/commit-msg <<'HOOK'
#!/usr/bin/env bash
# Installed by scripts/start_run.sh (run 2026-11-26T2228Z, annex LIV).
[ "${CHECK_COMMIT_MSG_HOOK:-1}" = "0" ] && exit 0
root="$(git rev-parse --show-toplevel)"
if grep -qiE '\[\s*(skip ci|ci skip|no ci|skip actions|actions skip)\s*\]' "$1"; then kind=--skip; else kind=--final; fi
# Run 2026-12-24T0027Z (annex LIV): a PROMPT working note inserted above '## Standing instructions' passed this hook
# and failed CI's goal guard after the push (judge 51476394688); the guard takes 0.05 s, so run it on every commit.
python3 "$root/scripts/goal_guard.py" >/dev/null || { python3 "$root/scripts/goal_guard.py"; exit 1; }
exec python3 "$root/scripts/check_commit_msg.py" "$kind" "$1"
HOOK
chmod +x .git/hooks/commit-msg
echo "installed .git/hooks/commit-msg (check_commit_msg.py on every commit)"

echo "== next (by hand)"
if [ -e .lake/build ]; then
  echo ".lake/build exists: lake build Checked (in the background; the tool call limit is two minutes)"
else
  echo "1. GitHub MCP: actions_list list_workflow_runs (branch main) -> newest run whose checked job uploaded 'checked-build';"
  echo "   actions_list list_workflow_run_artifacts <id>; actions_get download_workflow_run_artifact <artifact id>"
  echo "2. nohup scripts/restore_checked_build.sh '<URL>' > <scratchpad>/restore.log 2>&1 &   (about one minute; the URL expires ten minutes after it is made)"
  echo "3. nohup lake build Checked > <scratchpad>/build.log 2>&1 &   (replays the restored build, minutes)"
fi
