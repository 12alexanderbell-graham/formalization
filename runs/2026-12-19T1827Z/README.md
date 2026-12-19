# Run 2026-12-19T1827Z

Scheduled; LOCK from 18:35Z (heartbeat by `scripts/external/heartbeat.sh`).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: part 3 (what the gates check) on the external test, target O: a coverage check that the coverage policy makes a condition of DONE had run for only 34 of 100 DONE rows; it is now printed every run and the verdict table says what those DONE rows do and do not cover.

**What a scientist can now trust without checking, that they could not before:** the target-O table now says, mechanically, which DONE verdicts were compared with the manuscript's whole introduction (34) and which were not (66: DONE for the claims the blind readers' excerpt contains, not yet for every numbered statement of the introduction). Before this run the table called all 100 DONE while holding one row (O69) back for exactly this missing check. And OpenAI's Kadison-similarity family (O62) has no open reading claim left: reader C's Corollary 1.3 was a Lean universe slip (a referee confirmed it), and the corrected reading is closed on two kernels.

**Weakest unchecked step:** the 66 rows' excerpt check itself, which needs the manuscripts (STATE open question 1). Overall: unchanged, the 252 declarations of the five kernel-heavy OpenAI lines that only nanoda has checked.

Environment: repository reachable; no `add_repo` tool in this session, so the existing clone was used (local `main` stale and divergent; kept as local branch `backup/local-main-stale`, `git checkout -B main origin/main`, then `start_run.sh` with `nohup`). Lean 4.35.0 (elan, local). Pin environment (Lean 4.34.1, Mathlib d13f23b) built at `/home/claude/ext/pin` from the two-file stub. CI working. openai/math read only through our CI build artifacts (O-mub build).

## Bottleneck

STATE next step 5 listed 14 NOTDONE-BUT-CI rows to hand-check. Reading them showed the question behind them: O69 was held NOT DONE (run 2026-12-18T0427Z) solely because `excerpt_gap.py` had never compared its readers' excerpt with the whole introduction, and the coverage policy (EXTERNAL_CONCLUSIONS, 2026-12-16) makes that a DONE condition. Was it run for the DONE rows? A yes means the table is consistent; a no means a share of the DONE verdicts claims coverage nobody checked.

## What we did

1. **Excerpt audit (annex LIV).** The one excerpt sweep (`runs/2026-12-09T2228Z/excerpt_gap/`) covered the 45 families DONE that day; nothing listed rows promoted later. New `scripts/external/excerpt_audit.py` (rows matched to lines as `done_audit.py` does; a row counts as checked only if a `families.tsv` with its `gaps.txt` names it): **100 DONE rows, 34 checked, 66 never checked** (O1 O2 O4 … O175; their sources folders exist, so the check can run as soon as the manuscripts can be read). Printed by `start_run.sh`; `done_audit.py` gains the flag DONE-NOEXCERPT; planted control `scripts/external/excerpt_audit_test.sh` PASS (a planted sweep record takes O1 off the list; a `families.tsv` without its `gaps.txt` does not). `validation/EXTERNAL_O.md` header: a DONE row listed there is DONE for its readers' excerpt only and counts as NOT DONE in any total until the check runs. The check needs openai/math's TeX, which this session does not read pending Alexander's answer (no route around it was tried).
2. **NOTDONE-BUT-CI hand-check** (STATE step 5): 10 of the 14 rows already recorded their remaining reason (index items, disclosed gaps, unreadable manuscript text). O60, O61, O63, O66 recorded none: dated note in each (family gate 9/9, 8/8, 3/3, 16/16, all lines PASSED; remaining: the excerpt check; O63 also: the second paper's `AlgorithmicThinTrees` headline has no blind reading).
3. **O62 reader C's Corollary 1.3 adjudicated** (STATE step 6). Reader C's `UniformCommutatorConst` hypothesis was elaborated in its own universe (C's comment 3 says one universe), so the reading transfers the commutator estimate across universes, which the paper never asserts. Fresh Sonnet referee, shown only the source and C's text (`O/kadison/referee/REFEREE_IN.md`): "C: defect; C': faithful" (`REFEREE.md`, verbatim). C' = `reading_cor_1_3.{u, u}` is closed by `closure_C_cor_1_3` (`Closure.KadisonBCCor`, replay 49978223473 PASSED, leanchecker 4/4, created after the module). `validation/ADJUDICATED.txt` line. O62: every reading claim settled (10/10); NOT DONE only for the excerpt check (the O69 state).
4. **O107 library search** (STATE step 4): the O-mub build finished this time (COVERAGE_ONLY 50512207359; its job "failed" only on the expected 11/22 coverage). `lib_names.sh` timed out at 900 s on its 3,385 modules; search by module path and the results module instead: `OAI.Analysis.MutuallyUnbiased.Results.Bounds` declares only `no_seven_mutually_unbiased_bases`, `N6_le_five`, `family_size_le_five`, `six_extend_to_seven` (`audit/O107_Results_Bounds.txt`). No "no four MUBs" statement; row unchanged in substance, search recorded.
5. **O155** (STATE step 2): O-vc-harda re-replay 50516503536 PASSED (match, axioms, nanoda, leanchecker 4/4): DONE-NOTPASSED cleared. `validation/EXTERNAL_REPLAY_STATUS.md` regenerated (PASSED 332, PARTIAL 2, FAILED 8).

## Lead (not a finding)

O58 reader C defines projective dimension by FREE resolutions with free modules of any rank (`freeResLength`, `pdFree`). Then a projective non-free module has `pdFree = 1` (Eilenberg swindle), not 0, so C's Corollary "findim Λ^op = 0" asks every finitely generated module of finite dimension to be free, a different statement from the paper's whenever Λ^op has a non-free projective. Candidate for the referee/adjudication route; not checked in Lean.

## Annex LIV (experiments for a later run to evaluate)

- `excerpt_audit.py` in `start_run.sh` + DONE-NOEXCERPT. Check: the list only shrinks through a sweep record (families.tsv + gaps.txt); no new DONE row joins it.
- `validation/TOOLS.md`: `tool_index.py` drops the hand-added ModelBridgeCT2 line each run (its docstring lacks "general tool"); this run restored the committed file. Fix by the docstring only when that module is next edited (an edit changes its blob and its drift report).

## CI read at the end

- external.yml 50516503536 (O-vc-harda): PASSED, leanchecker 4/4.
- external.yml 50512207359: coverage (O-mub) finished (11/22 as expected, build uploaded); coverage (O-sunflower) still running at the end of the run.
