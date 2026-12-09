Working on: records and CI reads (O-variance, O-threshold, O-vlasov replays).

# Run 2026-12-09T2228Z

Role: started at 22:28Z as 48.4 auditor under run 2026-12-09T1828Z's locks. That run released both locks at 22:51Z (7eae436f); this run took `LOCK` and `EXTERNAL_LOCK` at 23:00Z (26e40296) and is the target-O holder from then on.

**THE RESULT:** part 3 (the gates on AI science the program did not make). First measurement of how often a target-O DONE is wrong when someone who did not write it attacks it, and the defects that attack found in our own gates, fixed.

**What can a scientist now trust without checking it themselves, that they could not before?** (1) That a replay's "coverage COMPLETE" means every blind reading is proved from the frozen statement in Lean: until this run it meant only that the text `type_of% @X` appeared somewhere in a closure file, including in a bridge-conditional theorem, a refutation, a comment or a docstring. (2) OpenAI's Theorem 1.2 of the sharp-threshold paper (variance ≤ 2^17/(log n)² · total influence for every vertex-invariant Boolean function), which no challenge states and no verdict mentioned, is now read blind by three readers and closed for each from OpenAI's library theorem (replay O-variance pending). (3) O160 (Boltzmann nonuniqueness) is DONE at statement level.

**Weakest unchecked step:** lines replayed before this run still carry the old text-level "coverage COMPLETE"; the statement-level count applies to each line only when it is next replayed. In DONE rows the hand-written verdicts qualify the conditional readings (checked by text analysis, not by the Lean check).

## Environment
- Repo reachable; `add_repo` not exposed; clone present but on a stale shallow local `main` (renamed and replaced by origin/main; no local-only commits). `start_run.sh`: Lean 4.35.0 and this repository's Mathlib cache. OpenAI's release at the pin 3344da5 as a blob-filtered clone (`/home/claude/oai-math`, challenges, scope documents and the needed manuscripts' tex). CI used: external.yml 48426691051 (O-threshold, O-vlasov), 48428788197 (O-variance). 2 cores, 7 GB.

## 1. Sampled hostile re-audit of DONE verdicts (`BRIEF.md`, `sample.txt`, `audit/`)
Six DONE families drawn by seed (O98, O142, O114, O108, O136, O85), one fresh Opus auditor each with the full manuscripts. Result (`audit/SUMMARY.md`): **confirmed false DONE 0/6; unrecorded headline claims 1/6 (O85 Theorem 1.2); one defect of our own coverage gate (O142's auditor).** The excerpt sweep (`scripts/external/excerpt_gap.py`, `excerpt_gap/gaps.txt`) then checked all 45 DONE families with sources: 79 introduction theorems/corollaries, 5 outside the readers' excerpts, 4 of them disclosed by OpenAI's scope documents, 1 undisclosed (O85).

## 2. The coverage gate was text, now Lean (`coverage/`, `scripts/external/coverage_check.lean`)
- `coverage.py` counted a reading theorem X closed when the text `type_of% @X` appeared anywhere in a closure file. Negative control `coverage/Holes.lean` (a bridge-conditional theorem, a sorry'd refutation, a sorry'd "closure", a docstring): coverage.py 4/5 "closed", none closed, and `replay.sh` would print COMPLETE.
- Text analysis of the whole manifest (`coverage_strict.py`, `coverage_manifest.tsv`, `done_coverage.py`, `done_coverage.txt`): 367 reading theorems "closed" only that way. In the DONE families the rows themselves qualify them (O142 "reader C's local uniqueness has no frozen statement", O152 "every reading with a frozen counterpart", refuted readings recorded as reader defects); no row was found claiming such a reading closed outright.
- Fix: `#closure_coverage` (Lean): a claim (sorry'd theorem of a `Readings*` module) is closed only by a `Closure*` theorem whose type, after hypotheses that are frozen statements (the challenge module and the line's verified targets; program aliases unfolded), is the claim's type or a conjunct of it, and which reaches no `sorryAx` through program modules. `replay.sh` decides COMPLETE by it; coverage.py stays as a cross-check. Tests: control 0/5 with reasons (CONDITIONAL on `Holes.Br`, SORRY); O-threshold 3/5 locally and **on CI (48426691051, replay PASSED, same count as the text check)**.

## 3. O85 Theorem 1.2 (`O/variance/`)
Brief and excerpt (introduction lines 1-11, 63-80) committed first (e4987f95); readings A (Opus), B (Sonnet), C (Haiku) committed alone (6b703acd); `lint_binders.py` clean. Closure (one Opus worker, 2 minutes): `ClosureVariance.closure_A/B/C : FrozenVariance → reading` (FrozenVariance = OpenAI's `variance_influence_bound` statement verbatim), standard axioms, compiled here; `ClosureVarianceFinal.closure_X_final : type_of% @ReaderVX.reading_variance` outright from the library theorem (checked against a mock of `Main` locally). Statement-level coverage 3/3 locally. Line O-variance (targets `sharp_threshold_width` and `variance_influence_bound`): the first dispatch (48428788197) failed at compare with `TARGET not in challenge`: `compare_decls` requires every target to be declared in the challenge module, and no challenge states Theorem 1.2. The line's challenge is now the library module that states it (`OAI.Combinatorics.SharpThreshold.Main`, compared with itself, so the check is: the library's own statement, proved with standard axioms, and the closures prove each reading from it); re-dispatched 48430133495. The row says the statement is OpenAI's library statement, not a comparator challenge.

## 4. O160
Run 1828Z's two lost leanchecker shards passed on re-run (48406465904 shard 4, 48404705939 shard 2); with O-boltzmann-c, -a, -a2 all green, O160 is DONE (statement level), row updated.

## Next
- Read external.yml 48430133495 (O-variance: replay, statement-level coverage 3/3 expected, leanchecker 4/4); if it passes, O85's Theorem 1.2 is DONE (statement level) and the row's "DONE when that line passes" becomes DONE.
- Read 48426691051's O-vlasov: the statement-level check should print reader C's `reading_thm_global` NOT CLOSED (CONDITIONAL on `LocalUniquenessC`), coverage INCOMPLETE, matching the row; if it prints anything else, the check is wrong.
- Re-replay, a few at a time (dispatch with `only`), the DONE lines whose text analysis flagged conditional or alias-shaped closures (`done_coverage.txt`: O152, O144, O157, O159, O123, O124, O134, O138, O155 lines) so their COMPLETE is statement level; any line that drops to INCOMPLETE where its row says closed is a finding.
- O108 auditor's R1 (coverage.py predicate filter) unverified; low priority now that coverage.py is a cross-check.
- Run 1828Z's remaining Next: the four stuck lines (O-planarpacking, O-mub, O-sunflower, O-erdosap), nanoda bump of the main judge.
