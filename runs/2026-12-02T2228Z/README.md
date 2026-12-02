# Run 2026-12-02T2228Z

**THE RESULT:** part 3 by rotation under `LOCK` (blind readers' specifications checked per statement: reader A's reading of the cosmographic coefficient settled for every headline that writes it), then the external test (target O, families O120–O122 read and closed; four verdicts from finished replays) under `EXTERNAL_LOCK`, taken over because run 2028Z released it with target O open (PROMPT standing instruction 11). The Lean theorems and their statements are in section What we did.

**What can a scientist now trust without checking it themselves, that they could not before?** For 22 more cosmology headlines, that reader A's different sign convention for the cosmographic coefficient (order two read as q, the program's is −q) does not make the statement false: each is a kernel theorem whose statement is computed from the headline (claims page: 55 → 77 readings shown). And where it does matter, the page now says so from a theorem: the pinning theorem of the coefficient, read with reader A's coefficient, is false (proved), the first statement the page marks as changed by a reader's disagreement.

**Weakest unchecked step:** the 100 remaining disagreement pairs where the definition is reached only through another definition of the statement (`readingObligation` refuses them; the delta-expansion of section Next is not built). On the external side: the d-regular tree uniqueness behind 10 of O122's readings and a C¹ path concatenation behind 4 of O121's, both stated as explicit hypotheses in the closures.

## Start
- 22:27Z. Session clone detached at origin/main 0608459; `LOCK` and `EXTERNAL_LOCK` both held by run 2026-12-02T2028Z (heartbeats 22:18Z, 22:22Z): auditor role (48.4) while `scripts/start_run.sh` ran (Lean v4.35.0 by elan, Mathlib cache) and the judge's build of 8bb89ec was restored (artifact 15635648439 of run 46932778610, streamed).
- 22:29Z run 2028Z released both locks (860eefd); 22:33Z this run took both (773f0c6), each with `heartbeat.sh`.
- Env: repo ok (add_repo not exposed; session clone present, push works). Local Lean (elan, 4.35.0). CI: judge 46964275259 (4381b45) and 46985672446 (860eefd) still in progress/pending at 23:50Z, so the newest base green on every job is ab113d8.

## Bottleneck (and what a yes/no changes)
- Part 3, section Next of run 1428Z: 179 reader disagreements whose effect on the headline is "not shown". 79 have the disputed definition written in the statement and need only proofs; 100 need the obligation extended. Yes on reader A's 23 → the largest single block (cosmoCoeff) is settled per headline; no → the page must say the convention changes those statements.
- External: three unread families (139, 353, 236) and replays finished since run 2028Z.

## What we did
1. **Part 3: `Checked/Trust/ReadingA.lean`** (axioms propext, Classical.choice, Quot.sound; compiled, StatementDeps EXIT 0, Claims 317 claims):
   - `Nonempty.SecondReadingSpecA.CoeffSpecA` (`spec_nonempty%`, witness `coeffA`).
   - `eqA`: reader A's coefficient equals `cosmoCoeff` at order n ≥ 3 where a > 0, H > 0 and a is n times differentiable (from `pins_cosmoCoeff_A`); `lcdm_eqs`, `cpl_eqs`, `fr_eqs`, `five_eqs`, `exp_eq` give the side conditions from flat ΛCDM, flat CPL, the F(R) model, explicit hypotheses and de Sitter at time zero.
   - 22 readings proved (`reading% h, cosmoCoeff, CoeffSpecA`): `Aviles.flatLCDM_coeffs`, `AvilesWitness.printedL0_false_at`, `printedM0_false_at`, `CPL.flatCPL_coeffs`, `printedL0_ne`, `CPLExistence.printedL0_false_at`, `FRCosmo.fR_values`, `curv_derivs`, `printedF0Mul_false_at`, `printedF0_false_at`, `FREta.eta_ratios`, and the records F1–F7 (eleven).
   - **Refuted:** `Fidelity.cosmoCoeffCore_pins.cosmoCoeff_A : ¬ reading% …` (the pinning theorem quantifies over every order; at order two, `exp` at time zero, the program's value is 1, reader A's −1).
   - `scripts/trust/Claims.lean`: a theorem whose statement is syntactically `¬` the computed obligation (same theorem and axiom checks) is shown as "read with the reader's specification is FALSE … the disagreement changes what the statement says". `Checked/Trust/Reading.lean` documents it (module doc relocked, LEDGER).
2. **External, verdicts from replays** (`replay_status.py`: PASSED 143 → 147): **O115 DONE**, **O116 DONE** (drift run 46987530831 classified, `drift/CLASSIFICATION.md`); **O114 DONE** after the drift tool fix below (its report first failed on the pin copy's shim; re-run 46997182140 classified).
3. **External, O120–O122** (families 139, 353, 236; brief e42b2a1 alone, readings 9a97169 alone, three Opus closure writers):
   - O120 log-concave query complexity: **16/16 closed**; every reader's algorithm class proved equivalent to the frozen `CanSample`; the frozen `gammaStar = 0` follows from the upper bound alone.
   - O121 affine Bernstein: reader C 2/2 closed (its completeness implies the frozen one); readers A, B 4 readings closed modulo `CurveBridge` (C¹ concatenation of paths, not in Mathlib).
   - O122 free Ising factor of IID: 10/13 closed modulo the tree isomorphism (uniqueness of the d-regular tree, not in Mathlib), every other link proved; the theorem's "every label input" sentence has no frozen statement.
   - Manifest lines O-logconcave, O-affinebernstein, O-freeising dispatched (run 46997178735); drift for them and Readings.ksat (46997182140).

## Measure
- Part 3: readings shown on the claims page 55 → 77; refuted readings shown 0 → 1; disagreement pairs not shown 179 → 156 (direct 79 → 56, indirect 100).
- External: target O DONE 31 → 34; families read 119 → 122; 0 statement mismatches; reading theorems 35, closed 18 outright, 14 modulo two named Mathlib gaps, 3 with no frozen statement.

## Ever-improving (annex LIV)
- Pin drift failed on O114 because `drift.yml` measured the pin copy `Readings_pin.lean`, whose shim re-declares a name this repository's Mathlib has. Root cause: the pin copy is for the replay, the drift report is about the readers' own text. `drift.yml` now measures the sibling without `_pin` (re-dispatched with `only`). Checked in this run: the re-dispatched report arrived (46997182140) and O114 got its verdict.
- One stuck replay job (O-planarpacking, over five hours in run 46937776740) holds every leanchecker shard of that run, so O112 and O113 wait although their replays passed at 18:40Z. Recorded in `EXTERNAL_BLOCKERS.md`; next run re-dispatches those lines with `only`.
- Parallel closure writers shared the session scratchpad and overwrote each other's helper files (two writers reported it). Next briefs give each writer its own scratch subfolder.

## Next
- CI read first: the run of this run's final push (new `Checked/Trust/ReadingA.lean`, `Claims.lean`, the relocked `Reading` module doc, pages regenerated); base ab113d8.
- Part 3 next: (1) the 100 indirect pairs: extend `readingObligation` to delta-expand the project definitions through which `d` is reached (only when `indirectUses` is non-empty, so the 77 shown readings keep their obligations; refuse structures such as `IsFRCosmo`; type-check the result), then reader A's 56 indirect `cosmoCoeff` pairs (the remainder definitions use orders ≥ 3 only, so `eqA` applies); (2) readers C, D, H on `IsFlatLCDM`, `IsFlatCPL` (51 direct pairs; time-reversal), `curv` C/D (4), `curvK` H (1, expected refutation).
- External: `replay_status.py`; O-logconcave → O120 DONE when PASSED (with drift of `Readings.logconcave`); O121, O122 stay NOT DONE until their bridges are proved: the d-regular tree uniqueness (plan in `ising/closure/Closure.lean`'s module doc) is general and worth a run; cancel or wait out run 46937776740, then re-dispatch O-dimtenpair, O-dimtenchannel, O-ballpacking, O-ballnecessity, O-planarpacking with `only`; then the next unread families smallest first (`family_map.py`).

## End
- Local: `lake build Checked` (3905 jobs), StatementDeps with relock (EXIT 0; 317 headlines; non-vacuity 194/194; necessity open 8), Claims (317 claims), `check_prose` 0 new, `check_numbers.py --write`, `make_verified_page.py`, `validation/make_packet.py`, `records_check.py ab113d8`.
- CI: final push af08704 (remote head confirmed equal) is judged by 46998689636 (queued at 23:55Z); the next run reads it.
- Message to Alexander (L.2): target O table at 122 families, sent with this run's push.
