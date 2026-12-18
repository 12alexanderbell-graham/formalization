# Run 2026-12-18T1627Z (scheduled; lock holder from 16:32Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O (part 2: the system on AI science it did not produce; part 3: what the gates catch).

**What a scientist can now trust without checking, that they could not before:** OpenAI's universal-group paper (O19) claims a corollary with no Lean statement: a finitely generated group embeds in its universal group of type F∞ exactly when it is recursively presented. Two blind readers' versions of that corollary (one group `H` with Theorem 1.1 and Corollary 1.2) are now machine-checked at OpenAI's pin, from OpenAI's own library and our new r.e. word-problem tools. Our 2026-11-27 record said this rests on Higman's embedding theorem, "not in Lean". OpenAI's library proves Higman's embedding theorem; the record was wrong because the adjudication read only the comparator challenge.

**Weakest unchecked step:** unchanged, the 252 declarations of the five kernel-heavy OpenAI lines that only nanoda has checked. For this run's work: the O-finfty replay passed nanoda and leanchecker 4/4, so nothing rests on one kernel. Fidelity: readers A and C also state the corollary for every `H` of type F∞; that version needs "F∞ ⇒ finitely presented", which Mathlib cannot state usefully yet (no van Kampen theorem for CW complexes).

Environment: repository reachable; no `add_repo` tool in this session, clone already in place (detached HEAD at origin/main; the local `main`, shallow and stale, was moved to origin/main; nothing on the remote rewritten). Local Lean 4.35.0 (elan); pin environment (Lean 4.34.1, Mathlib d13f23b) rebuilt at `/home/claude/ext/pin` from `runs/2026-11-26T1529Z/S/env/`. CI working. openai/math reached only through our CI build artifacts (`fetch_build.sh`).

## What we did

1. **CI read first** (STATE step 1): O-erdosap 50279532017 hit the 320-minute limit while building OpenAI's 4,775-module closure from zero (its earlier artifact had expired); it uploaded a 3.0 GB partial build. Re-dispatched (50339316982) so the build resumes from it; O40's density-bound search waits on that build.
2. **O19, Corollary 1.2** (lib_search_queue row, STATE step 4). Library search on the O-finfty build found `OAI.Higman.NormalWords.embeds_presentation` (a presentation on three letters whose relators are enumerated by a computable function embeds in a finitely presented group: Higman's embedding theorem), `ThreePresentation.fromC` (countably generated presentations into three-generator ones), and `AscendingTorus.finitelyPresented` (the universal group is built finitely presented). Lean, at the pin, about 70 minutes:
   - `REWords.lean` (`Closure.REWords`, general tools): `re_enum` (an r.e. predicate with a default value is the range of a computable function; Mathlib has `REPred` but no enumeration), `primrec_reduce` (`FreeGroup.reduce` is primitive recursive), `re_mem_normalClosure` (the word problem of a group with finitely many relators is r.e.: products of conjugates of relators, compared after reduction).
   - `FInftyRP.lean` (`Closure.FInftyRP`, general tool): `rp_of_embeds_fp`, `rp_iso_of_embeds_fp` (a quotient of `FreeGroup (Fin n)` that embeds in a finitely presented group has an r.e. set of relators: substitute words for the generators, then the r.e. word problem); `fg_surj`.
   - `FInftyCor.lean` (`Closure.FInftyCor`): `strong_main` (the frozen theorem's construction re-run with the finite presentation kept), `embeds_of_rp` (r.e. words → enumeration → generators renamed into ℕ → OpenAI's three-generator substitution → `embeds_presentation`), `A_iff`, `B_iff`, the closures **`A_bundled`** and **`B_cor`**, and for every `H`: `A_cor_if`, `C_cor_if` ('if' half) and `A_cor_of_fp`, `C_cor_of_fp` (both halves when `H` is finitely presented).
   - **CI: O-finfty 50343336068 replay PASSED**: match, PIN CHECK PASSED, standard axioms on every closure declaration, nanoda OK (7,919,330 export lines), **COVERAGE 5/7** (was 3/7). Open: `ReaderA.reading_cor_1_2`, `ReaderC.FInfty.reading_finfty_recursive` (every `H`; residual F∞ ⇒ finitely presented, `EXTERNAL_BLOCKERS.md`). **Leanchecker 4/4 PASSED** (56 modules; `Closure.REWords`, `Closure.FInftyRP`, `Closure.FInftyCor`, `Closure.FInfty`, `Readings.FInfty` included): nothing in this run's work rests on one kernel.
3. **Library searches recorded** (lib_search_queue): O31 (the library defines the hypothesis of (i), `RealValuedMeasurableContinuum`, and never uses it in a declaration name; (i) is not in the build), O38 (no Bruck theorem, no commuting-family statement). Builds of 16 lines fetched; declaration names of 14 dumped.
4. **Junk scan** (STATE step 3) on the frozen statements of the lines whose builds were fetched: results below.
5. **Annex LIV: `scripts/external/lib_names.sh`** (below).

## Annex LIV

- **Library search by full-name substring hid the decisive theorem. Cause:** `lib_probe.sh -s` matches substrings of full names and costs about 40 s per call; on O-finfty every one of 2,280 `OAI.UniversalFInfinity.*` names contains "Universal", so `-s embed`/`-s universal` printed walls of names and `embeds_presentation` (namespace `OAI.Higman.NormalWords`) was found only after filtering the last name component by hand. **Fix:** `lib_names.sh <line> '<regex>' ...` dumps a build's declaration names once (cached, generated helpers dropped) and greps the last component; then `lib_probe.sh -p` prints the statements. Tested on O-finfty (2,296 names; `higman|embeds_presentation` → the one theorem). **Experiment:** next library searches use it; does a search take one call instead of several?
- **Fourth recurrence of "rests on X, not in Lean" when the outside library proves X** (O157, O83, O104's corollary, now O19). The existing fix (`lib_search_queue.py`, run 0427Z) listed O19 with an unexpired build, and following it found the theorem: the queue works when runs take its rows. No new fix; the queue's DISCLOSED rows are the next work.
- Background jobs started with `( … &)` inside a tool call were killed when the call returned (four empty name dumps); `nohup … &` survived. Already in PROMPT notes for `done_audit.py`; no change.
- **Previous experiment (run 1427Z, junk_scan + goal_guard note placement):** this run's PROMPT note went into the notes list; goal_guard passed on push. junk_scan ran on 14 more lines (below).

## Junk scan

`junk_scan.sh` on the frozen statements of the lines fetched this run (control PASSED first). Classified by reading the definitions with `lib_probe.sh -p` where the time allowed; "not classified" means the operation is listed and nobody has yet said what guards it.

| line (row) | frozen theorem | operations reached | guarded? |
|---|---|---|---|
| O-finfty (O19), O-hadamard (O22), O-sepquot (O31), O-fixedpoint (O38), O-hochschild (O54), O-cannon (O130), O-matchings-fpras (O154), O-kaplansky2 (O3) | each line's frozen theorem | none | nothing to check |
| O-ballpacking (O112) | `HigherDimensionalBallPacking.main_theorem` | `fderiv` in `SymplecticOn` | guarded: `SymplecticOn U f` asserts `IsOpen U` and `ContDiffOn ℝ ⊤ f U`, and the derivative is taken only at `x ∈ U` |
| O-dimtenpair (O113) | `DimensionTen.main_pair` | `Real.sqrt` in `exteriorIsometry`, `symmetricIsometry` | guarded: the argument is the constant 2 |
| O-ionization-main (O150) | `CoulombAtom.generalized_ionization` | `sInf` in `energy`, `tfEnergy`; integrals in `FormAdmissible`, `formEnergy`, `TFAdmissible`, `tfFunctional` | integrals: guarded by the integrability conjuncts of `FormAdmissible` (`MemLp`, `Integrable` of every Coulomb term) and `TFAdmissible` (`Integrable` ρ, ρ^{5/3}, ρ/‖x‖, the direct term; ρ ≥ 0 a.e.; ∫ρ = M). TF `sInf`: guarded by release lemmas `tfEnergy_class_nonempty` (M ≥ 0) and `tfEnergy_class_bddBelow` (Z > 0). Quantum `sInf` in `energy`: **not settled this run**: the release proves `energy_range_bddBelow` (the values over N are bounded below), but no lemma found that each defining set is bounded below; if one were not, `energy` would be the junk value of `sInf` there |
| O-ionization-radii (O150) | `NeutralAtom.generalized_outer_radii` | 7 (`sInf` in `radius`; integrals in `HasWeakGradient`, `normSquared`, `energy`, `exteriorMass`, `density`; `fderiv` in `HasWeakGradient`) | not classified (the release has `BddBelow` lemmas for the TF functional and the sector forms) |
| O-slelower (O117) | the line's frozen theorem (manifest) | `Real.toNNReal` (`IsCapacityTwoWitness`), `Real.sqrt` (`IsOrdinaryChordalSLE`), `Real.log` (`hFormula`), `ENNReal.toReal` (`extendedGauge`) | `extendedGauge` at ⊤: already analysed (run 2026-12-02T2028Z: the frozen gauge sends ⊤ to h 0 = 0, reader A to ⊤; closed both ways); the other three not classified |
| O-conjpoints (O143) | `ThreeManifold.main_theorem` | `fderiv` (`OrientedAtlas`, `coordPartial`), `deriv` (`alongDerivative`, `IsGeodesicOn`, `IsJacobiFieldOn`) | not classified |

Next: classify the open lines (O150 quantum `sInf` first: a junk `energy` would change what the ionization statement says).

## CI

- O-finfty 50343336068: replay PASSED (match, standard axioms, nanoda), COVERAGE 5/7, leanchecker 4/4 PASSED.
- O-erdosap 50339316982: resumed build in progress.
