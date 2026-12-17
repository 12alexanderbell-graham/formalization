Now: done; lock released at 06:10Z. O62: reader B's Corollary 1.3 closed on CI (49978223473 PASSED, coverage 6/10 on the line, 9/10 across both); reader C's UNIVERSE-SPECIALIZED; UNIVSPLIT gate added and swept (2 hits).

# Run 2026-12-17T0427Z (scheduled)

Role: lock holder from 04:33Z (no lock held at start; 0227Z released). Environment: repository reachable (add_repo not
offered; the clone was a detached head at origin/main and local `main` a stale branch whose commits are all on origin,
reset by `start_run.sh`); elan by `start_run.sh` (Lean 4.35.0); OpenAI's release at 3344da5 (all of `lean/`); pin
environment `/home/claude/pin` (Lean 4.34.1, Mathlib d13f23b) by `pin_env.sh`; 2 cores, 7 GB. CI: external.yml
read and dispatched through the API.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make; the gates that judge it). O62's open
judgment link (readers disagree whether Corollary 1.3's constant is "the" constant or "every" constant of Theorem 1.2)
stops mattering for reader B: the stronger reading is now a kernel-checked consequence of OpenAI's library. And the
readings gate learns one new defect shape (a hypothesis silently at another universe), found in two frozen readings.

**What can a scientist now trust without checking it themselves, that they could not before?** That for every constant C for which reader B's Theorem 1.2 (Kadison's uniform commutator estimate) holds, every von Neumann algebra M and every operator T satisfy dist(T, M) ≤ 2C α_M(T), and that this follows by a kernel-checked proof (standard axioms; nanoda on CI) from what OpenAI's Lean library proves. Before, only "some constant" (reader A's reading) was checked. And that a reading whose hypothesis silently quantifies over a different universe than its conclusion is now flagged by a gate before anyone writes a closure for it.

**Weakest unchecked step:** reader C's Corollary 1.3 as frozen has two universe parameters (estimate on `Type u_1`,
conclusion on `Type u`); it is closed only at `u_1 = u` (UNIVERSE-SPECIALIZED). The general form needs the commutator
estimate moved between universes (a separable-model argument with Kaplansky density), not attempted.

## What we did
1. **O62, readers B's and C's Corollary 1.3 for every admissible constant**
   (`runs/2026-12-17T0427Z/O/kadison/ClosureBC.lean`, module `Closure.KadisonBCCor`, imports the solution module
   `OAI.Analysis.KadisonSimilarity.UnconditionalSimilarity`). The 2026-12-10 records said B's and C's form "does not
   follow from the frozen statements, needs the paper's Arveson argument"; OpenAI's library proves that argument
   (`hyperreflexivity_of_spectralSteps_and_arveson` with `spectralStepApproximation` and `arvesonDistanceFormula`, all
   in the solution module's import closure). Bridges, against the library's definitions: the reader's admissibility
   gives `CommutatorEstimate Q C` on every von Neumann algebra `Q` (B: `amplify`/`diagAmp` = `matrixOperator`/`amplify`;
   C: `opNormH` = the operator norm of `ℓ²(Fin h, K)`, `IsUnitalVN` ⇔ Mathlib's `VonNeumannAlgebra`; both:
   `g_P(Y) ≤ scalarCommutatorNorm P Y`, `n = 0` trivial, `C ≥ 0` from `admissible_nonneg` of run 0227Z), and
   `α_M = offDiagonalSeminorm`. Compiled at the pin against a stub of the solution module that declares the three
   library theorems (`sorry` only there; every bridge standard axioms); the replay builds the real library.
   Manifest line O-kadison + `Closure.KadisonBCNonneg`, `Closure.KadisonBCCor`; dispatched 49978223473.
2. **Reader C's reading is universe-split.** `#check` with `pp.universes`: `ReaderC.reading_cor_1_3.{u_1, u_2}` takes
   `UniformCommutatorConst.{u_2} C` and concludes on `H : Type u_1`: the reader wrote `UniformCommutatorConst C` with
   no universe and Lean generalized it, while its comment 3 says "K, H, A are all in one universe u". A Translation
   error of the reading (not of the source, not of OpenAI's Lean). The closure is stated at `.{u, u}`; the coverage gate
   keeps the claim's universes rigid and reports it UNIVERSE-SPECIALIZED (as designed).
3. **Annex LIV, the root cause as a gate**: `#fun_keys` (`scripts/external/fun_keys.lean`, run by `compile_closure.sh`
   on every Readings module before closures) now reports `UNIVSPLIT`: a theorem universe parameter that occurs only in
   non-dependent hypotheses. Control `scripts/external/fun_keys_control.lean`: exactly one hit (`FKControl.split`),
   none for the explicit-universe and shared-universe variants (run here). PROMPT working note (briefs: give every
   universe-polymorphic definition in a hypothesis its universe).
4. **Sweep of every frozen reading** (224 Readings modules of the manifest at the OpenAI pin, 12 per elaboration;
   `Readings.LangPinned` skipped, it imports the library): about 10,000 declarations, **two hits**: O62 reader C `reading_cor_1_3` (real: the closure is UNIVERSE-SPECIALIZED, blocker recorded) and O31 reader C `reading_sepquot_thm11_ii` (CH at its own universe: harmless, `runs/2026-12-17T0427Z/O/sepquot/ChUniv.lean` `ch_univ` proves CH at universe u ⇔ at universe 0, standard axioms locally). Batches with an unclosed section in one module were re-elaborated module by module where the cascade cut declarations (ten modules).

## CI read this run
- **O-kadison 49978223473: replay PASSED** with the real library: match, standard axioms (`Closure.KadisonBCCor`: 21
  declarations, 0 non-standard; `closure_B_cor_1_3`, `closure_C_cor_1_3` standard), nanoda OK (15.2 M lines);
  COVERAGE 6/10 on the line: `ReaderB.readingHyperreflexivity` closed by `closure_B_cor_1_3`,
  `ReaderC.reading_cor_1_3` NOT CLOSED [UNIVERSE-SPECIALIZED]; Theorem 1.2 (A, B, C) are closed on O-kadison-commutator.
  Leanchecker (4 shards) running at 06:03Z.
- O-gausssum 49967088059 (O127), O-fourexp 49943768481, O-padicschanuel 49943790136, O-schdiff 49943812126,
  O-cfourexp 49953503560, O-schanuel 49956887005: still in progress at 06:03Z (replay step).

## Not done / next
STATE.md "Exact next step".
