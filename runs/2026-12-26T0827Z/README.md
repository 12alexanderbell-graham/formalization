# Run 2026-12-26T0827Z

Scheduled. No `LOCK` or `EXTERNAL_LOCK` at the start (run 0627Z released `LOCK`); this run took `LOCK` at 08:28Z
(heartbeat by `scripts/external/heartbeat.sh`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface): **blind reader B's two Tate claims are now derived from
OpenAI's frozen theorems at EVERY universe**, the end of the universe route started by run 2026-12-25T1027Z.

**What a scientist can now trust without checking, that they could not before:** that OpenAI's frozen
`Comparator.tate_divisors_surface_integral` and `Comparator.tate_divisors_surface` (stated at universe 0) imply blind
reader B's integral and rational Tate conjecture for divisors on surfaces exactly as reader B stated them, for surfaces
in every universe: **`UnivTateBClaims.closure_B_integral_univ : type_of% @ReaderTateB.reading_tate_integral.{u}`** and
**`closure_B_rational_univ : type_of% @ReaderTateB.reading_tate_rational.{u}`** (local compile at OpenAI's pin, kernel
included, axioms `propext, Classical.choice, Quot.sound`; local `#closure_coverage`: **`COVERAGE 2/2`**, where every CI
count until now was `0/2`, UNIVERSE-SPECIALIZED). So OpenAI's statement is no weaker than reader B's reading of the
claim, including the universe generality reader B wrote.

**Weakest unchecked step behind it:** CI's compile and coverage count of the three new modules (coverage-only
**51928150276**, dispatched at 02832e20, expect `COVERAGE 2/2`), and the two-kernel replay of the line (**51928445262**, dispatched, not finished).
For the TateDivisorsSurface verdict: blind reader A (FAITHFUL WITH GAPS, not closed), reader C (FALSE AS STATED, a
reader defect), and the excerpt check (STATE open question 1). Row O176 stays **NOT DONE**.

## Environment

Repository reachable (session clone at a detached head with a stale local `main`; `add_repo` is not a tool of this
session; `git checkout -B main origin/main`, then `start_run.sh`). Lean: elan by `start_run.sh`. Pin environment
`/home/claude/ext/pin` by `pin_env.sh` (toolchain and manifest of openai/math at 25d68c071, blobless clone). O-tatediv-b
build of run 51889934449 fetched (`fetch_build.sh`): it lacks `UnivXbarLift`, `UnivTateBDeltaPull`,
`UnivTateBAssembly`, `TateClaimTransportPi`, compiled locally. 8 GB, 2 cores, **no swap**: 8 GB swap file added this run
(see Annex LIV). CI working.

## CI read by run ID

**51908475208** (d6e90033) and **51918669235** (06b0a687): both still in the replay step at the end of this run
(started 06:21Z and 07:59Z; coverage-only builds of this line take more than three hours). Not read; carried to the next
run. They check a subset of the modules of 51928150276.

## Work (`O/tate/universe/`, tests in `bisect/`)

1. **Rational transport** (`Transport.lean`, `Closure.UnivTateBTransport`, replacing run 0627Z's file in the manifest:
   its content plus the rational half). Run 0627Z's open `add` cases avoided, not forced:
   - `clQ_comm` as an equality of `ℚ_ℓ`-linear maps by `TensorProduct.AlgebraTensorModule.ext`, with the new
     one-object `clQ_tmul' : clQ (a ⊗ x) = a ⊗ cl x` (from the general `tmulQ'`). `bisect/A.lean`: the same `ext` with
     the scalar form `a • (1 ⊗ cl x)` timed out at the second `LinearEquiv.baseChange_tmul` (`A_out.txt`); `B.lean`:
     the `toLinearMap` coercions need `LinearEquiv.coe_coe` (`B_out.txt`); `C.lean`: `clQ_comm` passes (`C_out.txt`).
   - `gal_comm_bc` as an instance of **`bc_comm`** (general, over variable modules: a linear equivalence intertwining
     two endomorphisms intertwines their base changes). The `ext` proof at reader B's `Tl` timed out (`C_out.txt`);
     `bisect/D.lean` (imports reader B only): `bc_comm` instantiated and a `baseChange_comp` proof both pass in two
     minutes.
   - **`rational_transport`**, local compile at the pin, kernel included, standard axioms (`axioms_transport.txt`).
2. **`Lift.lean`** (`Closure.UnivTateBLift`, from run 0427Z's `Transport_draft.lean` minus its two transports):
   `psi_gal'`, **`integral_lift`**, **`rational_lift`** (run 0427Z's `phi`, `psi`, `psi_cl`, `psi_gal'` into the two
   transports). First compile, standard axioms (`axioms_lift.txt`).
3. **`Claims.lean`** (`Closure.UnivTateBClaims`, run 0427Z's `Claims_draft.lean` importing `UnivTateBLift`):
   **`closure_B_integral_univ`**, **`closure_B_rational_univ`**: `reader_lower` to universe 0, OpenAI's frozen theorems
   there, `TateBClose.integral_of`/`rational_of`, then the lift. First compile, standard axioms (`axioms_claims.txt`).
   Local coverage (`coverage_local.txt`): both reading claims of `Readings.TateB` closed, `COVERAGE 2/2`.
4. `Closure.UnivTateBAssembly` (run 0427Z, unchanged) was killed for memory twice here (exit 137; markers in
   `bisect/AsmM.lean`: in its first declaration `hGmEquiv`, about 4.7 GB RSS sampled before the kill); with an 8 GB swap
   file it compiled (`compile_assembly_swap.log`, peak swap use about 0.3 GB).
5. Manifest line O-tatediv-b: `UnivTateBTransport` path to this run's file; `UnivTateBLift`, `UnivTateBClaims` added;
   `check_manifest.py` OK; coverage-only **51928150276** dispatched, then the full two-kernel replay **51928445262**.
6. **Reader A sized** (`O/tate/A_ROUTE.md`): close it from reader B's proved claims by transport along a big-site /
   small-site comparison; the main piece (`Ext(ℤ[h_U]^sh, F) ≅ Ext(ℤ, F∣_U)`) has its Mathlib tool
   (`Adjunction.extEquiv` for exact adjoint pairs). Nothing compiled for reader A.

## Measure

Reader B's TateDivisorsSurface claims derived from OpenAI's frozen theorems at their stated universe: **0/2 → 2/2**
(local compile and local coverage count; CI pending). Transports compiled 1/2 → 2/2. Open pieces of reader B's
universe route: 2 → 0. Memory kills this run: 2 (both the same unchanged module, removed by swap). General tools +1
(`UnivTateBTransport.bc_comm`).

## Annex LIV

1. Root cause of part of the memory kills of the last runs: the session had no swap while every CI job adds one
   (`add_swap.sh`). `start_run.sh` now adds 8 GB (when no swap is active, keeping 20 GB of disk free). Experiment for
   later runs: count exit-137 kills per run and how many survive with swap; watch that runaway kernel checks still show
   (swap use past about 2 GB).
2. PROMPT working note: tensor-product equations at reader-B objects by `AlgebraTensorModule.ext` with scalar-free
   one-object lemmas, or by a Mathlib-only lemma over variables, never by `induction` (elaborator timeouts in the `add`
   case). Positive here (`clQ_comm`, `gal_comm_bc`).
3. Evaluated: run 0627Z's note (one-object general lemmas instantiated per object; two-object statements by rewriting):
   positive again (`clQ_tmul'`, `clQ_comm`, `rational_transport`, and the instantiations in `Lift.lean`, first compile).
   Run 0427Z's note (progress markers): positive (located the Assembly kill in one compile).
