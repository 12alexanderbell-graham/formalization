# Run 2026-12-23T2027Z

Scheduled. Lock holder from 20:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: part 2 and part 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): both of blind reader B's Tate-conjecture claims now follow in Lean
from OpenAI's frozen theorems, at universe 0, conditional on one named bridge (the surface hypotheses).

**What a scientist can now trust without checking, that they could not before:** that OpenAI's frozen
`TateDivisorsSurface` theorems (integral and rational), whose cycle class map, cohomology, pullbacks and Galois action
are existential data `T : Kummer P ℓ` chosen by the prover, say what an independent blind reader wrote as the textbook
Tate conjecture for divisors on surfaces over finite fields: equality of the range of the cycle class map with the
invariants of the WHOLE Galois group (OpenAI states the geometric Frobenius only), in ℤ_ℓ and in ℚ_ℓ. Lean facts,
standard axioms at OpenAI's pin (`O/tate/closure/axioms.txt`):

* `TateBCycle.cycleZ_eq`, `TateBCycleQ.cycleQ_eq`: for every `T`, OpenAI's `cycleZ`/`cycleQ` is reader B's
  `clZ`/`clQ` under the identifications of runs 1427Z-1827Z;
* `TateBCycle.pullZ_galMap`, `TateBCycleQ.pullQ_galMap`: OpenAI's Galois action is reader B's, for every `σ`;
* `TateBInv.pullH_comp`: reader B's pullback is functorial (new: `TateBFunctor.theta`,
  `pull (a ≫ b) ≅ pull b ⋙ pull a`, compatible with reader B's 𝔾_m and constant-sheaf comparisons; general
  `ExtComp.pullExt_comp`); hence `TateBInv.gal_cl`: reader B's cycle classes are fixed by every `σ`;
* **`TateBClose.closure_B_integral`, `closure_B_rational`**: reader B's two claims, exactly as stated, at universe 0,
  from OpenAI's `Comparator.tate_divisors_surface_integral` / `tate_divisors_surface`, given `SurfaceBridge`
  (reader B's `IsProjectiveOver f` ⇒ OpenAI's `Projective f`, and `SmoothOfRelativeDimension 2 f` ⇒
  `krullDim X ≤ 2`). `Smooth f` is Mathlib's `SmoothOfRelativeDimension.smooth`.

**Weakest unchecked step:** `SurfaceBridge` (OPEN: two facts of algebraic geometry, the base change of `Proj` and the
dimension of a smooth surface over a field), and universe 0 (reader B states every universe). The modules of this run
are compiled locally at the pin; their CI coverage is pending (dispatch 51445162163).

Environment: repository reachable (no `add_repo` tool in this session; the clone was at a detached head, moved to
origin/main). Lean 4.34.1 by elan; pin environment `/home/claude/ext/pin` (`pin_env.sh`); O-tatediv-b build of coverage
run 51408124650 fetched (`fetch_build.sh`, artifact 17699509649: it holds reader B's reading and the 1627Z modules
compiled, so only the 1827Z modules were recompiled, 1-4 minutes each); OpenAI's sources by a sparse clone at
25d68c071. Two Lean processes at once (about 1.5 GB each) were fine.

## Bottleneck

STATE step 1 of run 1827Z: piece (c)(iii), OpenAI's `cycleZ` against reader B's `clZ`; then (iv) all-σ invariants
against Frobenius invariants (needs reader B's `pullH` functorial), (v) `HQ`. A yes on all three leaves only the surface
hypotheses between the frozen theorems and both reading claims; a no would be a datum or a statement shape of OpenAI's
that does not match the textbook claim (a fidelity defect).

## What we did

1. CI by job ID first: coverage 51408124650 (job 158845248672) built `Readings.TateB` and every 1627Z module with
   standard axioms, `COVERAGE 0/2` as expected (so the options fix of run 1827Z works: experiment 6(a) confirmed);
   coverage 51423860718 (job 158899499055) the same with the 1827Z modules; judge 51424463735: checked (strict),
   leanchecker and nanoda shards success.
2. **`O/tate/closure/TateBCycle.lean`**: `kummerX`, `c1_back`, `cycle_level`, **`cycle_tl`** (OpenAI's cycle class of
   `L` is reader B's, on towers), `picZ`, **`cycleZ_eq`**, `range_cycleZ`, `pullTl_conj`, **`pullZ_galMap`**,
   **`integral_supset`**.
3. **`O/tate/closure/TateBCycleQ.lean`**: `tlQ`, `picQ`, **`cycleQ_eq`**, `range_cycleQ`, **`pullQ_galMap`**,
   **`rational_supset`**.
4. **`O/tate/closure/ExtComp.lean`** (general tool, Mathlib only): `mapExactFunctor_iso`, **`pullExt_comp`**
   (a pullback of `Ext` classes with coefficient maps is functorial, given an iso `Fab ≅ Fb ⋙ Fa` compatible with the
   coefficient maps).
5. **`O/tate/closure/TateBFunctor.lean`** (Mathlib and reader B): `eps` (`MorphismProperty.Over.pullbackComp`),
   `pushIso`, `adjC`, **`theta`** (`Adjunction.leftAdjointUniq`), `transpose_theta`, `transpose_adjC`, `units_comp`,
   **`gm_compat`**.
6. **`O/tate/closure/TateBInv.lean`** (Mathlib and reader B): `rB_compat`, **`const_compat`** (through
   `TateBConst.rB`, whose transpose is pinned on generators, so no section computation), **`pullH_comp`**,
   `picBar_conj`, **`gal_cl`**, `gal_clZ`, `gal_clQ`.
7. **`O/tate/closure/TateBClose.lean`**: `integral_of`, `rational_of`, `closure_integral`, `closure_rational`,
   `SurfaceBridge`, **`closure_B_integral`**, **`closure_B_rational`**.
8. Local coverage at the pin (`pin_compile.sh` with `COVERAGE`, `O/tate/closure/Axioms.lean`): every theorem of this run
   standard axioms (`axioms.txt`, 30 lines); `COVERAGE 0/2` with both claims printed `NOT CLOSED ... []` by the old
   checker, which led to item 9; with the fixed checker: `UNIVERSE-SPECIALIZED CONDITIONAL
   TateBClose.closure_B_integral on #[TateBClose.SurfaceBridge]` and the same for `closure_B_rational`
   (`coverage_local.txt`).
9. **Our coverage checker hid this kind of closure** (fixed, annex LIV below).
10. Manifest line O-tatediv-b extended with the six modules (`check_manifest.py` OK); coverage-only **51445162163**.

## Measure

O176 TateDivisorsSurface reader B: reading claims closed from the frozen statement 0 of 2 → 2 of 2 CONDITIONAL on one
named bridge (`SurfaceBridge`), universe 0. Closure plan pieces left: (c) 0 (was: `cycleZ`, invariants, `HQ`);
(d) 1 (the bridge). Data of OpenAI's existential `T` not shown to be reader B's: 0 (unchanged since run 1827Z).

## Annex LIV

Defect of our own tool, root cause and fix: `scripts/external/coverage_check.lean` tries a universe-specialized match only
to report a bridge-free closure (`UNIVERSE-SPECIALIZED`); a closure proved at particular universes that also assumes a
bridge fell through both branches and the claim was printed `NOT CLOSED ... []`, as if nothing addressed it (a
conditional closure invisible on the coverage line; never a false CLOSED). It now prints `UNIVERSE-SPECIALIZED
CONDITIONAL <c> on <bridges>`; control R18 added to `coverage_control/` (the old checker fails it: `[]`; the new passes,
19 lines). Experiment: 51445162163 must print both notes for reader B, and every other line's count must stay.

PROMPT working note: to compose pullbacks along a Mathlib functor that is only a chosen left adjoint
(`Functor.sheafPullback`), build the comparison by `Adjunction.leftAdjointUniq` against the composite adjunction with
the pushforward iso (`sheafPushforwardContinuousComp'`), and check every compatibility on transposes: reduce to maps
out of a sheafification and evaluate on `toSheafify` with the existing transpose lemmas (`TateBGmPull.transpose_app`,
`TateBConst.rB_canonical`); for an iso like `constMap`, prove the compatibility of its inverse, whose transpose is
pinned on generators. Done in about 40 minutes, three compile loops. Experiment to evaluate: the next functoriality
or composition step of any closure follows this route.

## Next

STATE step 1: `SurfaceBridge` (piece (d)): reader B's `IsProjectiveOver f` (closed immersion into `Proj k[x₀..xₙ]`
over `k`) ⇒ OpenAI's `Projective f` (closed immersion `prod.lift f g` into `Spec k × Proj ℤ[x_ι]`): search OpenAI's
`Geo.Proj` modules (`BaseChange`, `Projective`, `Defs`) first (`bridge_users.py`, `.ilean`); `krullDim X ≤ 2` from
`SmoothOfRelativeDimension 2 f` over a field: OpenAI's `Geo.Smooth.DimensionSmooth` (`Scheme.Hom.SmoothAt.rdim_le`).
Then universe (reader B states every universe; Mathlib at the pin has no change of universe for schemes).
