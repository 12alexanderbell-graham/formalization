# Run 2026-12-24T1427Z

Scheduled. Lock holder from 14:35Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the blocker common to readers A and C, the smooth
projective model of a global function field.

**What a scientist can now trust without checking, that they could not before:** that every global function field `K`
over a finite field `k` with `k` algebraically closed in `K` (reader A's hypotheses: `[FunctionField k K]` and
`hconst`) is the function field of an OpenAI `Base` over `k`, the object OpenAI's frozen FunctionFieldBSD theorem
quantifies over: Lean definition **`FFCurveFin.modelBase`** (the normalization of OpenAI's `ℙ¹_k` in `K` along a
separating transcendental, projective, smooth of relative dimension 1 and geometrically connected over `k`, every
field checked by Lean) with **`FFCurveFin.modelK`** (its function field is `K`, constants to constants: **`FFCurveFin.modelK_const`**, reader A's `SmoothCurve.compat`) and **`FFCurveFin.exists_modelBase`**
(a separating transcendental exists for every finite extension of `k(X)`). Neither Mathlib at the pin nor OpenAI's
library has this. Along the way, general tools Mathlib lacks: **`FFCurveFin.exists_sepT`** (a separating transcendental
of a global function field), **`FFCurveFin.isDomain_tensor`** (`Ω ⊗[k] K` is a domain for every algebraic `Ω / k` when
`k` is perfect and algebraically closed in `K`; with `irreducible_map_of_const`, `minpoly_eq_map`,
`algebraic_linearDisjoint`), **`FFCurveFin.geomConn`** (the normalization of an OpenAI base in such a `K` is
geometrically connected over the constants), **`FFCurveFin.normFFEquiv`** (the function field of the normalization of
an integral scheme in a finite extension `K` is `K`, through the sections over any nonempty affine), and
**`FFCurveFin.genMap_phiT_π`** (`Spec K → ℙ¹_k` lies over `k`). 50 declarations, axioms `[propext, Classical.choice,
Quot.sound]` (`O/ffbsd/axioms.txt`); compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b)
against the O-ffbsd-b build of 51595337949; CI coverage-only dispatched at this run's final module commit (every module; run ID in CHANGELOG and STATE).

**Weakest unchecked step behind it:** none inside these declarations (they are definitions and theorems about them,
standard axioms); for the row, no reading claim of readers A or C is closed yet: the remaining link is piece (vi),
the transport of each reader's places, completions, Galois groups, Tate data and local factors along `modelK`, plus
the places half of piece (v) (OpenAI's closed points of `modelBase` against reader A's normalized valuations / reader
C's DVR subrings). The row stays **NOT DONE**.

## Environment

Repository reachable (the session clone's local `main` was 50 commits stale and divergent again in a shallow clone;
`git checkout -B main origin/main` before `start_run.sh`, every stale commit is on origin). `add_repo` is not a tool of
this session; the repository was already cloned with push access. Lean: elan installed by `start_run.sh`; pin
environment `/home/claude/ext/pin` (`pin_env.sh`, Mathlib cache, about 2 minutes); O-ffbsd-b build fetched
(`fetch_build.sh`, artifact of 51595337949, 3,631 oleans, with run 1227Z's modules); openai/math at 25d68c071 by sparse
checkout (`lean/OAI/AlgebraicGeometry/`, `lean/OAI/NumberTheory/Transcendence/`). CI working.

## CI read by run and job ID

1. Coverage-only 51595337949 (run 1227Z, nine modules, at 03de81ec), job `coverage (O-ffbsd-b)`: build `built`, every
   module standard axioms (`FFBSDEulerB` 6, `FFCurveSepFinite` 1, `FFCurveNormFin` 3, `FFCurveNormGen` 10,
   `FFCurveSmoothIC` 1, `FFCurveNormBase` 1, `FFCurveNormSmooth` 9, `FFCurveBaseP1` 3 declarations, 0 non-standard),
   `COVERAGE 0/3` (380 closure theorems; reader B's Ш closure reported UNIVERSE-SPECIALIZED), exit 1 as expected.
2. Judge 51584033961 (becb497e, run 1027Z's final commit): every job green, `work` included.
3. Judge 51595548419 (cf5419c0, run 1227Z's final commit): every job but `work` green at 15:25Z; `work` running.
4. This run's coverage-only 51612229370 (at a5352af6) and 51613488857 (at 9a3172cd) were cancelled, each for the next,
   which carries more modules.

## Work

The route is run 1227Z's `O/ffbsd/CURVE_ROUTE.md`. Pieces (a), (iv) and the function-field half of (v) are done;
every module is a general tool.

1. **(a) The separating transcendental and `K(ℙ¹_k) = k(X)`.** `curve/SepT.lean` (Mathlib only): `essFiniteType_ff`,
   `isTranscendenceBasis_X` (the image of `X` is a transcendence basis of `K / k`), **`exists_sepT`** (Mathlib's
   `exists_isTranscendenceBasis_and_isSeparable_of_perfectField` gives a separating basis; it has one element by
   `IsTranscendenceBasis.lift_cardinalMk_eq`; finiteness by `Algebra.finite_of_essFiniteType_of_isAlgebraic`; first
   attempt). `curve/P1FF.lean`: `iA`, `U0` (OpenAI's chart 0, `ProjectiveLine.ofAffine`), `gammaEquiv`
   (`Γ(ℙ¹_k, U0) ≃ k[X]` through `appIso`, `AffineSpace.isoOfIsAffine`, `ΓSpecIso`), **`ffEquiv`**
   (`K(ℙ¹_k) ≃ k(X)`, `functionField_isFractionRing_of_isAffineOpen`), `ffT`, `phiT`, **`phiT_finite_sep`**,
   `exists_phi`; three compile loops (OpenAI's `instance : IsIntegral B.X` is not found for the abbrev `baseP1 k`:
   `base_isIntegral` re-exposes it).
2. **`Spec K → ℙ¹_k` lies over `k`** (`curve/P1Const.lean`): `gammaIso`, **`gammaIso_const`** (on `U0` the pullback of
   the constants is `MvPolynomial.C`, at the level of morphisms: `appLE_comp_appLE`, OpenAI's `ofAffine_π`,
   `isoOfIsAffine_inv_over`, `isoSpec_Spec_inv`, `ΓSpecIso_naturality`), `gammaEquiv_const`, `germ_top_eq`,
   `phiT_const`, `secIso_top_hom`, **`genMap_phiT_π`** (`ext_of_isAffine`, then `app_secIso`). About ten loops; the
   element-level `rw` through `commRingCatIsoToRingEquiv` failed on instance paths, the morphism-level statement went
   through.
3. **(iv) Geometric connectedness.** `curve/ConstAlg.lean` (Mathlib only): **`irreducible_map_of_const`** (Mathlib's
   `integralClosure.mem_lifts_of_monic_of_dvd_map`: a monic factor over `K` of a monic `f ∈ k[X]` has coefficients
   integral over `k`, so in `k` by `hconst`; first attempt), `minpoly_eq_map`, `adjoin_linearDisjoint` (power basis,
   Mathlib's `IntermediateField.LinearDisjoint.of_basis_left`), `exists_prim`, **`algebraic_linearDisjoint`** (finite
   subfamilies of a basis lie in a simple subextension), **`isDomain_tensor`** (`IntermediateField.LinearDisjoint.isDomain`
   in `AlgebraicClosure K`). One timeout: `exact HF.linearIndependent_left ha` against a goal stated as
   `(B.val ∘ b) ∘ Subtype.val` ran out of heartbeats; stating the composite as `have` and `rw [show … from rfl]`
   compiled at once. `curve/GeomConn.lean`: `irreducible_of_pb` (a pullback of `Spec K` and `Spec Ω` over `Spec k` is
   `Spec (K ⊗ Ω)`), **`geomConn`** (OpenAI's public `Scheme.Hom.geometricallyConnected_test` with the single test field
   `AlgebraicClosure k`, `isDominant_baseChange_of_isOpenMap`, `irreducibleSpace_target`, pasting
   `IsPullback.paste_vert`; two loops). Run 1227Z had sized (iv) at "one to two runs; the least certain piece"; it took
   about 25 minutes once Mathlib's linear-disjointness API and OpenAI's test were listed.
4. **(v), first half: the function field.** `curve/NormFF.lean` (Mathlib only): `algU`, `secAlgEquiv`, `secNorm`
   (sections of the normalization over `fromNormalization⁻¹ U` are the integral closure of `Γ(Y, U)` in `K`:
   `normalizationObjIso`, `integralClosure_map_algEquiv`), `isFractionRing_ic`
   (`integralClosure.isFractionRing_of_algebraic`), **`normFFEquiv`**, `normFFEquiv_algebraMap`, **`secNorm_val`** (the
   value in `K` of a section is its pullback along `toNormalization`, `normalizationObjIso_hom_val`). Three loops.
5. **Assembly** (`curve/Model.lean`): `model_of_sepT`, **`exists_model`** (with `genMap φ ≫ π = Sp.map (algebraMap k K)`),
   **`modelBase`** (an OpenAI `Base`: `k`, `ringChar k`, the normalization and its structure map, with `normProjective`, `normDim1`,
   `geomConn`), `modelBase_X`, **`exists_modelBase`**, **`modelK`**.
6. **`modelK` respects the constants** (`curve/ModelConst.lean`): `germ_top_eq_alg`, `secIso_appLE`, **`normFF_const`**
   (for any OpenAI base and `φ` over `B.k`, `normFFEquiv` sends the germ of a constant `c` to `c`; through
   `normFFEquiv_algebraMap`, `secNorm_val`, `appLE_comp_appLE`, `toNormalization ≫ fromNormalization = genMap`),
   **`modelK_const`**. Five loops.
7. Manifest line O-ffbsd-b extended with the eight modules (`check_manifest.py` OK).

## Annex LIV

- **Pattern noticed:** piece (iv) was sized "one to two runs; the least certain piece" and took 25 minutes; run 1227Z's
  own record shows the same for its pieces (ii) and (iii), and the PROMPT notes of runs 2027Z-2227Z record the same
  overestimate three times. The size came from the mathematics (the textbook proof of geometric connectedness goes
  through `H⁰(X, O_X) = k` and flat base change), not from the library: Mathlib's `IntermediateField.LinearDisjoint`
  (with `of_basis_left`, `isDomain`) and OpenAI's `geometricallyConnected_test` reduce it to one irreducibility
  statement. The existing instruction to list pieces with `mathlib_concept.py` before deferring did not prevent the
  overestimate because the piece was not deferred, only sized. Fix: the PROMPT working note of this run says to size a
  route piece only after a concept search for each lemma the textbook proof uses AND for an alternative criterion of the
  conclusion (here: "geometrically connected" + "test", "LinearDisjoint" + "isDomain"); experiment for a later run:
  are the next route's sizes closer to the time taken?
- Experiments evaluated: (a) run 1227Z's `referee_verdicts.py` in `start_run.sh`: positive; this run's start printed
  the three non-FAITHFUL FunctionFieldBSD verdicts (reader B leading FALSE AS STATED, reader C leading and Ш DEFECT)
  and no closure of those claims was planned; (b) run 1027Z's note (no local `Algebra F (AlgebraicClosure K)`):
  positive, `isDomain_tensor` uses only Mathlib's derived `Algebra k (AlgebraicClosure K)`; (c) run 0827Z's PRIVATE
  marking: not needed this run (only public OpenAI names used: `ProjectiveLine.*`, `geometricallyConnected_test`,
  `isDominant_baseChange_of_isOpenMap`, `irreducibleSpace_target`).
- PROMPT working note (oldest moved to `PROMPT_NOTES.md`); `validation/TOOLS.md` regenerated.
