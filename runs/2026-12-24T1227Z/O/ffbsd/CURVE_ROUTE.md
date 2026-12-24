# O176 FunctionFieldBSD: the curve-model blocker of readers A and C, sized (run 2026-12-24T1227Z)

**Why it blocks.** OpenAI's frozen theorem quantifies over `Base` (a projective, smooth of relative dimension 1,
geometrically connected curve `X → Spec k` over a finite field). Readers A and C quantify over a global function
field `K` (A: `[FunctionField Fq K]` with `Fq` algebraically closed in `K`; C: `K` finite over `RatFunc (ZMod p)`,
constant field `algebraicClosure (ZMod p) K`). Every A and C claim therefore needs, for each such `K`, a `Base B`
with `B.K ≃ K` over the constants, before any of the machinery built for reader B (completions, Galois groups,
Tate modules, local factors, Euler product, Ш) can be transported. Mathlib at the pin has no smooth projective model
of a function field. (Reader B avoided this by quantifying over the curve itself.)

**Status after this run.** Reader B: Ш closed at universe 0 (run 0427Z); rank closed at universe 0 except the
convergence part on `Re s > 3/2` (`FFBSDEulerB.reading_ffbsd_rank_B_of_conv`, this run), which run 0627Z's referee
judged background; leading FALSE AS STATED (run 0827Z's referee: `NeronTateData` does not pin the pairing's scale,
`referee/test_B_rescale.lean`), so it cannot be closed and is not a release gap. So no reading claim of A or C can
move without the curve model, and the curve model is the common blocker of the six A and C claims.

**What OpenAI's library already has** (found with `ilean_decls.py` on the O-ffbsd-b build, public unless noted):

* `AlgebraicGeometry.Scheme.Hom.normalization` of `f : Sp K ⟶ X` with `fromNormalization`,
  `normal_normalization` (normal stalks, any characteristic), `finite_fromNormalization` and
  `smooth_fromNormalization_comp` (**`[CharZero k]` only**: the private `finite_aux` gets separability of the
  algebraic closure of `Frac A` in `K` from characteristic 0), `smooth_of_dim_le_one` (perfect `k`, no `CharZero`),
  `Scheme.Hom.dim_le_of_locallyQuasiFinite` (`Geo/Scheme/Normalize.lean`);
* `OAI.NumberTheory.Transcendence.IntegralLLP.ic_app`: sections of the normalization over `f⁻¹ V` are integrally
  closed in those of `Sp K` (public; `injective_app`, `isField_sections`, `appLE_comp_preimages`, `ft_inv`,
  `comp_pre_appLE` are PRIVATE: rebuild them, about 40 lines);
* `AlgebraicGeometry.IsProjective.of_finite`, `IsProjective.comp` (`Geo/Proj/Projective.lean`);
  `OAI.AlgebraicGeometry.Smooth.smooth_of_regular` (`Smooth/Regular.lean`);
  `OAI.AlgebraicGeometry.FunctionFieldBSD.Line.dim_one` (ℙ¹ over `ZMod p` smooth of relative dimension 1).

**Mathlib at the pin:** `exists_isTranscendenceBasis_and_isSeparable_of_perfectField` (a separating transcendence
basis, `FieldTheory/SeparablyGenerated.lean:312`), `IsIntegralClosure.finite` (separable case),
`FunctionField.ringOfIntegers` with `IsDedekindDomain` under separability, `ValuativeCriterion`, `Scheme.GlueData`.

**Route, in order (each piece a general tool):**

1. **(i) done this run**: `FFCurveFin.finite_of_sep` (`curve/SepFinite.lean`, Mathlib only): an integral `A`-algebra
   with an injective map into a finite separable extension of `Frac A` is module-finite (`A` noetherian, integrally
   closed). This is `finite_aux` without `CharZero`.
2. **(ii)** finiteness of `fromNormalization`. **(ii-a) done this run** (`curve/NormFin.lean`, Mathlib only):
   `FFCurveFin.isFinite_fromNormalization` (finite as soon as, on every affine `U`, the integral closure of `Γ(Y, U)`
   in `Γ(X, f⁻¹ U)` is a finite module; from Mathlib's `fromNormalization_app`, `normalizationObjIso`),
   `finite_integralClosure` (separable case), `finite_integralClosure_of_subsingleton` (empty preimage). **(ii-b) done this run** (`curve/NormGen.lean`): **`FFCurveFin.isFinite_genMap`**: for
   any integral `Y` whose nonempty affine sections are noetherian and integrally closed, `φ : K(Y) → K` finite
   separable and `genMap φ : Spec K ⟶ Y` through the generic point, `(genMap φ).fromNormalization` is finite, any
   characteristic (`app_secIso`: the sections over the preimage are `K`, compatibly with the germ). Done as planned:
   for `f : Spec K ⟶ Y` through the generic point of an integral `Y` whose affine sections are noetherian and
   integrally closed, identify `Γ(Spec K, f⁻¹ U)` (`= Γ(Spec K, ⊤)` for nonempty `U`) with `K` over `Γ(Y, U)` through
   the function field (`Scheme.Hom.germ_stalkMap`, `functionField_isFractionRing_of_isAffineOpen`); for ℙ¹ the
   integral closedness of every affine `Γ` from smoothness (OpenAI's `normal_stalk_of_smooth`, then
   `IsIntegrallyClosed.of_localization_maximal`) is what remains to apply it to ℙ¹: the integral-closedness half is done too (`FFCurveFin.affine_ic`, `isFinite_genMap_of_stalks`: locally noetherian with integrally closed stalks suffices), so **next** is only ℙ¹_k's stalks (from smoothness, OpenAI's `AlgebraicGeometry.ProjectiveLine` API and `normal_stalk_of_smooth`) and the map `Spec K → ℙ¹_k` of a separating `t` as a `genMap` (its `φ : K(ℙ¹) → K` and `K(ℙ¹) ≅ k(t)`). The original plan for (ii): for `f : Sp K ⟶ ℙ¹_k` given by a separating `t`: check
   `IsFinite` on the two standard affine charts of ℙ¹ (`HasAffineProperty.of_openCover`), each `Γ = k[t]` or `k[1/t]`
   noetherian and integrally closed with fraction field `k(t)`, `K/k(t)` finite separable; sections of the
   normalization are integral over the chart ring and inject into `K` (rebuilt `injective_app`, `isField_sections`);
   apply (i). Estimate: one run.
3. **(iii) done this run** (`curve/SmoothIC.lean`, `NormBase.lean`, `NormSmooth.lean`, `BaseP1.lean`): for every
   OpenAI `Base` `B` (ℙ¹ over any finite field: `FFCurveFin.baseP1`) and `φ : K(B) → K` finite separable,
   `FFCurveFin.isFinite_base`, `normSmooth`, `norm_dim` (`dim X = 1`), **`normDim1`**, **`normProjective`**. **Next**
   for (ii)-(iii): the map `Spec K → ℙ¹_k` of a separating `t` as `genMap φ` with `K(ℙ¹_k) ≅ k(t)` (OpenAI's
   `ProjectiveLine` coordinates, `Lands.coord`). The original plan for (iii): `X := normalization`, `π := fromNormalization ≫ ℙ¹ → Spec k`: smooth (`smooth_of_dim_le_one`, dimension
   from `dim_le_of_locallyQuasiFinite` and `dim ℙ¹ = 1`), of relative dimension 1, projective (`IsProjective.of_finite`,
   `IsProjective.comp`). Estimate: under one run.
4. **(iv)** geometric connectedness of `π` from `k` algebraically closed in `K` (A's `hconst`, C's constant field):
   `Γ(X, O) = k` (normal, proper, function field `K`) and the separable closure argument; search OpenAI's library
   (`GeometricallyConnected` users) first. Estimate: one to two runs; the least certain piece.
5. **(v)** `B.K ≃ K` over `k` (the normalization's function field is `K`) and places: OpenAI's `B.V` (closed points)
   ≃ reader C's DVR subrings of `K` / reader A's normalized valuations (every DVR of `K` containing `k` is the local
   ring of exactly one closed point: properness by the valuative criterion, and the stalks are DVRs). Estimate: two
   runs.
6. **(vi)** transport of each reader's abelian varieties, Galois groups, Tate data and local factors along `K ≃ B.K`,
   then the same assembly as reader B (`FFBSDLocalB`, `FFBSDEulerB`). Reader C's rank claim takes the Euler product's
   convergence as a HYPOTHESIS (`EulerOK`), so it needs no Weil bound; reader A's asserts it (`IsRatContinuation`),
   the same background conjunct as reader B's. Estimate: several runs, reusing reader B's tools.

**Alternative route, not taken:** constructing the curve by gluing `Spec` of the integral closures of `k[t]` and
`k[1/t]` (Mathlib's `FunctionField.ringOfIntegers`, `Scheme.GlueData`) and proving properness by the valuative
criterion: more pieces than the normalization, whose normality, map to ℙ¹ and LLP OpenAI's library already provides.

**Status, run 2026-12-24T1427Z (appended):** (a) done (`runs/2026-12-24T1427Z/O/ffbsd/curve/SepT.lean`, `P1FF.lean`,
`P1Const.lean`: `FFCurveFin.exists_sepT`, `ffEquiv`, `phiT_finite_sep`, `genMap_phiT_π`); (iv) done
(`ConstAlg.lean`, `GeomConn.lean`: `isDomain_tensor`, `geomConn`, about 25 minutes, not one to two runs); (v) half done
(`NormFF.lean`: `normFFEquiv`, the function field is `K`); assembled (`Model.lean`: **`modelBase`**, `modelK`,
`exists_modelBase`; `ModelConst.lean`: `modelK_const`, constants to constants). Open: (v) places (OpenAI's `B.V`
against the readers' places along `modelK`) and (vi).

**Status, run 2026-12-24T1627Z (appended):** (v) done: the places (`runs/2026-12-24T1627Z/O/ffbsd/places/`:
`FFCurveFin.placeEquiv`, `modelPlaces`, about an hour, not two runs); reader A's curve (`FFBSDCurveA.nonempty_smoothCurve`);
(vi) started: every `Base` is reader B's `CurveData` (`FFBSDCurveA.curveData`, `complA`) and reader A's global objects
move along `modelK` (`trans/TransA.lean`); the rest of (vi) for reader A's Ш is sized in
`runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`.
