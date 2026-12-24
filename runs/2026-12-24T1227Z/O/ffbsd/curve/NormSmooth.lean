import Closure.FFCurveNormBase
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension
import Closure.FFBSDCurveBase

/-!
# The normalization of an OpenAI base curve in a finite separable extension: a smooth projective curve (general tool)

Run 2026-12-24T1227Z, piece (iii) of `../CURVE_ROUTE.md`: for `B : Base` and `φ : K(B) → K` finite
separable, `X := (genMap φ).normalization` with `πX := fromNormalization ≫ B.π : X ⟶ Spec B.k` is

* `normSmooth`: smooth (OpenAI's public `Scheme.Hom.smooth_of_dim_le_one`, no `CharZero`: `B.k` is finite, hence
  perfect; the dimension bound from `dim_le_of_locallyQuasiFinite` and OpenAI's `Base.dim`; normal stalks from OpenAI's
  public `Scheme.Hom.normal_normalization`, any characteristic);
* `normProper`: proper (finite, then `B.π` proper); `from_surjective`, **`norm_dim`** (`dim X = 1`),
  **`normDim1`** (smooth of relative dimension 1, OpenAI's `rdim_eq_dim`), **`normProjective`** (OpenAI's
  `GoodCurve.quasiProjective` and run 0427Z's `FFBSDCurve.isProjective_of_isProper_of_isQuasiProjective`);
* `norm_dim_le`: `dim X ≤ 1`.

Open (next): geometric connectedness of `πX` when `B.k` is algebraically closed in `K`, and the function field of `X`.
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD

variable (B : Base) {K : Type} [Field K] (φ : B.X.functionField ⟶ CommRingCat.of K)
  [Algebra B.X.functionField K] (hφ : algebraMap B.X.functionField K = φ.hom)
  [FiniteDimensional B.X.functionField K] [Algebra.IsSeparable B.X.functionField K]

/-- The structure map of the normalization to `Spec k`. -/
noncomputable abbrev πX : (genMap φ).normalization ⟶ Sp B.k := (genMap φ).fromNormalization ≫ B.π

include hφ in
theorem norm_dim_le : topologicalKrullDim (genMap φ).normalization ≤ 1 := by
  have := isFinite_base B φ hφ
  exact (genMap φ).fromNormalization.dim_le_of_locallyQuasiFinite.trans (Base.dim B).le

include hφ in
theorem normSmooth : Smooth (πX B φ) := by
  have := isFinite_base B φ hφ
  exact Scheme.Hom.smooth_of_dim_le_one (πX B φ) (norm_dim_le B φ hφ) (genMap φ).normal_normalization

include hφ in
theorem normProper : IsProper (πX B φ) := by
  have := isFinite_base B φ hφ
  infer_instance

omit [Algebra B.X.functionField K] [FiniteDimensional B.X.functionField K]
  [Algebra.IsSeparable B.X.functionField K] in
/-- `genMap φ` sends the point of `Spec K` to the generic point. -/
theorem genMap_apply (z : Spec (CommRingCat.of K)) : genMap φ z = genericPoint B.X := by
  show B.X.fromSpecStalk (genericPoint B.X) (Spec.map φ z) = _
  have h1 : (Spec.map φ z).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  have h2 : (IsLocalRing.closedPoint B.X.functionField).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  have e : Spec.map φ z = IsLocalRing.closedPoint B.X.functionField :=
    PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm)
  rw [e, Scheme.fromSpecStalk_closedPoint]

include hφ in
/-- `fromNormalization` is surjective (closed, with the generic point in its image). -/
theorem from_surjective : Function.Surjective (genMap φ).fromNormalization := by
  have := isFinite_base B φ hφ
  have hc : IsClosed (Set.range (genMap φ).fromNormalization) :=
    (genMap φ).fromNormalization.isClosedMap.isClosed_range
  have hη : genericPoint B.X ∈ Set.range (genMap φ).fromNormalization := by
    let z : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
    refine ⟨(genMap φ).toNormalization z, ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization, genMap_apply]
  intro y
  exact (genericPoint_specializes y).mem_closed hc hη

include hφ in
/-- **`dim X = 1`.** -/
theorem norm_dim : topologicalKrullDim (genMap φ).normalization = 1 := by
  refine le_antisymm (norm_dim_le B φ hφ) ?_
  rw [Scheme.topologicalKrullDim_eq, Order.one_le_krullDim_iff]
  have hB : 1 ≤ Order.krullDim B.X := by rw [← Scheme.topologicalKrullDim_eq, Base.dim B]
  obtain ⟨a, b, hab⟩ := Order.one_le_krullDim_iff.mp hB
  obtain ⟨a', rfl⟩ := from_surjective B φ hφ a
  obtain ⟨b', rfl⟩ := from_surjective B φ hφ b
  have hne : a' ≠ b' := fun h => hab.ne (by rw [h])
  have key : ∀ y : (genMap φ).normalization, y ≠ genericPoint (genMap φ).normalization →
      y < genericPoint (genMap φ).normalization := fun y hy =>
    lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (genericPoint_specializes y))
      (fun h => hy ((Scheme.le_iff_specializes.mp h).antisymm (genericPoint_specializes y)).eq)
  by_cases ha : a' = genericPoint (genMap φ).normalization
  · exact ⟨b', _, key b' (fun h => hne (ha.trans h.symm))⟩
  · exact ⟨a', _, key a' ha⟩

include hφ in
/-- **Smooth of relative dimension 1.** -/
theorem normDim1 : SmoothOfRelativeDimension 1 (πX B φ) := by
  have := normSmooth B φ hφ
  refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨this, fun x => ?_⟩
  have h := (πX B φ).rdim_eq_dim x
  rw [norm_dim B φ hφ] at h
  exact_mod_cast h

include hφ in
/-- **Projective** (OpenAI's `GoodCurve.quasiProjective`, then run 0427Z's
`FFBSDCurve.isProjective_of_isProper_of_isQuasiProjective`). -/
theorem normProjective : IsProjective (πX B φ) := by
  have := normProper B φ hφ
  have := normDim1 B φ hφ
  have : IsQuasiProjective (πX B φ) :=
    OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.quasiProjective (πX B φ)
  exact FFBSDCurve.isProjective_of_isProper_of_isQuasiProjective (πX B φ)

end FFCurveFin
