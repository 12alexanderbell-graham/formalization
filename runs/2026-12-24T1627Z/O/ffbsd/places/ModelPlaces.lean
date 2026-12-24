import Closure.FFCurvePlaces
import Closure.FFCurveModelConst

/-!
# The places of a global function field are the closed points of its model (general tool)

Run 2026-12-24T1627Z, places half of piece (v) of the curve-model route
(`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`): for a global function field `K` with constant field `k`
(reader A's hypotheses) and the model `modelBase` of run 1427Z, **`modelPlaces`** identifies the surjective
valuations `K → ℤᵐ⁰` (reader A's `Place K`) with OpenAI's closed points `(modelBase …).V`, along `modelK`:
the valuation of the closed point, read in `K`, is the place (**`modelPlaces_vval`**).
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD IntermediateField
open scoped WithZero

variable {k : Type} [Field k] [Finite k] {K : Type} [Field K] [Algebra k K]

/-- `modelK` as a ring isomorphism from OpenAI's `B.K`. -/
noncomputable abbrev modelKB (t : K) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range) :
    (modelBase t ht hconst).K ≃+* K :=
  modelK t ht hconst

/-- **The places of `K` are the closed points of `modelBase`.** -/
noncomputable def modelPlaces (t : K) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range) :
    {w : Valuation K ℤᵐ⁰ // Function.Surjective w} ≃ (modelBase t ht hconst).V :=
  (placesTransport (modelKB t ht hconst)).trans (placeEquiv (modelBase t ht hconst)).symm

/-- **The valuation of the closed point `modelPlaces w`, read in `K` through `modelK`, is `w`.** -/
theorem modelPlaces_vval (t : K) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range)
    (w : {w : Valuation K ℤᵐ⁰ // Function.Surjective w}) (a : K) :
    vval (modelBase t ht hconst) (modelPlaces t ht hconst w) ((modelKB t ht hconst).symm a) = w.1 a := by
  have h : placeEquiv (modelBase t ht hconst) (modelPlaces t ht hconst w) =
      placesTransport (modelKB t ht hconst) w :=
    (placeEquiv (modelBase t ht hconst)).apply_symm_apply _
  rw [← placeEquiv_apply, h, placesTransport_apply, RingEquiv.apply_symm_apply]

/-- The integers of `w` are the image of the stalk at `modelPlaces w`, read in `K`. -/
theorem modelPlaces_le_one_iff (t : K) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range)
    (w : {w : Valuation K ℤᵐ⁰ // Function.Surjective w}) (a : K) :
    w.1 a ≤ 1 ↔ ∃ b : (modelPlaces t ht hconst w).O,
      modelKB t ht hconst (algebraMap (modelPlaces t ht hconst w).O (modelBase t ht hconst).K b) = a := by
  rw [← modelPlaces_vval t ht hconst w a, vval_le_one_iff]
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, by rw [hb, RingEquiv.apply_symm_apply]⟩
  · rintro ⟨b, hb⟩; exact ⟨b, by rw [← hb, RingEquiv.symm_apply_apply]⟩

end FFCurveFin
