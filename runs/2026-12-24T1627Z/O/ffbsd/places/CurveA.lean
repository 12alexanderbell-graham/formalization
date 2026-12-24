import Readings.FFBSDA
import Closure.FFCurveModelPlaces

/-!
# Reader A's curve `C` of a global function field exists (FunctionFieldBSD, row O176)

Run 2026-12-24T1627Z, piece (v)(a) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`): for
every global function field `K` over a finite field `Fq` with `Fq` algebraically closed in `K` (reader A's
hypotheses), reader A's `SmoothCurve Fq K` (an integral scheme, proper and smooth over `Fq`, with function field `K`
compatibly with the constants) is inhabited, at universe 0: `modelBase` with `modelK` and `modelK_const`.
So reader A's leading-term claim, which quantifies over `Cc : SmoothCurve Fq K`, does not hold vacuously for want of
a curve. Reader A's places are the closed points of this curve: `FFCurveFin.modelPlaces`.
-/

namespace FFBSDCurveA

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD FFCurveFin IntermediateField

/-- The model as reader A's curve, along a separating transcendental `t`. -/
noncomputable def curveOf {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] (t : K)
    (ht : Transcendental Fq t) [FiniteDimensional Fq⟮t⟯ K] [Algebra.IsSeparable Fq⟮t⟯ K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range) : ReaderFFBSDA.SmoothCurve Fq K where
  C := (modelBase t ht hconst).X
  str := (modelBase t ht hconst).π
  integral := base_isIntegral _
  proper := inferInstanceAs (IsProper (modelBase t ht hconst).π)
  smooth := inferInstanceAs (Smooth (modelBase t ht hconst).π)
  ff := modelK t ht hconst
  compat c := modelK_const t ht hconst c

/-- **Reader A's `SmoothCurve Fq K` is inhabited for every `K` satisfying reader A's hypotheses.** -/
theorem nonempty_smoothCurve (Fq K : Type) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range) :
    Nonempty (ReaderFFBSDA.SmoothCurve Fq K) := by
  obtain ⟨t, ht, h1, h2⟩ := exists_sepT Fq K
  exact ⟨curveOf t ht hconst⟩

/-- **Reader A's places of `K` are the closed points of the curve `curveOf`.** -/
noncomputable def placesA {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] (t : K)
    (ht : Transcendental Fq t) [FiniteDimensional Fq⟮t⟯ K] [Algebra.IsSeparable Fq⟮t⟯ K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range) :
    ReaderFFBSDA.Place K ≃ (modelBase t ht hconst).V :=
  modelPlaces t ht hconst

end FFBSDCurveA
