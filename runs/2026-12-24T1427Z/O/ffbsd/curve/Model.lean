import Closure.FFCurveNormSmooth
import Closure.FFCurveP1FF
import Closure.FFCurveP1Const

/-!
# Every global function field has a smooth projective model of relative dimension 1 over its base field
(general tool)

Run 2026-12-24T1427Z, steps (a)-(iii) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`)
put together: for a finite field `k` and a finite extension `K` of `k(X)` (Mathlib's `FunctionField k K`), the
normalization of OpenAI's `ℙ¹_k` in `K` along `phiT` (a separating transcendental `t`, `FFCurveFin.exists_sepT`) is a
projective scheme over `k`, smooth of relative dimension 1. Geometric connectedness over the constant field and the
identification of its function field with `K` are the next pieces ((iv), (v)).
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD IntermediateField

variable {k : Type} [Field k] [Finite k] {K : Type} [Field K] [Algebra k K]

/-- **The model along a separating transcendental `t`:** projective and smooth of relative dimension 1 over `k`. -/
theorem model_of_sepT (t : K) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] :
    SmoothOfRelativeDimension 1 (πX (baseP1 k) (phiT t ht)) ∧ IsProjective (πX (baseP1 k) (phiT t ht)) := by
  let _ := (phiT t ht).hom.toAlgebra
  obtain ⟨_, _⟩ := phiT_finite_sep t ht
  exact ⟨normDim1 (baseP1 k) (phiT t ht) rfl, normProjective (baseP1 k) (phiT t ht) rfl⟩

/-- **Every global function field `K` over a finite field `k` has a projective model over `k`, smooth of relative
dimension 1**: the normalization of `ℙ¹_k` in `K` along some `φ : K(ℙ¹_k) → K` making `K` finite separable, with
`Spec K → ℙ¹_k` a `k`-morphism. -/
theorem exists_model [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K] :
    ∃ φ : (baseP1 k).X.functionField ⟶ CommRingCat.of K,
      (letI := φ.hom.toAlgebra;
        FiniteDimensional (baseP1 k).X.functionField K ∧ Algebra.IsSeparable (baseP1 k).X.functionField K) ∧
      genMap φ ≫ (baseP1 k).π = Sp.map (algebraMap k K) ∧
      SmoothOfRelativeDimension 1 (πX (baseP1 k) φ) ∧ IsProjective (πX (baseP1 k) φ) := by
  obtain ⟨t, ht, h1, h2⟩ := exists_sepT k K
  exact ⟨phiT t ht, phiT_finite_sep t ht, genMap_phiT_π t ht, model_of_sepT t ht⟩

end FFCurveFin
