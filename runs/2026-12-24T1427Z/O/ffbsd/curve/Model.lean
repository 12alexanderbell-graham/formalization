import Closure.FFCurveNormSmooth
import Closure.FFCurveP1FF
import Closure.FFCurveP1Const
import Closure.FFCurveGeomConn
import Closure.FFCurveNormFF

/-!
# Every global function field has a smooth projective model of relative dimension 1 over its base field
(general tool)

Run 2026-12-24T1427Z, steps (a)-(iii) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`)
put together: for a finite field `k` and a finite extension `K` of `k(X)` (Mathlib's `FunctionField k K`), the
normalization of OpenAI's `ℙ¹_k` in `K` along `phiT` (a separating transcendental `t`, `FFCurveFin.exists_sepT`) is a
projective scheme over `k`, smooth of relative dimension 1, and (when `k` is algebraically closed in `K`, reader A's
`hconst`) geometrically connected over `k`: **`modelBase`**, an OpenAI `Base` with constant field `k`. The
identification of its function field with `K` is the next piece ((v)).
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

open scoped TensorProduct in
/-- **A global function field `K` with constant field `k` (finite, algebraically closed in `K`) as an OpenAI `Base`**:
the normalization of `ℙ¹_k` in `K` along a separating transcendental `t`. -/
noncomputable def modelBase (t : K) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range) : Base :=
  letI := (phiT t ht).hom.toAlgebra
  haveI := (phiT_finite_sep t ht).1
  haveI := (phiT_finite_sep t ht).2
  haveI : IsDomain (K ⊗[k] AlgebraicClosure k) :=
    haveI := isDomain_tensor hconst (AlgebraicClosure k)
    (Algebra.TensorProduct.comm k K (AlgebraicClosure k)).toMulEquiv.isDomain
  haveI := normProjective (baseP1 k) (phiT t ht) rfl
  haveI := normDim1 (baseP1 k) (phiT t ht) rfl
  haveI := geomConn (baseP1 k) (phiT t ht) rfl (genMap_phiT_π t ht) inferInstance
  { k := k
    p := ringChar k
    char := ringChar.charP k
    X := (genMap (phiT t ht)).normalization
    π := πX (baseP1 k) (phiT t ht) }

theorem modelBase_X (t : K) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
    (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range) :
    (modelBase t ht hconst).X = (genMap (phiT t ht)).normalization := rfl

/-- **Every global function field over a finite field `k`, with `k` algebraically closed in it, is modelled by an
OpenAI `Base` over `k`**: some separating `t` exists (`exists_sepT`), and `modelBase` along it has structure map the
normalization's map to `Spec k`. -/
theorem exists_modelBase [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
    (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range) :
    ∃ (t : K) (ht : Transcendental k t) (_ : FiniteDimensional k⟮t⟯ K) (_ : Algebra.IsSeparable k⟮t⟯ K),
      (modelBase t ht hconst).X = (genMap (phiT t ht)).normalization := by
  obtain ⟨t, ht, h1, h2⟩ := exists_sepT k K
  exact ⟨t, ht, h1, h2, rfl⟩

/-- **The function field of `modelBase` is `K`** (`normFFEquiv` over OpenAI's chart 0 of `ℙ¹_k`). -/
noncomputable def modelK (t : K) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
    (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range) :
    (modelBase t ht hconst).X.functionField ≃+* K :=
  letI := (phiT t ht).hom.toAlgebra
  haveI := (phiT_finite_sep t ht).1
  haveI := (phiT_finite_sep t ht).2
  haveI : Nonempty ((genMap (phiT t ht)).fromNormalization ⁻¹ᵁ U0 k) := by
    obtain ⟨y⟩ := U0_nonempty k
    obtain ⟨x, hx⟩ := from_surjective (baseP1 k) (phiT t ht) rfl y.1
    exact ⟨⟨x, show (genMap (phiT t ht)).fromNormalization x ∈ U0 k from hx ▸ y.2⟩⟩
  normFFEquiv (phiT t ht) rfl (U0 k) (U0_affine k) ⟨_, (Classical.choice (U0_nonempty k)).2⟩

end FFCurveFin
