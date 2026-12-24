import Closure.FFCurveBaseP1
import Closure.FFCurveSepT

/-!
# The function field of `ℙ¹_k`, and a global function field as a finite separable extension of it (general tool)

Run 2026-12-24T1427Z, step (a) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`).
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD IntermediateField Polynomial

theorem base_isIntegral (B : Base) : IsIntegral B.X := inferInstance

variable (k : Type) [Field k] [Finite k]

instance : IsIntegral (baseP1 k).X := base_isIntegral (baseP1 k)

/-- The affine chart `𝔸¹_k → ℙ¹_k` (OpenAI's `ProjectiveLine.ofAffine`, chart 0). -/
noncomputable abbrev iA : 𝔸(Unit; Sp k) ⟶ (baseP1 k).X := ProjectiveLine.ofAffine (Sp k) 0

/-- Its image, an affine open of `ℙ¹_k`. -/
noncomputable abbrev U0 : (baseP1 k).X.Opens := (iA k) ''ᵁ ⊤

theorem U0_affine : IsAffineOpen (U0 k) := (isAffineOpen_top _).image_of_isOpenImmersion (iA k)

instance U0_nonempty : Nonempty (U0 k) := by
  obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of (MvPolynomial Unit Γ(Sp k, ⊤)))) := inferInstance
  exact ⟨⟨iA k ((AffineSpace.isoOfIsAffine Unit (Sp k)).inv x), _, trivial, rfl⟩⟩

/-- `Γ(ℙ¹_k, U0) ≃ k[X]`. -/
noncomputable def gammaEquiv : Γ((baseP1 k).X, U0 k) ≃+* k[X] :=
  (((iA k).appIso ⊤).commRingCatIsoToRingEquiv.trans
    (Scheme.Γ.mapIso (AffineSpace.isoOfIsAffine Unit (Sp k)).op).symm.commRingCatIsoToRingEquiv).trans
    (((Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.trans
      (MvPolynomial.mapEquiv Unit (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv)).trans
      (MvPolynomial.uniqueAlgEquiv k Unit).toRingEquiv)

/-- **The function field of `ℙ¹_k` is `k(X)`.** -/
noncomputable def ffEquiv : (baseP1 k).X.functionField ≃+* RatFunc k :=
  haveI := functionField_isFractionRing_of_isAffineOpen _ (U0 k) (U0_affine k)
  IsFractionRing.ringEquivOfRingEquiv (gammaEquiv k)

variable {k} {K : Type} [Field K] [Algebra k K] (t : K) (ht : Transcendental k t)

/-- `K(ℙ¹_k) ≃ k(X) ≃ k(t)`. -/
noncomputable def ffT : (baseP1 k).X.functionField ≃+* k⟮t⟯ :=
  (ffEquiv k).trans (RatFunc.algEquivOfTranscendental t ht).toRingEquiv

/-- `K(ℙ¹_k) → K`, sending the coordinate to `t`. -/
noncomputable def phiT : (baseP1 k).X.functionField ⟶ CommRingCat.of K :=
  CommRingCat.ofHom ((algebraMap k⟮t⟯ K).comp (ffT t ht).toRingHom)

/-- **`K` is finite and separable over `K(ℙ¹_k)` along `phiT`** when it is over `k(t)`. -/
theorem phiT_finite_sep [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K] :
    letI := (phiT t ht).hom.toAlgebra
    FiniteDimensional (baseP1 k).X.functionField K ∧ Algebra.IsSeparable (baseP1 k).X.functionField K := by
  let _ := (phiT t ht).hom.toAlgebra
  have he : (algebraMap (baseP1 k).X.functionField K).comp ((ffT t ht).symm : k⟮t⟯ →+* _) =
      ((RingEquiv.refl K) : K →+* K).comp (algebraMap k⟮t⟯ K) := by
    ext x
    show (algebraMap k⟮t⟯ K) ((ffT t ht) ((ffT t ht).symm x)) = algebraMap k⟮t⟯ K x
    rw [RingEquiv.apply_symm_apply]
  exact ⟨Module.Finite.of_equiv_equiv (ffT t ht).symm (RingEquiv.refl K) he,
    Algebra.IsSeparable.of_equiv_equiv (ffT t ht).symm (RingEquiv.refl K) he⟩

/-- **A global function field over a finite field `k` is a finite separable extension of `K(ℙ¹_k)`.** -/
theorem exists_phi [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K] :
    ∃ φ : (baseP1 k).X.functionField ⟶ CommRingCat.of K,
      letI := φ.hom.toAlgebra
      FiniteDimensional (baseP1 k).X.functionField K ∧ Algebra.IsSeparable (baseP1 k).X.functionField K := by
  obtain ⟨t, ht, h1, h2⟩ := exists_sepT k K
  exact ⟨phiT t ht, phiT_finite_sep t ht⟩

end FFCurveFin
