import Mathlib

/-!
# Absolute values on `ℚ̄` over `|·|_p` come from embeddings into `PadicAlgCl p`

Proof: complete `ℚ̄` at `v` (a complete normed field `C`); the `p`-adic numbers embed isometrically
into `C` (extension by continuity of `ℚ → C`, using that `v` restricts to `|·|_p` on `ℚ`); the
algebraic closure `F` of `ℚ_p` in `C` contains the image of `ℚ̄`; `F` embeds over `ℚ_p` into the
algebraically closed field `PadicAlgCl p`; on `F` both the norm of `C` and the pulled back norm of
`PadicAlgCl p` are absolute values extending `‖·‖` on the complete field `ℚ_p`, hence both equal
the spectral norm (`spectralNorm_unique_field_norm_ext`).
-/

namespace TargetO.CurveAbvEmbed

noncomputable section

open UniformSpace

/-- Two absolute values on an algebraic extension of `ℚ_p` extending the `p`-adic norm agree. -/
lemma abv_unique (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra ℚ_[p] F]
    [Algebra.IsAlgebraic ℚ_[p] F] (a b : AbsoluteValue F ℝ)
    (ha : ∀ x : ℚ_[p], a (algebraMap ℚ_[p] F x) = ‖x‖)
    (hb : ∀ x : ℚ_[p], b (algebraMap ℚ_[p] F x) = ‖x‖) (x : F) : a x = b x := by
  rw [spectralNorm_unique_field_norm_ext ha, spectralNorm_unique_field_norm_ext hb]

theorem abv_eq_norm_embedding (p : ℕ) [Fact p.Prime] (v : AbsoluteValue (algebraicClosure ℚ ℂ) ℝ)
    (hv : ∀ q : ℚ, v (q : algebraicClosure ℚ ℂ) = (padicNorm p q : ℝ)) :
    ∃ ι : algebraicClosure ℚ ℂ →+* PadicAlgCl p, ∀ y, ‖ι y‖ = v y := by
  let ν : AbsoluteValue ℚ ℝ := Rat.AbsoluteValue.padic p
  let C := v.Completion
  -- the embedding of `ℚ̄` into its completion
  let e : (algebraicClosure ℚ ℂ) →+* C := (Completion.coeRingHom : WithAbs v →+* C).comp (WithAbs.equiv v).symm.toRingHom
  have he : ∀ y, ‖e y‖ = v y := fun y => by
    change ‖(((WithAbs.equiv v).symm y : WithAbs v) : C)‖ = v y
    rw [Completion.norm_coe]
    rfl
  have : CharZero C := (RingHom.charZero_iff e.injective).mp inferInstance
  -- `ℚ` with the `p`-adic absolute value, mapped to `ℚ_p` and to `C`
  let i : WithAbs ν →+* ℚ_[p] := (Rat.castHom ℚ_[p]).comp (WithAbs.equiv ν).toRingHom
  let f : WithAbs ν →+* C :=
    e.comp ((Rat.castHom (algebraicClosure ℚ ℂ)).comp (WithAbs.equiv ν).toRingHom)
  have hi : ∀ q, ‖i q‖ = ‖q‖ := fun q => by
    simp only [i, RingHom.comp_apply, eq_ratCast, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [Padic.eq_padicNorm]
    rfl
  have hf : ∀ q, ‖f q‖ = ‖q‖ := fun q => by
    have : f q = e ((WithAbs.equiv ν q : ℚ) : (algebraicClosure ℚ ℂ)) := rfl
    rw [this, he, hv]
    rfl
  have ui : IsUniformInducing i := (AddMonoidHomClass.isometry_of_norm i hi).isUniformInducing
  have uf : UniformContinuous f := (AddMonoidHomClass.isometry_of_norm f hf).uniformContinuous
  have dr : DenseRange i := by
    have : Set.range i = Set.range ((↑) : ℚ → ℚ_[p]) := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨q, rfl⟩; exact ⟨(WithAbs.equiv ν).symm q, by simp [i]⟩
    simpa [DenseRange, this] using Padic.denseRange_ratCast p
  let j : ℚ_[p] →+* C := IsDenseInducing.extendRingHom ui dr uf
  have hjc : Continuous j := (uniformContinuous_uniformly_extend ui dr uf).continuous
  have hj : ∀ x, ‖j x‖ = ‖x‖ := by
    intro x
    refine DenseRange.induction_on dr x (isClosed_eq (continuous_norm.comp hjc) continuous_norm) ?_
    intro q
    have : j (i q) = f q := IsDenseInducing.extend_eq (ui.isDenseInducing dr) uf.continuous q
    rw [this, hf, hi]
  let _ : Algebra ℚ_[p] C := j.toAlgebra
  let F := algebraicClosure ℚ_[p] C
  have hmem : ∀ y, e y ∈ F := fun y => by
    rw [mem_algebraicClosure_iff]
    obtain ⟨P, hP0, hP⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y
    refine ⟨P.map (algebraMap ℚ ℚ_[p]), (Polynomial.map_ne_zero_iff
      (algebraMap ℚ ℚ_[p]).injective).mpr hP0, ?_⟩
    have hcomp : (algebraMap ℚ_[p] C).comp (algebraMap ℚ ℚ_[p]) =
        e.comp (algebraMap ℚ (algebraicClosure ℚ ℂ)) := RingHom.ext_rat _ _
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hP, map_zero]
  have : Module.IsTorsionFree ℚ_[p] F := DivisionSemiring.to_moduleIsTorsionFree
  let τ : F →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  let ι : (algebraicClosure ℚ ℂ) →+* PadicAlgCl p := τ.toRingHom.comp (e.codRestrict F hmem)
  refine ⟨ι, fun y => ?_⟩
  let a : AbsoluteValue F ℝ :=
    (NormedField.toAbsoluteValue (PadicAlgCl p)).comp τ.toRingHom.injective
  let b : AbsoluteValue F ℝ :=
    (NormedField.toAbsoluteValue C).comp (algebraMap F C).injective
  have hab := abv_unique p a b (fun x => by
      simp only [a, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.commutes]
      exact PadicAlgCl.norm_extends p x)
    (fun x => by
      simp only [b, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply]
      rw [← IsScalarTower.algebraMap_apply]
      exact hj x)
    (e.codRestrict F hmem y)
  simpa [a, b, ι, he] using hab

#print axioms abv_eq_norm_embedding

end

end TargetO.CurveAbvEmbed
