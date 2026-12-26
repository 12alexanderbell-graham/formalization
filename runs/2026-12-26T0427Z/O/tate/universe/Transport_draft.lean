import Closure.UnivTateBAssembly

/-!
# DRAFT, NOT COMPILED (run 2026-12-26T0427Z): the last step of reader B's universe route

Moved out of `Assembly.lean`: as written here, `integral_transport` was killed for memory (8 GB) in the KERNEL
(`bisect/V3.lean` markers: every declaration of `Assembly.lean` passed, then this one was killed; `bisect/T3.lean`:
the bare identification `Set.range (ReaderTateB.clZ f K ℓ hℓ) = … → Set.range (TateClaimTransport.clZ
(ReaderTateB.cl f K ℓ hℓ)) = …` by `h₀`, over variables, passes with `debug.skipKernelTC` and is killed without).
Next step: prove the transport directly in reader B's terms (copy `TateClaimTransport.integral_iff`'s proof with
`ReaderTateB.clZ`/`clQ` unfolded by `simp only [ReaderTateB.clZ, LinearMap.liftBaseChange_tmul]`, so that no
definitional check between the two modules' elaborations is left to the kernel), or find the differing instance
(print both with `pp.explicit` and diff).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv Abelian

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivTateBAssembly

noncomputable section

variable {k₀ : Type} [Field k₀] {k : Type u} [Field k] (c : k₀ ≃+* k)
  {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (eX : schemeLift.{u, 0}.obj X₀ ≅ X)
  (h : schemeLift.{u, 0}.map f₀ = eX.hom ≫ f ≫ (specLiftIso.{u, 0} c).hom)
  (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

/-! ## The two claims move from universe 0 to universe `u` -/

/-- **Reader B's two claims move along `(Φ, Ψ, β)`, over variable surfaces and fields**
(`TateClaimTransport.integral_iff`, `rational_iff` in reader B's own terms). Stated over variables because the same
step written at `AlgebraicClosure k₀` and `xbarIso` (`integral_lift` below, as first written) was killed for memory
(8 GB): the identification of reader B's `clZ`, `clQ` with the general ones is a definitional check across modules. -/
theorem integral_transport {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (h₀ : Set.range (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀) = {a | ∀ τ : K₀ ≃ₐ[k₀] K₀, ReaderTateB.gal f₀ K₀ ℓ τ a = a}) :
    Set.range (ReaderTateB.clZ f K ℓ hℓ) = {a | ∀ σ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ σ a = a} :=
  (TateClaimTransport.integral_iff (R := ℤ_[ℓ]) (g := fun τ => ReaderTateB.gal f₀ K₀ ℓ τ)
    (g' := fun σ => ReaderTateB.gal f K ℓ σ) Φ Ψ β hcl hg).1 h₀

theorem rational_transport {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (h₀ : Set.range (ReaderTateB.clQ f₀ K₀ ℓ hℓ₀) =
      {v | ∀ τ : K₀ ≃ₐ[k₀] K₀, (ReaderTateB.gal f₀ K₀ ℓ τ).baseChange ℚ_[ℓ] v = v}) :
    Set.range (ReaderTateB.clQ f K ℓ hℓ) =
      {v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v} :=
  (TateClaimTransport.rational_iff (R := ℤ_[ℓ]) (S := ℚ_[ℓ]) (g := fun τ => ReaderTateB.gal f₀ K₀ ℓ τ)
    (g' := fun σ => ReaderTateB.gal f K ℓ σ) Φ Ψ β hcl hg).1 h₀

include c f₀ f eX h K in
/-- `psi_gal` in the form the transport takes (`β = autE⁻¹`). -/
theorem psi_gal' (τ : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀)
    (a : ReaderTateB.Tl (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ) :
    psi c f₀ f eX h K ℓ (ReaderTateB.gal f₀ (AlgebraicClosure k₀) ℓ τ a) =
      ReaderTateB.gal f K ℓ ((UnivAlgClosureLower.autE c K).symm.toEquiv τ) (psi c f₀ f eX h K ℓ a) := by
  have := psi_gal c f₀ f eX h K ℓ ((UnivAlgClosureLower.autE c K).symm τ) a
  rw [show UnivAlgClosureLower.autLow c K ((UnivAlgClosureLower.autE c K).symm τ) = τ from
    (UnivAlgClosureLower.autE c K).apply_symm_apply τ] at this
  exact this

include eX h in
/-- **Reader B's integral claim at `(k₀, X₀, f₀, k₀̄)` gives it at `(k, X, f, K)`.** -/
theorem integral_lift
    (h₀ : Set.range (ReaderTateB.clZ f₀ (AlgebraicClosure k₀) ℓ (hℓ₀ c ℓ hℓ)) =
      {a | ∀ τ : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀, ReaderTateB.gal f₀ (AlgebraicClosure k₀) ℓ τ a = a}) :
    Set.range (ReaderTateB.clZ f K ℓ hℓ) = {a | ∀ σ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ σ a = a} :=
  integral_transport f₀ (AlgebraicClosure k₀) f K ℓ (hℓ₀ c ℓ hℓ) hℓ (phi eX) (psi c f₀ f eX h K ℓ)
    (UnivAlgClosureLower.autE c K).symm.toEquiv (psi_cl c f₀ f eX h K ℓ hℓ) (psi_gal' c f₀ f eX h K ℓ) h₀

include eX h in
/-- **Reader B's rational claim at `(k₀, X₀, f₀, k₀̄)` gives it at `(k, X, f, K)`.** -/
theorem rational_lift
    (h₀ : Set.range (ReaderTateB.clQ f₀ (AlgebraicClosure k₀) ℓ (hℓ₀ c ℓ hℓ)) =
      {v | ∀ τ : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀,
        (ReaderTateB.gal f₀ (AlgebraicClosure k₀) ℓ τ).baseChange ℚ_[ℓ] v = v}) :
    Set.range (ReaderTateB.clQ f K ℓ hℓ) =
      {v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v} :=
  rational_transport f₀ (AlgebraicClosure k₀) f K ℓ (hℓ₀ c ℓ hℓ) hℓ (phi eX) (psi c f₀ f eX h K ℓ)
    (UnivAlgClosureLower.autE c K).symm.toEquiv (psi_cl c f₀ f eX h K ℓ hℓ) (psi_gal' c f₀ f eX h K ℓ) h₀

end

end UnivTateBAssembly
