import Closure.UnivTateBAssembly
import Closure.UnivTateBTransport

/-!
# O176 TateDivisorsSurface, reader B: the two claims at `(k₀, X₀, f₀, k₀̄)` give them at `(k, X, f, K)`
(run 2026-12-26T0827Z; drafted by run 2026-12-26T0427Z as `Transport_draft.lean`)

`integral_lift`, `rational_lift` apply `UnivTateBTransport.integral_transport`, `rational_transport` (over variable
surfaces and fields) to run 0427Z's identifications `UnivTateBAssembly.phi` (on `Pic`), `psi` (on `Tl`), `psi_cl`,
and `psi_gal'` (`psi_gal` with `β = autE⁻¹`). Instantiation only: no statement about two reader-B objects is proved
here except by applying a theorem proved over variables.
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
  UnivTateBTransport.integral_transport f₀ (AlgebraicClosure k₀) f K ℓ (hℓ₀ c ℓ hℓ) hℓ (phi eX) (psi c f₀ f eX h K ℓ)
    (UnivAlgClosureLower.autE c K).symm.toEquiv (psi_cl c f₀ f eX h K ℓ hℓ) (psi_gal' c f₀ f eX h K ℓ) h₀

include eX h in
/-- **Reader B's rational claim at `(k₀, X₀, f₀, k₀̄)` gives it at `(k, X, f, K)`.** -/
theorem rational_lift
    (h₀ : Set.range (ReaderTateB.clQ f₀ (AlgebraicClosure k₀) ℓ (hℓ₀ c ℓ hℓ)) =
      {v | ∀ τ : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀,
        (ReaderTateB.gal f₀ (AlgebraicClosure k₀) ℓ τ).baseChange ℚ_[ℓ] v = v}) :
    Set.range (ReaderTateB.clQ f K ℓ hℓ) =
      {v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v} :=
  UnivTateBTransport.rational_transport f₀ (AlgebraicClosure k₀) f K ℓ (hℓ₀ c ℓ hℓ) hℓ (phi eX) (psi c f₀ f eX h K ℓ)
    (UnivAlgClosureLower.autE c K).symm.toEquiv (psi_cl c f₀ f eX h K ℓ hℓ) (psi_gal' c f₀ f eX h K ℓ) h₀

end

end UnivTateBAssembly

#print axioms UnivTateBAssembly.integral_lift
#print axioms UnivTateBAssembly.rational_lift
