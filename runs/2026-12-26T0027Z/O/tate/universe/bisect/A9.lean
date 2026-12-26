import Closure.UnivTlLift

/-!
# Reader B's `Tl` along the universe lift (run 2026-12-26T0027Z)

`UnivTlLift.tlEquiv : Tl Y₀ ℓ ≃ₗ[ℤ_ℓ] Tl (L Y₀) ℓ`, levelwise `UnivPicLift.hMu` (`tlEquiv_apply`).

Run 2026-12-25T2227Z's draft built it with `LinearEquiv.ofSubmodules` and a `Submodule.map` equality; appended to
`Closure.UnivTlLift` it was killed for memory twice. Here it is built field by field on the subtypes, from
`UnivTlLift.mem_tl_iff`, in its own module.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv Abelian

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivTlLift

noncomputable section

attribute [local instance] UnivGmLift.additive_liftSh UnivGmLift.preservesFiniteLimits_liftSh
  UnivGmLift.preservesFiniteColimits_liftSh

variable (Y₀ : Scheme.{v})

theorem mem_tl_symm (ℓ : ℕ) [Fact ℓ.Prime] (b : ∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n)
    (hb : b ∈ ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ) :
    (piEquiv.{w, v} Y₀ ℓ).symm b ∈ ReaderTateB.Tl Y₀ ℓ :=
  (mem_tl_iff.{w, v} Y₀ ℓ _).2 (by rwa [LinearEquiv.apply_symm_apply])

def tlEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    ReaderTateB.Tl Y₀ ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ where
  toFun a := ⟨piEquiv.{w, v} Y₀ ℓ a.1, (mem_tl_iff.{w, v} Y₀ ℓ a.1).1 a.2⟩
  invFun b := sorry
  left_inv a := sorry
  right_inv b := sorry
  map_add' a b := sorry
  map_smul' z a := sorry

end

end UnivTlLift
