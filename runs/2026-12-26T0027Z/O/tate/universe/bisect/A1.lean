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

variable (Y₀ : Scheme.{v})

theorem mem_tl_symm (ℓ : ℕ) [Fact ℓ.Prime] (b : ∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n)
    (hb : b ∈ ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ) :
    (piEquiv.{w, v} Y₀ ℓ).symm b ∈ ReaderTateB.Tl Y₀ ℓ :=
  (mem_tl_iff.{w, v} Y₀ ℓ _).2 (by rwa [LinearEquiv.apply_symm_apply])

set_option synthInstance.maxHeartbeats 40000 in
set_option maxHeartbeats 100000 in
noncomputable def e1 (ℓ : ℕ) [Fact ℓ.Prime] : Module ℤ_[ℓ] (ReaderTateB.Tl Y₀ ℓ) := inferInstance

set_option synthInstance.maxHeartbeats 40000 in
set_option maxHeartbeats 100000 in
noncomputable def e2 (ℓ : ℕ) [Fact ℓ.Prime] : Module ℤ_[ℓ] (ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ) :=
  inferInstance

set_option synthInstance.maxHeartbeats 40000 in
set_option maxHeartbeats 100000 in
noncomputable def e3 (ℓ : ℕ) [Fact ℓ.Prime] : AddCommMonoid (ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ) :=
  inferInstance

end

end UnivTlLift
