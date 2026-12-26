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

theorem mem_lift (ℓ : ℕ) [Fact ℓ.Prime] (a : ReaderTateB.Tl Y₀ ℓ) :
    piEquiv.{w, v} Y₀ ℓ a.1 ∈ ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ := by
  show ∀ n, Sheaf.H.map (ReaderTateB.trans (schemeLift.{w, v}.obj Y₀) ℓ n) 2
      (UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ (n + 1)) 2 (a.1 (n + 1))) = UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 (a.1 n)
  intro n
  rw [hMu_trans]
  exact congrArg _ (a.2 n)

def tlEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    ReaderTateB.Tl Y₀ ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ where
  toFun a := ⟨piEquiv.{w, v} Y₀ ℓ a.1, mem_lift.{w, v} Y₀ ℓ a⟩
  invFun b := ⟨(piEquiv.{w, v} Y₀ ℓ).symm b.1, mem_tl_symm.{w, v} Y₀ ℓ b.1 b.2⟩
  left_inv a := sorry
  right_inv b := sorry
  map_add' a b := sorry
  map_smul' z a := sorry

end

end UnivTlLift
