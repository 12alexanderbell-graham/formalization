-- DRAFT, NOT COMPILED (run 2026-12-25T2227Z): appended to `TlLift.lean` (module `Closure.UnivTlLift`) these
-- declarations were killed for memory (exit 137, about 6 GB, 8 GB machine) at OpenAI's pin; `mem_tl_iff` and everything
-- above it compiled. Next: compile them in their own module importing `Closure.UnivTlLift`, and if still killed,
-- bisect `tlEquiv` (the `ofSubmodules` proof) against `tlEquiv_apply` (`rfl` through `ofSubmodules`).
import Closure.UnivTlLift

universe w v

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv Abelian

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivTlLift

noncomputable section

variable (Y₀ : Scheme.{v})

/-- **Reader B's `Tl Y₀ ℓ = H²(Y₀, ℤ_ℓ(1))` along the universe lift**, levelwise `hMu`. -/
def tlEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    ReaderTateB.Tl Y₀ ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ :=
  (piEquiv.{w, v} Y₀ ℓ).ofSubmodules _ _ (by
    ext b
    rw [Submodule.mem_map_equiv, mem_tl_iff.{w, v} Y₀ ℓ, LinearEquiv.apply_symm_apply])

theorem tlEquiv_apply (ℓ : ℕ) [Fact ℓ.Prime] (a : ReaderTateB.Tl Y₀ ℓ) (n : ℕ) :
    (tlEquiv.{w, v} Y₀ ℓ a : ∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n) n =
      UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 ((a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) n) := rfl

end

end UnivTlLift
