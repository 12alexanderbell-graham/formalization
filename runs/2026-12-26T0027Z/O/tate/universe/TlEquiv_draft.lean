-- DRAFT, NOT COMPILED (run 2026-12-26T0027Z): as module `Closure.UnivTlEquiv` this file was killed for memory
-- (kernel). Bisection in `bisect/` (README of the run): `mem_tl_symm` alone, and `tlEquiv` with `toFun` by `mem_lift`
-- and every other field `sorry` (A10), pass the kernel; A11 (`invFun` added) passes; A12 (every field real, no
-- theorems after) is killed. Next: add `left_inv`, `right_inv`, `map_add'`, `map_smul'` to A11 one at a time.
import Closure.UnivTlLift

/-!
# Reader B's `Tl` along the universe lift (run 2026-12-26T0027Z)

`UnivTlLift.tlEquiv : Tl Y₀ ℓ ≃ₗ[ℤ_ℓ] Tl (L Y₀) ℓ`, levelwise `UnivPicLift.hMu` (`tlEquiv_apply`).

Run 2026-12-25T2227Z's draft built it with `LinearEquiv.ofSubmodules` and a `Submodule.map` equality; appended to
`Closure.UnivTlLift` it was killed for memory twice. Here it is built field by field on the subtypes, from
`UnivTlLift.hMu_trans` (membership `mem_lift` proved in this module; see its docstring), in its own module.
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

/-- Membership of the lifted family, proved HERE (`show` to reader B's carrier, then `hMu_trans`). Using
`(mem_tl_iff a.1).1 a.2` instead (the same statement, elaborated in `Closure.UnivTlLift`) makes the KERNEL check
of `tlEquiv` run out of memory (8 GB): elaboration passes with `debug.skipKernelTC`, and `tlEquiv` with this
membership replaced by `sorry` passes the kernel (run 2026-12-26T0027Z bisection, `runs/2026-12-26T0027Z/README.md`). -/
theorem mem_lift (ℓ : ℕ) [Fact ℓ.Prime] (a : ReaderTateB.Tl Y₀ ℓ) :
    piEquiv.{w, v} Y₀ ℓ a.1 ∈ ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ := by
  show ∀ n, Sheaf.H.map (ReaderTateB.trans (schemeLift.{w, v}.obj Y₀) ℓ n) 2
      (UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ (n + 1)) 2 (a.1 (n + 1))) = UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 (a.1 n)
  intro n
  rw [hMu_trans]
  exact congrArg _ (a.2 n)

/-- **Reader B's `Tl Y₀ ℓ = H²(Y₀, ℤ_ℓ(1))` along the universe lift**, levelwise `hMu`. The linearity fields go
through `Submodule.coe_add`, `Submodule.coe_smul` (rewrites), not through definitional unfolding of the module
structure of `Tl`: with `Subtype.ext (map_smul …)` the compile was killed for memory. -/
def tlEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    ReaderTateB.Tl Y₀ ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ where
  toFun a := ⟨piEquiv.{w, v} Y₀ ℓ a.1, mem_lift.{w, v} Y₀ ℓ a⟩
  invFun b := ⟨(piEquiv.{w, v} Y₀ ℓ).symm b.1, mem_tl_symm.{w, v} Y₀ ℓ b.1 b.2⟩
  left_inv a := Subtype.ext ((piEquiv.{w, v} Y₀ ℓ).symm_apply_apply a.1)
  right_inv b := Subtype.ext ((piEquiv.{w, v} Y₀ ℓ).apply_symm_apply b.1)
  map_add' a b := by
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_add]
    exact (piEquiv.{w, v} Y₀ ℓ).map_add a.1 b.1
  map_smul' z a := by
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_smul]
    exact (piEquiv.{w, v} Y₀ ℓ).map_smul z a.1

theorem tlEquiv_val (ℓ : ℕ) [Fact ℓ.Prime] (a : ReaderTateB.Tl Y₀ ℓ) :
    (tlEquiv.{w, v} Y₀ ℓ a : ∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n) =
      piEquiv.{w, v} Y₀ ℓ (a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) := rfl

theorem tlEquiv_apply (ℓ : ℕ) [Fact ℓ.Prime] (a : ReaderTateB.Tl Y₀ ℓ) (n : ℕ) :
    (tlEquiv.{w, v} Y₀ ℓ a : ∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n) n =
      UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 ((a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) n) := by
  rw [tlEquiv_val, LinearEquiv.piCongrRight_apply]
  exact h2Equiv_apply.{w, v} Y₀ ℓ n _

end

end UnivTlLift
