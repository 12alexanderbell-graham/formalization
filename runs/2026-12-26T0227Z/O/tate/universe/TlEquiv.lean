import Closure.UnivTlLift

/-!
# Reader B's `Tl` along the universe lift (run 2026-12-26T0227Z)

`UnivTlLift.tlEquiv : Tl Y₀ ℓ ≃ₗ[ℤ_ℓ] Tl (L Y₀) ℓ`, levelwise `UnivPicLift.hMu` (`tlEquiv_val`, `tlEquiv_apply`).

Runs 2026-12-25T2227Z and 2026-12-26T0027Z built it at the concrete modules (by `LinearEquiv.ofSubmodules`, then
field by field) and the KERNEL ran out of memory (8 GB) every time. Run 0027Z's bisection found two causes: the
membership proof imported from `mem_tl_iff` (fixed by `mem_lift`, proved here) and one of `left_inv`, `right_inv`;
run 0227Z's bisection (`runs/2026-12-26T0227Z/README.md`) narrowed the second to the inverse laws, whose kernel check
at the concrete objects unfolds `piEquiv` (an `abbrev`) into reader B's `Ext` groups.

Here the structure is built ONCE over variables (`subEquiv`: a linear equivalence restricted to submodules it maps
onto each other, general, Mathlib only) and instantiated at reader B's objects, so the kernel checks the fields over
variables and, at the concrete objects, only that the instantiated type is the declared one.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv Abelian

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivTlLift

noncomputable section

/-! ## General: a linear equivalence restricted to submodules -/

section General

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- A linear equivalence `e : M ≃ₗ N` mapping `p` into `q` and `e.symm` mapping `q` into `p` restricts to
`p ≃ₗ q`. -/
def subEquiv (e : M ≃ₗ[R] N) (p : Submodule R M) (q : Submodule R N) (h1 : ∀ x ∈ p, e x ∈ q)
    (h2 : ∀ y ∈ q, e.symm y ∈ p) : p ≃ₗ[R] q where
  toFun a := ⟨e a.1, h1 a.1 a.2⟩
  invFun b := ⟨e.symm b.1, h2 b.1 b.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_add' a b := Subtype.ext (e.map_add a.1 b.1)
  map_smul' z a := Subtype.ext (e.map_smul z a.1)

theorem subEquiv_apply (e : M ≃ₗ[R] N) (p : Submodule R M) (q : Submodule R N) (h1 : ∀ x ∈ p, e x ∈ q)
    (h2 : ∀ y ∈ q, e.symm y ∈ p) (a : p) : (subEquiv e p q h1 h2 a : N) = e a := rfl

theorem subEquiv_symm_apply (e : M ≃ₗ[R] N) (p : Submodule R M) (q : Submodule R N) (h1 : ∀ x ∈ p, e x ∈ q)
    (h2 : ∀ y ∈ q, e.symm y ∈ p) (b : q) : ((subEquiv e p q h1 h2).symm b : M) = e.symm b := rfl

end General

variable (Y₀ : Scheme.{v})

/-- `piEquiv` maps reader B's `Tl Y₀ ℓ` into `Tl (L Y₀) ℓ`. Proved HERE (`show` to reader B's carrier, then
`hMu_trans`): using `(mem_tl_iff x).1 hx` (the same statement, elaborated in `Closure.UnivTlLift`) made the kernel
check of the equivalence run out of memory (run 2026-12-26T0027Z). -/
theorem mem_lift (ℓ : ℕ) [Fact ℓ.Prime] (x : ∀ n, ReaderTateB.H2 Y₀ ℓ n) (hx : x ∈ ReaderTateB.Tl Y₀ ℓ) :
    piEquiv.{w, v} Y₀ ℓ x ∈ ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ := by
  show ∀ n, Sheaf.H.map (ReaderTateB.trans (schemeLift.{w, v}.obj Y₀) ℓ n) 2
      (UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ (n + 1)) 2 (x (n + 1))) = UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 (x n)
  intro n
  rw [hMu_trans]
  exact congrArg _ (hx n)

theorem mem_tl_symm (ℓ : ℕ) [Fact ℓ.Prime] (b : ∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n)
    (hb : b ∈ ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ) :
    (piEquiv.{w, v} Y₀ ℓ).symm b ∈ ReaderTateB.Tl Y₀ ℓ :=
  (mem_tl_iff.{w, v} Y₀ ℓ _).2 (by rwa [LinearEquiv.apply_symm_apply])

/-- **Reader B's `Tl Y₀ ℓ = H²(Y₀, ℤ_ℓ(1))` along the universe lift**, levelwise `hMu`. -/
def tlEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    ReaderTateB.Tl Y₀ ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ :=
  subEquiv (piEquiv.{w, v} Y₀ ℓ) (ReaderTateB.Tl Y₀ ℓ) (ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ)
    (mem_lift.{w, v} Y₀ ℓ) (mem_tl_symm.{w, v} Y₀ ℓ)

theorem tlEquiv_val (ℓ : ℕ) [Fact ℓ.Prime] (a : ReaderTateB.Tl Y₀ ℓ) :
    (tlEquiv.{w, v} Y₀ ℓ a : ∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n) =
      piEquiv.{w, v} Y₀ ℓ (a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) :=
  subEquiv_apply _ _ _ _ _ a

theorem tlEquiv_apply (ℓ : ℕ) [Fact ℓ.Prime] (a : ReaderTateB.Tl Y₀ ℓ) (n : ℕ) :
    (tlEquiv.{w, v} Y₀ ℓ a : ∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n) n =
      UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 ((a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) n) :=
  (congrFun (tlEquiv_val.{w, v} Y₀ ℓ a) n).trans
    ((LinearEquiv.piCongrRight_apply (fun n => h2Equiv.{w, v} Y₀ ℓ n) _ n).trans
      (h2Equiv_apply.{w, v} Y₀ ℓ n _))

theorem tlEquiv_symm_val (ℓ : ℕ) [Fact ℓ.Prime] (b : ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ) :
    ((tlEquiv.{w, v} Y₀ ℓ).symm b : ∀ n, ReaderTateB.H2 Y₀ ℓ n) =
      (piEquiv.{w, v} Y₀ ℓ).symm (b : ∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n) :=
  subEquiv_symm_apply _ _ _ _ _ b

end

end UnivTlLift

#print axioms UnivTlLift.tlEquiv
#print axioms UnivTlLift.tlEquiv_apply
#print axioms UnivTlLift.tlEquiv_symm_val
