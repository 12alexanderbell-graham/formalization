import Mathlib

namespace ReaderShaB

open WeierstrassCurve
open scoped Classical

noncomputable section

/-- Points of `E` over the algebraic closure of a field `F` (an `ℚ`-algebra). -/
abbrev Pts (E : WeierstrassCurve ℚ) (F : Type) [Field F] [Algebra ℚ F] : Type :=
  (E.toAffine.baseChange (AlgebraicClosure F)).Point

/-- Galois action of `G_F = Gal(F̄/F)` on `E(F̄)`, by functoriality of points in `F̄`. -/
def act (E : WeierstrassCurve ℚ) (F : Type) [Field F] [Algebra ℚ F]
    (σ : Field.absoluteGaloisGroup F) (P : Pts E F) : Pts E F :=
  Affine.Point.map (R := ℚ) (S := F) (W' := E.toAffine)
    σ.toAlgHom P

/-- Continuous 1-cocycles `G_ℚ → E(ℚ̄)`: `c (gh) = c g + g • c h`, locally constant
(= continuous for the Krull topology on `G_ℚ` and the discrete topology on `E(ℚ̄)`). -/
def Z1 (E : WeierstrassCurve ℚ) : Type :=
  {c : Field.absoluteGaloisGroup ℚ → Pts E ℚ //
    (∀ g h, c (g * h) = c g + act E ℚ g (c h)) ∧ IsLocallyConstant c}

/-- `c` and `c'` differ by a coboundary `g ↦ g • P - P`, `P ∈ E(ℚ̄)`. -/
def cobRel (E : WeierstrassCurve ℚ) (c c' : Z1 E) : Prop :=
  ∃ P : Pts E ℚ, ∀ g, c.1 g = c'.1 g + (act E ℚ g P - P)

/-- `H¹(ℚ, E)` = cocycles modulo coboundaries (`cobRel` is already an equivalence relation;
`Quot` takes its closure anyway). -/
def H1 (E : WeierstrassCurve ℚ) : Type := Quot (cobRel E)

/-! Local data at a completion `L` of `ℚ` (`ℚ_[p]` or `ℝ`). -/
section Local

variable (L : Type) [Field L] [Algebra ℚ L]

/-- The chosen embedding `ℚ̄ → L̄` (over `ℚ`). -/
def emb : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L := IsAlgClosed.lift

/-- Restriction `Gal(L̄/L) → Gal(ℚ̄/ℚ)`: Mathlib's `mapOfAlgebra`, for the algebra structure
`ℚ̄ → L̄` given by `emb`; so `emb (res τ x) = τ (emb x)`. -/
def res : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup ℚ :=
  letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L) := (emb L).toRingHom.toAlgebra
  (Field.absoluteGaloisGroup.mapOfAlgebra ℚ L : _ →ₜ* _).toMonoidHom

/-- `E(ℚ̄) → E(L̄)` induced by `emb`. -/
def ptEmb (E : WeierstrassCurve ℚ) : Pts E ℚ →+ Pts E L :=
  Affine.Point.map (R := ℚ) (S := ℚ) (W' := E.toAffine) (emb L)

/-- `c` is locally trivial at `L`: the restriction of `c` to `G_L`, pushed to `E(L̄)`,
is a coboundary of some `P ∈ E(L̄)`. -/
def LocTriv (E : WeierstrassCurve ℚ) (c : Z1 E) : Prop :=
  ∃ P : Pts E L, ∀ τ : Field.absoluteGaloisGroup L,
    ptEmb L E (c.1 (res L τ)) = act E L τ P - P

end Local

/-- `Ш(E/ℚ)`: classes in `H¹(ℚ,E)` having a representative cocycle locally trivial at the real
place (`L = ℝ`) and at every prime (`L = ℚ_[p]`). -/
def Sha (E : WeierstrassCurve ℚ) : Type :=
  {x : H1 E // ∃ c : Z1 E, Quot.mk _ c = x ∧ LocTriv ℝ E c ∧ ∀ (p : ℕ) [Fact p.Prime], LocTriv ℚ_[p] E c}

theorem reading_sha_finite :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite (Sha E) := sorry

end

/-
Design notes.
* H¹: my own, not Mathlib's. Cocycles G_ℚ → E(ℚ̄) with c(gh)=c(g)+g·c(h) and `IsLocallyConstant`
  (continuous for Krull topology on G_ℚ and discrete on points); modulo coboundaries g ↦ g·P−P.
  G_ℚ = Field.absoluteGaloisGroup ℚ = Gal(AlgebraicClosure ℚ/ℚ); E(ℚ̄) = Affine.Point of
  E.baseChange (AlgebraicClosure ℚ), an AddCommGroup; action via Affine.Point.map along the AlgHom.
* Local fields: ℝ for the real place and ℚ_[p] (Padic, p prime via Fact) for each prime; local
  algebraic closures are AlgebraicClosure ℝ (≅ ℂ) and AlgebraicClosure ℚ_[p]; local points E(L̄).
* Maps: emb = IsAlgClosed.lift (choice of ℚ̄ → L̄, i.e. of an embedding ℚ̄→ℚ̄_v); Gal(L̄/L)→Gal(ℚ̄/ℚ)
  is absoluteGaloisGroup.mapOfAlgebra built from exactly that emb (so compatibility holds by
  construction); E(ℚ̄)→E(L̄) is Point.map emb. Local triviality of c at v: ∃ P∈E(L̄), emb(c(res τ)) = τP−P
  for all τ. Different embeddings are conjugate by an element of G_ℚ, so Ш is independent up to
  canonical iso; I fix the one chosen by `IsAlgClosed.lift`. The kernel is taken at the cocycle level
  (∃ representative); local triviality is invariant under coboundary changes, so this is the kernel.
* Quantifier: ∀ E : WeierstrassCurve ℚ with [E.IsElliptic] (Δ a unit, i.e. ≠ 0 in ℚ), general
  Weierstrass form (a1,a2,a3,a4,a6), matching "Weierstrass curve with rational coefficients, Δ≠0".
* Junk: Z1 is nonempty (zero cocycle) and Ш is a genuine subset of H¹ determined by 1+∞ many real
  conditions; the place set is real plus all primes (nonempty, not trivially everything). Ш is
  not defined as a subsingleton: nothing forces H¹ trivial, and `Finite` is on the type `Sha E`.
  A caveat: `Sha E` is a subtype of the Quot (no group structure bundled), finiteness of the set is
  the claim. Possible junk: continuity is only locally-constant in the domain, correct for discrete target.
-/

end ReaderShaB
