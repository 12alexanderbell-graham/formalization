import Mathlib

/-! Blind reading B of O88, "The Kervaire theorem for groups". -/

open scoped Pointwise

namespace ReaderB

universe u

/-- The free product `H = A * ⟨t⟩`, with `⟨t⟩ = Multiplicative ℤ` (infinite cyclic, generator `ofAdd 1`).
`A : Type u` gives `H : Type u` (since `Multiplicative ℤ : Type 0`, `max u 0 = u`). -/
abbrev H (A : Type u) [Group A] : Type u := Monoid.Coprod A (Multiplicative ℤ)

/-- The generator `t` of the infinite cyclic factor, inside `H`. -/
def tGen (A : Type u) [Group A] : H A := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))

/-- The homomorphism `p : H → ℤ` (written multiplicatively) killing `A` and sending `t` to `1`. -/
def p (A : Type u) [Group A] : H A →* Multiplicative ℤ :=
  Monoid.Coprod.lift (1 : A →* Multiplicative ℤ) (MonoidHom.id (Multiplicative ℤ))

/-- `w` is unimodular if `p w = ±1`. -/
def Unimodular {A : Type u} [Group A] (w : H A) : Prop :=
  p A w = Multiplicative.ofAdd (1 : ℤ) ∨ p A w = Multiplicative.ofAdd (-1 : ℤ)

/-- The normal closure `⟨⟨w⟩⟩_H`. -/
def ncl {A : Type u} [Group A] (w : H A) : Subgroup (H A) := Subgroup.normalClosure {w}

instance {A : Type u} [Group A] (w : H A) : (ncl w).Normal := by unfold ncl; infer_instance

/-- The canonical homomorphism `A → H / ⟨⟨w⟩⟩_H` (inclusion into the free product, then quotient). -/
def canon {A : Type u} [Group A] (w : H A) : A →* (H A ⧸ ncl w) :=
  (QuotientGroup.mk' (ncl w)).comp (Monoid.Coprod.inl : A →* H A)

/-- Theorem 1.1: for every group `A` (any universe `u`, no other hypothesis) and unimodular `w`,
the canonical homomorphism is injective. -/
theorem readingThm11 (A : Type u) [Group A] (w : H A) (hw : Unimodular w) :
    Function.Injective (canon w) := sorry

/-- Corollary 1.2 (the Kervaire conjecture). -/
theorem readingCor12 (A : Type u) [Group A] [Nontrivial A] (w : H A) :
    Nontrivial (H A ⧸ ncl w) := sorry

/-!
Ambiguities and choices.
* Universes: `A : Type u` for arbitrary `u`; `H A : Type u` as the other factor lives in `Type 0`. The
  theorem is stated universe-polymorphically, which is the "every group" of the text for all sizes
  (the text says no cardinality restriction).  The quotient is also in `Type u`.
* `⟨t⟩ ≅ ℤ`: taken as `Multiplicative ℤ` with `t = ofAdd 1`; any infinite cyclic group is isomorphic,
  and the statement is invariant.  `p` is `ℤ`-valued written multiplicatively (`p t = ofAdd 1`).
* Free product: Mathlib's `Monoid.Coprod` (binary coproduct of monoids; for groups it is the group
  free product).  The brief names `A * ⟨t⟩`, binary, so no family version needed.
* Unimodular: `p w = ofAdd 1 ∨ p w = ofAdd (-1)`.
* Normal closure: `Subgroup.normalClosure {w}`; the `Normal` instance is derived.
* "A → quotient": inclusion of `A` into `H` (`Monoid.Coprod.inl`) followed by the quotient map; the
  text says only "canonical homomorphism".
* Corollary: the text writes `≠ 1` for the quotient group; rendered as `Nontrivial`.  Quantified over
  every `w` (no unimodularity), as in the text.  The corollary's proof is not part of the claim and
  is not formalized beyond the statement.
* The lead-in claims about solvability over `A` (embedding `A → B`, `b ∈ B`, `w(b)=1`) are
  explanatory, equivalence stated without proof, not a numbered claim; not formalized (the brief
  asked for the list above).
* Junk avoided: no division, subtraction, cardinalities, or choice-valued functions; `p` is a
  genuine homomorphism, so `ℤ` arithmetic enters only as `ofAdd (±1)`.
-/

end ReaderB
