import Mathlib

/-!
Blind reading of O88, "The Kervaire theorem for groups", from the excerpt
kervaire/sources/excerpts.tex. Namespace `ReaderC`.

Universe: the group `A` lives in `Type u`. The free product `H = A * <t>` is
`Monoid.Coprod A (Multiplicative Int)`, which lives in `Type u` as well, since
`Multiplicative Int` is in `Type 0`. All groups are in the one universe `u`.
-/

namespace ReaderC

universe u

open Monoid

/-- The infinite cyclic group `<t>`, realised as `Multiplicative Int`. The
generator `t` is `Multiplicative.ofAdd 1`. -/
abbrev Tcyc : Type := Multiplicative Int

/-- The generator `t` of `<t>`. -/
def tGen : Tcyc := Multiplicative.ofAdd 1

/-- The free product `H = A * <t>`. -/
abbrev FreeProd (A : Type u) [Group A] : Type u := Monoid.Coprod A Tcyc

/-- The homomorphism `p : H -> Z`, written multiplicatively as a map into
`Multiplicative Int`: it kills `A` (the trivial homomorphism) and sends `t` to
`1` (the identity on `<t>`). -/
def pHom (A : Type u) [Group A] : FreeProd A →* Tcyc :=
  Monoid.Coprod.lift (1 : A →* Tcyc) (MonoidHom.id Tcyc)

/-- A word `w` is unimodular if `p(w) = +1` or `p(w) = -1`. The value of `p`
is read additively, via `Multiplicative.toAdd`. -/
def IsUnimodular {A : Type u} [Group A] (w : FreeProd A) : Prop :=
  Multiplicative.toAdd (pHom A w) = 1 ∨ Multiplicative.toAdd (pHom A w) = -1

/-- The normal closure of `w` in `H`. -/
abbrev NormalClosureOf {A : Type u} [Group A] (w : FreeProd A) : Subgroup (FreeProd A) :=
  Subgroup.normalClosure ({w} : Set (FreeProd A))

/-- The quotient `H / <<w>>_H`. -/
abbrev QuotOf {A : Type u} [Group A] (w : FreeProd A) : Type u :=
  FreeProd A ⧸ NormalClosureOf w

/-- The canonical homomorphism `A -> H / <<w>>_H`: the inclusion of `A` into
`H` followed by the quotient map. -/
noncomputable def canonicalHom (A : Type u) [Group A] (w : FreeProd A) :
    A →* QuotOf w :=
  (QuotientGroup.mk' (NormalClosureOf w)).comp (Monoid.Coprod.inl : A →* FreeProd A)

/-- Theorem 1.1. For every group `A` and every unimodular word `w` in
`A * <t>`, the canonical homomorphism `A -> (A * <t>) / <<w>>_H` is injective. -/
theorem reading_kervaire_thm1_1 :
    ∀ (A : Type u) [Group A] (w : FreeProd A), IsUnimodular w →
      Function.Injective (canonicalHom A w) := by
  sorry

/-- Corollary 1.2 (the Kervaire conjecture). If `A` is not the trivial group,
then `(A * <t>) / <<w>>_H` is nontrivial for every word `w` in `A * <t>`
(not only unimodular ones). -/
theorem reading_kervaire_cor1_2 :
    ∀ (A : Type u) [Group A], Nontrivial A →
      ∀ w : FreeProd A, Nontrivial (QuotOf w) := by
  sorry

end ReaderC

/-
Ambiguities and choices (kervaire):

1. Universes. Everything is in `Type u` with one universe parameter `u`. `A` is
   arbitrary in that universe; no cardinality or torsion restriction (the text
   says none is imposed). `<t>` is `Multiplicative Int`, in `Type 0`, which is
   absorbed into `Type u` by the coproduct.

2. The infinite cyclic group `<t>`. I used the group `Multiplicative Int` itself
   with generator `t = ofAdd 1`, rather than `Subgroup.zpowers` of an ambient
   element. The text says `<t> ≅ Z` and the free product is over the abstract
   group, so this is the abstract group. It is not `Subgroup.zpowers`.

3. The free product. `Monoid.Coprod` is the group free product for groups (its
   `Group` instance is used). Notation `A * <t>` in the text is `Monoid.Coprod`.

4. The homomorphism `p`. `p` is defined by `Monoid.Coprod.lift` from the
   trivial homomorphism `A -> <t>` and the identity `<t> -> <t>`. Its values are
   in `Multiplicative Int` (written multiplicatively), and "p(w) = +-1" is read as
   `Multiplicative.toAdd (p w) = 1 ∨ ... = -1`. This avoids a junk choice of
   `Int` valued homomorphism. It is the same as the additive `p` of the text.

5. Unimodular. `IsUnimodular w` is exactly `p(w) = 1 ∨ p(w) = -1` (integers).

6. Normal closure. `Subgroup.normalClosure {w}` is the normal closure of `{w}`
   in `H`. The text writes `<<w>>_H`, the normal closure in `H`, which is what is
   used.

7. Canonical homomorphism. `A -> H / <<w>>_H` is the inclusion `Monoid.Coprod.inl`
   composed with the quotient map. `QuotientGroup.mk'` needs the `Normal`
   instance, which Mathlib provides for `normalClosure`. No junk values arise
   since all maps are total.

8. Theorem 1.1 quantifies over all `A` in `Type u` and `w` unimodular. It is
   stated as a theorem over the universe `u` (one universe for `A`).

9. Corollary 1.2. "If A != 1" is read as `Nontrivial A` (for groups these are
   the same). The conclusion "the quotient is nontrivial" is `Nontrivial` of the
   quotient group. The corollary is for all `w` (not only unimodular), as the
   text says. The text's proof uses the group of integers modulo zero, which is
   the integers; that is not part of the statement.

10. Non-junk. No ℕ subtraction, division, sSup/sInf, or integrals appear.
    `1 : A →* Tcyc` is the trivial homomorphism, and `MonoidHom.id` is the
    identity. No junk values.

11. The excerpt's layout commands and macros are formatting. The statements
    are literal from the theorem and corollary text.
-/
