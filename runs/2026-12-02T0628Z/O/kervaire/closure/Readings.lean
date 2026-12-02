import Mathlib

/-! Target O, run 2026-12-02T0628Z: readers A, B, C of kervaire, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0628Z/O/kervaire/A/reading.lean

/-!
# Blind reading A of O88: the Kervaire theorem for groups

Reading of the introduction of "The Kervaire Theorem for Groups": the group `A`, the free
product `H = A * ⟨t⟩` with `⟨t⟩` infinite cyclic, the homomorphism `p : H → ℤ`, unimodular
words, normal closures, the canonical homomorphism from `A` to the quotient of `H` by `⟪w⟫`,
the main theorem `thm:main` and the corollary `cor:kervaire` (the Kervaire conjecture).
-/

namespace ReaderA

universe u

/-- The infinite cyclic group `⟨t⟩ ≅ ℤ`, written multiplicatively. -/
abbrev Cyc : Type := Multiplicative ℤ

/-- The generator `t` of `⟨t⟩` (it corresponds to `1 ∈ ℤ`). -/
def tGen : Cyc := Multiplicative.ofAdd 1

/-- The free product `H = A * ⟨t⟩` (Mathlib's coproduct of monoids, which for groups is the
free product of groups). -/
abbrev H (A : Type u) [Group A] : Type u := Monoid.Coprod A Cyc

/-- The letter `t` viewed in `H`. -/
def tH (A : Type u) [Group A] : H A := Monoid.Coprod.inr tGen

/-- `p : H → ℤ`, the homomorphism that kills `A` and sends `t` to `1`
(here `ℤ` is written multiplicatively, so "`1 ∈ ℤ`" is `Multiplicative.ofAdd 1`). -/
def p (A : Type u) [Group A] : H A →* Multiplicative ℤ :=
  Monoid.Coprod.lift 1 (MonoidHom.id Cyc)

/-- Sanity check: `p` kills `A`. -/
theorem p_inl (A : Type u) [Group A] (a : A) : p A (Monoid.Coprod.inl a) = 1 := by
  simp [p]

/-- Sanity check: `p` sends `t` to `1 ∈ ℤ`. -/
theorem p_t (A : Type u) [Group A] : p A (tH A) = Multiplicative.ofAdd 1 := by
  simp [p, tH, tGen]

/-- A word `w ∈ H` is unimodular if `p(w) = ±1`. -/
def IsUnimodular {A : Type u} [Group A] (w : H A) : Prop :=
  p A w = Multiplicative.ofAdd 1 ∨ p A w = Multiplicative.ofAdd (-1)

/-- The normal closure `⟪w⟫_H` of `w` in `H`. -/
abbrev normalClosureH {A : Type u} [Group A] (w : H A) : Subgroup (H A) :=
  Subgroup.normalClosure ({w} : Set (H A))

/-- The canonical homomorphism `A → (A * ⟨t⟩) / ⟪w⟫_H`: inclusion of the free factor `A`
followed by the quotient map. -/
def canonicalHom {A : Type u} [Group A] (w : H A) : A →* H A ⧸ normalClosureH w :=
  (QuotientGroup.mk' (normalClosureH w)).comp Monoid.Coprod.inl

/-- Theorem 1.1 (`thm:main`): for every group `A` and every unimodular word
`w ∈ A * ⟨t⟩`, the canonical homomorphism `A → (A * ⟨t⟩)/⟪w⟫_H` is injective. -/
theorem reading_thm_main (A : Type u) [Group A] (w : H A) (hw : IsUnimodular w) :
    Function.Injective (canonicalHom w) := sorry

/-- Corollary 1.2 (the Kervaire conjecture): if `A ≠ 1`, then
`(A * ⟨t⟩)/⟪w⟫_H ≠ 1` for every `w ∈ A * ⟨t⟩`. "`A ≠ 1`" and "`≠ 1`" are read as
"is not the trivial group", i.e. `Nontrivial`. -/
theorem reading_cor_kervaire (A : Type u) [Group A] [Nontrivial A] (w : H A) :
    Nontrivial (H A ⧸ normalClosureH w) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Universes. `A : Type u` for an arbitrary universe variable `u`, so each theorem is stated
   for every universe ("For every group A ... No restriction on ... cardinality"). The cyclic
   factor `⟨t⟩` is `Multiplicative ℤ : Type`, and `Monoid.Coprod A (Multiplicative ℤ)` lives in
   `Type (max u 0) = Type u`, so `H` and the quotient live in the same universe as `A`. No
   universe bump is needed because nothing in the statements quantifies over other groups
   (the "solvable over A" notion, which quantifies over overgroups `B`, is not part of the
   two claims and is not formalized; see item 7).

2. `⟨t⟩ ≅ ℤ`. Modelled as `Multiplicative ℤ` with generator `t = ofAdd 1`; the text only fixes
   it up to isomorphism, and any infinite cyclic group gives an isomorphic `H`.

3. Free product. Mathlib's `Monoid.Coprod A (Multiplicative ℤ)` (notation `∗`), the coproduct
   in the category of monoids; for groups it is the free product of groups and carries a
   `Group` instance. (Mathlib's `Monoid.CoprodI` / `FreeProduct` for indexed families would also
   do; the binary version is the literal reading.)

4. `p : H → ℤ`. The target `ℤ` is written multiplicatively (`Multiplicative ℤ`), so `p` is a
   group homomorphism `H →* Multiplicative ℤ`; "kills A" is `p ∘ inl = 1` and "sends t to 1"
   is `p t = ofAdd 1`; both are proved above as sanity checks. `p` is the coproduct lift of
   the trivial map on `A` and the identity on `⟨t⟩`, uniquely determined by these two facts.

5. "Word". A "word `w ∈ H`" is read as an element of `H` (the text writes `w ∈ H`), not as a
   formal string; unimodularity `p(w) = ±1` only depends on the element.

6. "`A ≠ 1`" and "`... ≠ 1`" in Corollary 1.2 are read as "the group is not trivial",
   formalized as `Nontrivial`. The corollary quantifies over every `w`, with no unimodularity
   hypothesis, as the text says. The proof sketch in the excerpt (surjection onto `ℤ/dℤ`,
   with `ℤ/0ℤ = ℤ`) is not formalized.

7. Not formalized: the abstract's phrasing ("no free product of a nontrivial group with an
   infinite cyclic group is normally generated by one element") is a restatement of the
   corollary (normal closure of `w` is not all of `H` iff the quotient is nontrivial). The
   paragraph defining "solvable over A" and its claimed equivalence with injectivity of the
   coefficient map is commentary preceding the theorem and is not one of the requested claims.

8. Junk values: none arise. No subtraction on `ℕ`, no division, no cardinalities, no
   `sSup`/`iSup`. `Multiplicative.ofAdd (-1)` is genuine `-1 ∈ ℤ`.
-/

-- ===== reader B: runs/2026-12-02T0628Z/O/kervaire/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0628Z/O/kervaire/C/reading.lean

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
