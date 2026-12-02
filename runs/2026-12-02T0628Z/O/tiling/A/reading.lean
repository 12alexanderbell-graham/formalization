import Mathlib

/-!
# Blind reading (reader A): a translational tile with no fully periodic tiling in dimension three

Definitions of `A ⊕ F = G`, translational tiles, fully periodic translation sets, Euclidean
tilings up to null sets, invariance under a full-rank lattice, the unit-cube thickening, and the
statements of Theorem 1.1 (both items) and of the minimality of dimension three.
-/

namespace ReaderA

open MeasureTheory

section Discrete

variable {G : Type*} [AddCommGroup G]

/-- `A ⊕ F = G`: every element of `G` has a unique expression `a + f` with `a ∈ A`, `f ∈ F`
(uniqueness of the pair `(a, f)`). -/
def DirectSumEq (A F : Set G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ F ∧ p.1 + p.2 = g

/-- A finite nonempty set `F` is a translational tile if some `A` has `A ⊕ F = G`. -/
def IsTranslationalTile (F : Finset G) : Prop :=
  F.Nonempty ∧ ∃ A : Set G, DirectSumEq A (F : Set G)

/-- `A` is invariant under a subgroup `H`: `A + h = A` for every `h ∈ H`. -/
def InvariantUnder (A : Set G) (H : AddSubgroup G) : Prop :=
  ∀ h ∈ H, ∀ x : G, x + h ∈ A ↔ x ∈ A

/-- A translation set is fully periodic if it is invariant under a subgroup of finite index
(finite index expressed as finiteness of the quotient `G ⧸ H`). -/
def FullyPeriodic (A : Set G) : Prop :=
  ∃ H : AddSubgroup G, Finite (G ⧸ H) ∧ InvariantUnder A H

end Discrete

section Euclidean

variable {d : ℕ}

/-- The translate `v + S` of a set `S ⊆ ℝ^d`. -/
def translate (v : Fin d → ℝ) (S : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  (fun x => v + x) '' S

/-- The translates `λ + Ω`, `λ ∈ Λ`, partition `ℝ^d` up to null sets: the uncovered set is
Lebesgue-null and distinct translates overlap in a Lebesgue-null set. -/
def PartitionsUpToNull (Ω Λ : Set (Fin d → ℝ)) : Prop :=
  volume (⋃ l ∈ Λ, translate l Ω)ᶜ = 0 ∧
  ∀ l ∈ Λ, ∀ m ∈ Λ, l ≠ m → volume (translate l Ω ∩ translate m Ω) = 0

/-- A bounded measurable set of positive measure; the class of sets for which the text defines
Euclidean tiling. -/
def IsAdmissibleBody (Ω : Set (Fin d → ℝ)) : Prop :=
  Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧ 0 < volume Ω

/-- `Ω` tiles `ℝ^d` by translations up to null sets (with arbitrary real translations). -/
def TilesUpToNull (Ω : Set (Fin d → ℝ)) : Prop :=
  IsAdmissibleBody Ω ∧ ∃ Λ : Set (Fin d → ℝ), PartitionsUpToNull Ω Λ

/-- `Λ ⊆ ℝ^d` is invariant under a lattice of full rank: there is an `ℝ`-basis `b` of `ℝ^d`
such that `Λ + v = Λ` for every `v` in the `ℤ`-span of `b`. -/
def FullRankLatticeInvariant (Λ : Set (Fin d → ℝ)) : Prop :=
  ∃ b : Module.Basis (Fin d) ℝ (Fin d → ℝ),
    ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x : Fin d → ℝ, x + v ∈ Λ ↔ x ∈ Λ

/-- The inclusion `ℤ^d → ℝ^d`. -/
def intToReal (t : Fin d → ℤ) : Fin d → ℝ := fun i => (t i : ℝ)

/-- The unit-cube thickening `T + [0,1]^d` of a set `T ⊆ ℤ^d`. -/
def cubeThickening (T : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {x | ∃ t ∈ T, ∃ c ∈ Set.Icc (0 : Fin d → ℝ) 1, x = intToReal t + c}

end Euclidean

/-- The conclusion of item (i) of Theorem 1.1, in `ℤ^d`: a finite nonempty `T ⊆ ℤ^d` that tiles
`ℤ^d` by translations, while no translation set `A` with `A ⊕ T = ℤ^d` is fully periodic. -/
def LatticeConclusion (d : ℕ) : Prop :=
  ∃ T : Finset (Fin d → ℤ), T.Nonempty ∧ IsTranslationalTile T ∧
    ∀ A : Set (Fin d → ℤ), DirectSumEq A (T : Set (Fin d → ℤ)) → ¬ FullyPeriodic A

/-- Theorem 1.1. There is a finite nonempty `T ⊂ ℤ³` such that
(i) `T` tiles `ℤ³` by translations, but no `A` with `A ⊕ T = ℤ³` is invariant under a subgroup
of finite index in `ℤ³`; and
(ii) `Ω = T + [0,1]³` tiles `ℝ³` by translations up to null sets, but no such tiling has a
translation set invariant under a lattice of full rank in `ℝ³`. -/
theorem reading_main :
    ∃ T : Finset (Fin 3 → ℤ), T.Nonempty ∧
      (IsTranslationalTile T ∧
        ∀ A : Set (Fin 3 → ℤ), DirectSumEq A (T : Set (Fin 3 → ℤ)) → ¬ FullyPeriodic A) ∧
      (TilesUpToNull (cubeThickening T) ∧
        ∀ Λ : Set (Fin 3 → ℝ), PartitionsUpToNull (cubeThickening T) Λ →
          ¬ FullRankLatticeInvariant Λ) := sorry

/-- "For lattice tilings, dimension three is the smallest possible dimension for this
conclusion": `3` is the least `d` for which the conclusion of item (i) holds in `ℤ^d`. -/
theorem reading_three_is_least :
    IsLeast {d : ℕ | LatticeConclusion d} 3 := sorry

end ReaderA

/-
Ambiguities and choices (reader A):

1. `A ⊕ F = G`. "Every element of G has a unique expression a + f with a ∈ A and f ∈ F" is
   read as uniqueness of the pair `(a, f)` (`∃!` over `G × G`). For a finite `F` and a tiling
   this is the standard notion.

2. Translational tile. Defined for a `Finset`, with nonemptiness included, exactly as "a finite
   nonempty set F is a translational tile if such a set A exists". In Theorem 1.1, `T` is also
   stated to be finite and nonempty, which I repeat (`T : Finset`, `T.Nonempty`).

3. Fully periodic. "A is invariant under a subgroup of finite index": `A + h = A` for all
   `h ∈ H`, written pointwise as `x + h ∈ A ↔ x ∈ A`. Finite index is `Finite (G ⧸ H)`, not
   `H.index ≠ 0`, to avoid relying on the `Nat.card`-of-infinite-set convention.

4. Euclidean tiling "up to null sets". Read as: the complement of the union of the translates
   is Lebesgue-null (outer measure, so no measurability of the union is needed, which matters
   since `Λ` is an arbitrary set a priori), and distinct translates intersect in a null set.
   This is equivalent to "almost every point lies in exactly one translate". Lebesgue measure
   on `ℝ^d` is `volume` on `Fin d → ℝ` (product Lebesgue measure). Translations are arbitrary
   real vectors ("even when arbitrary real translations are allowed").

5. "Bounded measurable set of positive measure". The text defines tiling only for such sets,
   so `TilesUpToNull` includes these three properties; in item (ii) this asserts them for
   `Ω = T + [0,1]³` as well (they hold automatically for a nonempty finite union of unit cubes).
   In the negative part of (ii) I quantify over every `Λ` whose translates of `Ω` partition
   space up to null sets ("no such tiling").

6. Lattice of full rank in `ℝ³`. Read as the `ℤ`-span of an `ℝ`-basis of `ℝ³` (equivalently a
   discrete subgroup spanning `ℝ³`). I use `Module.Basis (Fin d) ℝ (Fin d → ℝ)` and
   `Submodule.span ℤ (Set.range b)` rather than Mathlib's `IsZLattice`, to say literally
   "invariant under a lattice of full rank".

7. The thickening `T + [0,1]³`. `T ⊆ ℤ³` is embedded in `ℝ³` coordinatewise; `[0,1]³` is
   `Set.Icc 0 1` in the product order on `Fin 3 → ℝ`, the closed unit cube; the Minkowski sum
   is written as a set-builder. Closed versus half-open cube is irrelevant up to null sets.

8. Minimality of dimension three. The sentence "For lattice tilings, dimension three is the
   smallest possible dimension for this conclusion" is read as concerning the conclusion of
   item (i) in the lattice `ℤ^d` (the subsequent citations, Newman for `ℤ` and Bhattacharya for
   `ℤ²`, are about finite tiles of `ℤ^d`). I state it as `IsLeast {d | LatticeConclusion d} 3`,
   which includes `d = 3` (item (i) again) and the failure for `d = 0, 1, 2`. In `d = 0` the
   conclusion trivially fails (the whole trivial group is a finite-index subgroup), which the
   text does not discuss but is consistent with "smallest". The Euclidean analogue (item (ii)
   in `ℝ^1`, `ℝ^2`) is not asserted by the text and is not formalised.

9. Junk values: no division, no `sSup`/`sInf`, no cardinalities of possibly infinite sets
   (finite index via `Finite (G ⧸ H)`); measures are `ℝ≥0∞`-valued and compared only with 0.
-/
