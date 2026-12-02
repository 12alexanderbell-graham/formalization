import Mathlib

namespace ReaderB

open MeasureTheory
open scoped Pointwise

/-- `A ⊕ F = G`: every element of `G` has a unique expression `a + f` with `a ∈ A`, `f ∈ F`. -/
def IsOplus {G : Type*} [AddCommGroup G] (A F : Set G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ F ∧ p.1 + p.2 = g

/-- A finite nonempty `F` is a translational tile if some `A` satisfies `A ⊕ F = G`. -/
def IsTranslationalTile {G : Type*} [AddCommGroup G] (F : Set G) : Prop :=
  F.Finite ∧ F.Nonempty ∧ ∃ A : Set G, IsOplus A F

/-- `A` is fully periodic: invariant under a subgroup of finite index. -/
def FullyPeriodic {G : Type*} [AddCommGroup G] (A : Set G) : Prop :=
  ∃ H : AddSubgroup G, H.index ≠ 0 ∧ ∀ h ∈ H, ∀ x : G, x ∈ A ↔ x + h ∈ A

/-- Euclidean space `ℝ³` with its Lebesgue measure (product measure). -/
abbrev R3 : Type := Fin 3 → ℝ

/-- `Ω` tiles `ℝ³` with translation set `A` up to null sets: distinct translates overlap in a null set
and the translates cover `ℝ³` up to a null set. -/
def TilesAE (A Ω : Set R3) : Prop :=
  (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → volume ((a +ᵥ Ω) ∩ (a' +ᵥ Ω)) = 0) ∧
    volume (⋃ a ∈ A, a +ᵥ Ω)ᶜ = 0

/-- A Euclidean tile: bounded measurable set of positive measure that tiles by translations up to
null sets. -/
def IsEuclideanTile (Ω : Set R3) : Prop :=
  Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧ 0 < volume Ω ∧ ∃ A : Set R3, TilesAE A Ω

/-- A translation set invariant under a lattice of full rank: there are three linearly independent
vectors `b i` such that `A` is invariant under translation by each (in both directions, hence by the
group they generate). -/
def FullRankPeriodic (A : Set R3) : Prop :=
  ∃ b : Fin 3 → R3, LinearIndependent ℝ b ∧ ∀ i, ∀ x : R3, x ∈ A ↔ x + b i ∈ A

/-- The inclusion `ℤ³ → ℝ³`. -/
def toR3 (z : Fin 3 → ℤ) : R3 := fun i => (z i : ℝ)

/-- The unit cube `[0,1]³`. -/
def unitCube : Set R3 := Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1)

/-- The unit-cube thickening `T + [0,1]³` of `T ⊆ ℤ³`. -/
def thicken (T : Set (Fin 3 → ℤ)) : Set R3 := (toR3 '' T) + unitCube

/-- Theorem 1.1, both items. -/
theorem reading_main :
    ∃ T : Set (Fin 3 → ℤ), T.Finite ∧ T.Nonempty ∧
      -- (i)
      ((∃ A : Set (Fin 3 → ℤ), IsOplus A T) ∧
        ¬ ∃ A : Set (Fin 3 → ℤ), IsOplus A T ∧ FullyPeriodic A) ∧
      -- (ii)
      (IsEuclideanTile (thicken T) ∧
        ¬ ∃ A : Set R3, TilesAE A (thicken T) ∧ FullRankPeriodic A) := sorry

/-- Property of the dimension `d`: some finite tile of `ℤ^d` has tilings but no fully periodic one. -/
def HasNonperiodicTile (d : ℕ) : Prop :=
  ∃ T : Set (Fin d → ℤ), IsTranslationalTile T ∧
    ¬ ∃ A : Set (Fin d → ℤ), IsOplus A T ∧ FullyPeriodic A

/-- "For lattice tilings, dimension three is the smallest possible dimension for this conclusion"
(the conclusion of item (i)): every finite tile of `ℤ^d`, `d < 3`, has a fully periodic tiling... -/
theorem reading_low_dim_periodic (d : ℕ) (hd : d < 3) (T : Set (Fin d → ℤ))
    (hT : IsTranslationalTile T) : ∃ A : Set (Fin d → ℤ), IsOplus A T ∧ FullyPeriodic A := sorry

/-- ... equivalently, three is the least dimension with a tile as in item (i). -/
theorem reading_three_is_least : IsLeast {d : ℕ | HasNonperiodicTile d} 3 := sorry

/-
AMBIGUITIES AND CHOICES
* Group G: general AddCommGroup for A ⊕ F = G; lattice case G = Fin d → ℤ (ℤ^d).  `A ⊕ F = G` is
  rendered as "unique pair (a,f)" (∃! over G × G with a ∈ A, f ∈ F, a + f = g), exactly the text;
  no cardinality, so no Nat.card junk.
* Tile: finite nonempty F with some A; fully periodic: ∃ finite-index subgroup (`index ≠ 0`, since
  AddSubgroup.index is 0 for infinite index) with x ∈ A ↔ x + h ∈ A for all h ∈ H.
* Euclidean: ℝ³ is Fin 3 → ℝ with Mathlib's product Lebesgue `volume` (the standard measure, up to the
  sup-norm metric irrelevance: boundedness is the same for all norms).  "Partition up to null sets" is
  rendered as pairwise overlaps null and the union co-null; the text does not say A is countable (it is
  automatically).  `volume` is ENNReal-valued with outer-measure semantics, so the unions need no
  measurability; no ⊤ is used other than in "= 0" and "0 <" comparisons.
* "Bounded measurable set of positive measure" included in IsEuclideanTile; for item (ii) the
  thickening is also asserted to satisfy it (it is automatically true; included for literalness).
* Lattice of full rank: the text says invariant under a lattice of full rank.  I take lattice =
  ℤ-span of three ℝ-linearly independent vectors b; invariance under the generators in both directions
  (↔) is equivalent to invariance under the span.
* Real translations: A ⊆ ℝ³ arbitrary (the text's "even when arbitrary real translations are allowed").
* T and Ω in Theorem 1.1: the same T in both items, as in the statement (∃ T with (i) and (ii)).
  Ω = T + [0,1]³ is the Minkowski sum of the image of T under the inclusion ℤ³ → ℝ³ with the unit cube.
* Dimension three least: the text's sentence (cites Newman for d = 1, Bhattacharya for d = 2) is
  stated as two theorems: (a) for d < 3 (including trivial d = 0), every translational tile of ℤ^d
  has a fully periodic tiling; (b) IsLeast of the set of d with a counterexample tile is 3, which
  also includes d = 3 ∈ set, i.e. Theorem 1.1(i).  The excerpt is cut mid-sentence ("Greenfeld and Tao
  subsequently ..."), so statements about d ≥ 4 are not formalized.
-/

end ReaderB
