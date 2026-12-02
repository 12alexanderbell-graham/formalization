import Mathlib

/-! Target O, run 2026-12-02T0628Z: readers A, B, C of tiling, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0628Z/O/tiling/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0628Z/O/tiling/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0628Z/O/tiling/C/reading.lean

/-!
Blind reading of the translational tile with no fully periodic tiling in dimension three.
Definitions are written from the excerpt; the claims are stated with sorry.
-/

open Filter Topology MeasureTheory

namespace ReaderC

/-- A ⊕ F = G: every element g of G has exactly one pair (a, f) with a in A,
f in F and a + f = g. -/
def SumDirect {G : Type*} [AddCommGroup G] (A F : Set G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ F ∧ p.1 + p.2 = g

/-- A finite nonempty set F is a translational tile if some set A has A ⊕ F = G. -/
def IsTranslationalTile {G : Type*} [AddCommGroup G] (F : Set G) : Prop :=
  F.Finite ∧ F.Nonempty ∧ ∃ A : Set G, SumDirect A F

/-- A lattice of full rank in ℝ^3: generated by a linearly independent triple. -/
def IsFullRankLattice (L : AddSubgroup (Fin 3 → ℝ)) : Prop :=
  ∃ v : Fin 3 → (Fin 3 → ℝ), LinearIndependent ℝ v ∧ L = AddSubgroup.closure (Set.range v)

/-- The set A of translation vectors tiles S up to null sets: distinct translates
of S meet in a Lebesgue null set, and the translates cover ℝ^3 up to a null set.
(S is a bounded measurable set of positive measure in the text; this predicate
does not itself require those properties.) -/
def TilesUpToNull (S A : Set (Fin 3 → ℝ)) : Prop :=
  (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      volume ((fun x => x + a) '' S ∩ (fun x => x + a') '' S) = 0) ∧
  volume ((⋃ a ∈ A, (fun x => x + a) '' S)ᶜ) = 0

/-- The thickening Omega = T + [0,1]^3 of a subset T of ℤ^3 inside ℝ^3. -/
def cubeThickening (T : Set (Fin 3 → ℤ)) : Set (Fin 3 → ℝ) :=
  {x | ∃ t ∈ T, ∃ c ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
    x = (fun i => ((t i : ℤ) : ℝ)) + c}

/-- Theorem 1.1, both items, for one common finite nonempty T in ℤ^3.
Item (i): T tiles ℤ^3, and no translation set A with A ⊕ T = ℤ^3 is invariant
under a subgroup of finite index. Item (ii): Omega = T + [0,1]^3 tiles ℝ^3 up to
null sets, and no such tiling has a translation set invariant under a lattice
of full rank. -/
theorem reading_tiling_thm_1_1 :
    ∃ T : Set (Fin 3 → ℤ), IsTranslationalTile T ∧
      ((∃ A : Set (Fin 3 → ℤ), SumDirect A T) ∧
        (∀ A : Set (Fin 3 → ℤ), SumDirect A T →
          ∀ H : AddSubgroup (Fin 3 → ℤ), H.index ≠ 0 →
            ¬ (∀ h ∈ H, (fun a => a + h) '' A = A))) ∧
      ((∃ A : Set (Fin 3 → ℝ), TilesUpToNull (cubeThickening T) A) ∧
        (∀ A : Set (Fin 3 → ℝ), TilesUpToNull (cubeThickening T) A →
          ∀ L : AddSubgroup (Fin 3 → ℝ), IsFullRankLattice L →
            ¬ (∀ l ∈ L, (fun a => a + l) '' A = A))) := sorry

/-- The text's statement that dimension three is the least lattice dimension for
item (i): in dimensions one and two, every translational tile of ℤ^d admits a
tiling whose translation set is invariant under a subgroup of finite index. -/
theorem reading_tiling_dim_three_least :
    ∀ d : ℕ, (d = 1 ∨ d = 2) →
      ∀ F : Set (Fin d → ℤ), IsTranslationalTile F →
        ∃ A : Set (Fin d → ℤ), SumDirect A F ∧
          ∃ H : AddSubgroup (Fin d → ℤ), H.index ≠ 0 ∧
            ∀ h ∈ H, (fun a => a + h) '' A = A := sorry

end ReaderC

/-
Ambiguities and choices.

1. "A ⊕ F = G" is read as: every g has exactly one pair (a, f) in A × F with
   a + f = g. Uniqueness is over pairs, which is the literal reading of
   "unique expression a + f".

2. "Translational tile": the text says a finite nonempty F is a tile if such
   an A exists. IsTranslationalTile also records finiteness and nonemptiness
   of F, as the text's definition does.

3. "Fully periodic": the text says the translation set A is invariant under a
   subgroup of finite index in G. I use AddSubgroup.index with the condition
   H.index ≠ 0, because Subgroup.index is 0 for infinite index. Invariance is
   the set equality (fun a => a + h) '' A = A for every h in H.

4. The Euclidean notions: a translation set A tiles a set S up to null sets if
   translates by distinct elements of A meet in a null set, and the union of
   the translates is co-null. The Lebesgue measure is volume on Fin 3 → ℝ.
   The text says that S is bounded, measurable, with positive measure; I did
   not add these as hypotheses, since they hold for Omega and the claim does
   not depend on them.

5. Full rank lattice: a subgroup generated by a linearly independent triple in
   ℝ^3 (over ℝ). This is the standard meaning of a lattice of full rank.

6. Lattice invariance: A + l = A for every l in L, written as
   image equality for each l.

7. "Item (i) of Theorem 1.1" is an existence claim plus a non-periodicity
   claim, and I stated the conjunction with the same T in both items, because
   the text uses one T for both. I wrote one theorem with a conjunction and
   did not split it into items.

8. The dimension statement: the text says "For lattice tilings, dimension three
   is the smallest possible dimension for this conclusion", citing Newman for
   Z and Bhattacharya for Z^2. I read it as: for d equal to one or two, every
   translational tile of ℤ^d admits a finite-index-periodic tiling, which is
   the content of the two cited results. "Lattice tilings" is read as tilings
   of the group ℤ^d. Dimensions four and above are not claimed by the text
   (the text's sentence about Greenfeld and Tao is cut off in the excerpt and
   is not formalized).

9. The statement of Theorem 1.1 uses ∃ T rather than a fixed T, as the text
   does. Also, the text's theorem is about ℤ^3 for item (i) and ℝ^3 for item
   (ii); the same T is used in both.

10. The cube [0,1]^3 is Set.Icc (0 : Fin 3 → ℝ) 1, which is the closed box in
    the product order. The translate of T is taken by the integer-to-real
    coercion of each coordinate.
-/
