import Mathlib

/-! Blind readings A, B, C of Corollary cor:higher-dimensions (code unchanged; only `import Mathlib` hoisted). -/

-- ===== reader A =====

/-!
Blind reading A of Corollary cor:higher-dimensions ("A nine-dimensional counterexample to
Borsuk's covering assertion", conclusion.tex lines 15-26):

  "For every integer d ≥ 9, there is a compact subset of ℝ^d of diameter √2 that cannot be
   covered by d+1 subsets of strictly smaller diameter."
-/

namespace ReaderHA

open scoped ENNReal

/-- The model of `ℝ^d`: Mathlib's `EuclideanSpace ℝ (Fin d)` (functions `Fin d → ℝ`, with the
product topology, which is the Euclidean topology). The metric used for diameters is NOT taken
from the instance: it is written out by hand in `eucDist` below. -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Euclidean distance on `ℝ^d`, written out: `√(∑ᵢ (xᵢ - yᵢ)²)`. Always a finite real `≥ 0`.
(For `d = 0` it is `0`; irrelevant here since `d ≥ 9`.) -/
noncomputable def eucDist {d : ℕ} (x y : Rd d) : ℝ :=
  Real.sqrt (∑ i, (x.ofLp i - y.ofLp i) ^ 2)

/-- Diameter of a subset of `ℝ^d`, valued in `[0, ∞]`: the supremum of the Euclidean distances
between pairs of its points.
Degenerate cases:
* empty set: `0` (supremum over nothing in `ℝ≥0∞`);
* a single point: `0`;
* unbounded set: `∞` (NOT the junk `0` of `Metric.diam`), so an unbounded piece never has
  diameter strictly smaller than `√2`.
The source only speaks of diameters of a compact set and of its covering pieces; using an
`ℝ≥0∞`-valued supremum makes the value the honest one in every case. -/
noncomputable def diamE {d : ℕ} (S : Set (Rd d)) : ℝ≥0∞ :=
  ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal (eucDist x y)

/-- "`K` can be covered by `n` subsets of diameter strictly less than `δ`": there is a family of
`n` subsets of `ℝ^d` (indexed by `Fin n`), each of diameter `< δ`, whose union contains `K`.
Pieces are arbitrary subsets of the ambient `ℝ^d` (intersecting them with `K` only lowers
diameters, so this is equivalent to pieces inside `K`). Pieces may be empty or repeat, so
"covered by `n` subsets" here means "by at most `n` nonempty subsets"; this is the reading that
makes the non-coverability claim strongest. Unbounded pieces have diameter `∞` and never count. -/
def CoverableBy {d : ℕ} (K : Set (Rd d)) (n : ℕ) (δ : ℝ≥0∞) : Prop :=
  ∃ A : Fin n → Set (Rd d), K ⊆ ⋃ i, A i ∧ ∀ i, diamE (A i) < δ

/-- Corollary cor:higher-dimensions. For every integer `d ≥ 9` there is a compact `K ⊆ ℝ^d` with
diameter exactly `√2` which is not covered by any `d+1` subsets each of diameter strictly
smaller than the diameter of `K` (= `√2`). -/
theorem reading_higher :
    ∀ d : ℕ, 9 ≤ d →
      ∃ K : Set (Rd d), IsCompact K ∧
        diamE K = ENNReal.ofReal (Real.sqrt 2) ∧
        ¬ CoverableBy K (d + 1) (diamE K) := sorry

/-
Ambiguities and choices.

1. ℝ^d and its metric. `EuclideanSpace ℝ (Fin d)` as the carrier and for the topology in
   `IsCompact` (product topology = Euclidean topology). The distance is spelled out by hand in
   `eucDist` as `√(∑ (xᵢ - yᵢ)²)`, so the Euclidean metric is explicit rather than inherited from
   an instance (it agrees with `dist` of the instance, cf. `EuclideanSpace.dist_eq`).

2. "integer d ≥ 9": `d : ℕ` with `9 ≤ d` (a dimension; negative integers are excluded by `≥ 9`).

3. "compact": Mathlib's `IsCompact` in `ℝ^d`. Compactness implies nonempty? No: `∅` is compact,
   but `diamE K = √2 > 0` forces `K` nonempty (at least two points), so no degenerate witness.

4. "of diameter √2": exact equality `diamE K = ofReal √2` in `ℝ≥0∞`. Since `K` is compact this
   value is finite and equals `Metric.diam K`; the `ℝ≥0∞` diameter avoids the junk `0` value of
   `Metric.diam` for unbounded sets (irrelevant for compact `K`, but uniform with the pieces).

5. "strictly smaller diameter": strictly smaller than the diameter of the set, written
   `diamE (A i) < diamE K`; combined with conjunct 4 this is `< √2`, matching Theorem 1.1's
   "diameter strictly less than √2".

6. "covered by d+1 subsets": a family `A : Fin (d+1) → Set ℝ^d` with `K ⊆ ⋃ i, A i`.
   - Subsets of ℝ^d rather than of K: equivalent (replace `A i` by `A i ∩ K`, diameter does not
     grow), and the ambient version is formally the stronger non-coverability statement.
   - Exactly vs at most d+1: pieces may be empty (diameter 0 < √2) and may repeat, so this
     covers "at most d+1"; the source's `b(Y)` ("least number of such subsets needed") reads
     the same way, and "cannot be covered by d+1" is then equivalent to `b(K) > d+1`.
   - Cover vs partition: covers (the source says they give the same number).
   - Unbounded pieces: diameter `∞`, never `< √2`; no junk loophole.

7. Diameter of pieces: same `diamE` (supremum of pairwise Euclidean distances in `[0,∞]`);
   empty piece → 0, singleton → 0, unbounded → ∞. The source includes empty pieces implicitly
   (a cover by fewer sets is a cover by d+1 sets); including them only strengthens the claim.
-/

end ReaderHA

-- ===== reader B =====

namespace ReaderHB

/-- R^d with its Euclidean (l2) metric. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- "Covered by d+1 subsets, each of diameter strictly less than r".
Pieces are indexed by `Fin (d+1)` (so *at most* d+1 nonempty pieces; a piece may be empty,
which is harmless since fewer pieces is a weaker cover).  Pieces are arbitrary subsets of R^d
(not required to lie in K; intersecting with K only shrinks diameters, so it is equivalent).
Diameter of a piece is the extended-real `Metric.ediam`: empty piece -> 0 (< r, allowed),
unbounded piece -> ⊤ (never < r, so unbounded pieces are excluded, no junk 0 value). -/
def CoverableBySmall (d : ℕ) (K : Set (Rd d)) (r : ENNReal) : Prop :=
  ∃ U : Fin (d + 1) → Set (Rd d), K ⊆ ⋃ i, U i ∧ ∀ i, Metric.ediam (U i) < r

/-- Corollary cor:higher-dimensions.  For K, `Metric.diam K = √2` is not junk because K is
compact, hence bounded; K is nonempty automatically since its diameter is √2 > 0. -/
theorem reading_higher :
    ∀ d : ℕ, 9 ≤ d → ∃ K : Set (Rd d),
      IsCompact K ∧ Metric.diam K = Real.sqrt 2 ∧
      ¬ CoverableBySmall d K (ENNReal.ofReal (Real.sqrt 2)) := sorry

/-
AMBIGUITIES AND CHOICES
1. R^d: `EuclideanSpace ℝ (Fin d)` (l2 norm, dist = sqrt of sum of squares). d : ℕ with 9 ≤ d.
2. "compact subset": `IsCompact K` in the metric topology (equivalently closed and bounded).
3. "diameter √2" of K: `Metric.diam K = √2`. Real-valued diam is junk (0) only for unbounded
   sets; K is compact so bounded, and √2 ≠ 0 forces K to have two points at distance √2.
4. "covered by d+1 subsets": a family indexed by `Fin (d+1)` of subsets of R^d with K ⊆ union.
   Exactly vs at most d+1: indexing by Fin (d+1) allows empty pieces and repeats, so this is
   "at most d+1". Non-coverability by at most d+1 is the stronger statement and matches the
   source (b(Y) > d+1 means no cover by d+1 pieces; the source's partition/cover remark makes
   exactness irrelevant).  Empty pieces are included (diam ∅ = 0 < √2).
5. Pieces subsets of R^d vs of K: equivalent, as above (U ∩ K has no larger diameter).
6. "strictly smaller diameter": `Metric.ediam (U i) < ENNReal.ofReal (√2)`.  Unbounded pieces
   have diam ⊤ and so do not count as small; with Metric.diam they would wrongly count as 0.
   Bounded pieces: Metric.ediam = ofReal (Metric.diam), so this is the literal reading.
7. Nothing about positive diameter of Y or b(Y) is needed; the corollary is stated directly.
-/

end ReaderHB

-- ===== reader C =====

/-!
Blind reading C of Corollary `cor:higher-dimensions` (sources/excerpts.tex, lines 44-48):
"For every integer d ≥ 9, there is a compact subset of ℝ^d of diameter √2 that cannot be
covered by d+1 subsets of strictly smaller diameter."

Modelling choices (see the comment block below the code for the full list):
* ℝ^d is `EuclideanSpace ℝ (Fin d)`, whose norm and metric are the Euclidean ones.
* Diameters are `Metric.ediam` (extended reals). For an unbounded set it is `⊤`, so an
  unbounded piece is never "of diameter < √2"; there is no junk value 0 as with `Metric.diam`.
  The empty set has `Metric.ediam ∅ = 0`, so empty pieces are allowed, as the source's
  "subsets" permits them.
* "Covered by d+1 subsets" is a family `P : Fin (d+1) → Set (EuclideanSpace ℝ (Fin d))`
  with `K ⊆ ⋃ i, P i`. Indexing by `Fin (d+1)` with possibly empty pieces gives the same
  condition as "at most d+1 subsets", and the pieces may lie anywhere in ℝ^d (equivalent to
  requiring them inside K, since intersecting with K does not increase diameters).
* "Strictly smaller diameter" is `Metric.ediam (P i) < ENNReal.ofReal (Real.sqrt 2)`.
* "Of diameter √2" is `Metric.ediam K = ENNReal.ofReal (Real.sqrt 2)`.
-/

namespace ReaderHC

/-- The Euclidean space ℝ^d. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- `K` can be covered by `d+1` pieces (indexed by `Fin (d+1)`, possibly empty, anywhere in
ℝ^d), each of extended diameter strictly less than `r`. Unbounded pieces have diameter `⊤`
and so never qualify. -/
def CoverableByFewer (d : ℕ) (K : Set (E d)) (r : ENNReal) : Prop :=
  ∃ P : Fin (d + 1) → Set (E d), K ⊆ ⋃ i, P i ∧ ∀ i, Metric.ediam (P i) < r

/-- Reading of Corollary `cor:higher-dimensions`: for every `d ≥ 9` there is a compact
`K ⊆ ℝ^d` of diameter exactly `√2` that is not `CoverableByFewer` than `√2`. -/
theorem reading_higher :
    ∀ d : ℕ, 9 ≤ d →
      ∃ K : Set (E d),
        IsCompact K ∧
        Metric.ediam K = ENNReal.ofReal (Real.sqrt 2) ∧
        ¬ CoverableByFewer d K (ENNReal.ofReal (Real.sqrt 2)) := by
  sorry

end ReaderHC

/-!
## Ambiguities and choices

1. Model of ℝ^d: `EuclideanSpace ℝ (Fin d)` (the Euclidean metric is its standard one). Any
   isometric model would give the same claim.
2. Diameter as `Metric.ediam` (in ℝ≥0∞), not `Metric.diam` (in ℝ). `Metric.diam` returns 0
   for unbounded sets, which would make an unbounded piece count as "smaller" than √2. With
   `ediam` an unbounded piece has value ⊤ and is excluded. For `K`, the equation
   `Metric.ediam K = ENNReal.ofReal √2` also forces `K` to be bounded.
3. Empty set: `Metric.ediam ∅ = 0`. Empty pieces are allowed, so "at most d+1" and "exactly
   d+1" coincide. The claim's K is nonempty automatically, since its diameter is √2 > 0.
4. "Covered by d+1 subsets": a `Fin (d+1)`-indexed family whose union contains K. Pieces need
   not be subsets of K, nor pairwise disjoint (covers vs partitions give the same number, as
   the introduction notes, so this is harmless). Restricting pieces to K would not change the
   claim.
5. "Strictly smaller diameter": strict `<` against the fixed value √2, not against
   `Metric.ediam K` as a relative quantity. Since `Metric.ediam K = √2` is part of the claim,
   the two readings agree.
6. Compactness: `IsCompact K` in the Euclidean topology of ℝ^d (equal to closed and bounded
   in finite dimensions).
7. Quantifier scope: `∀ d ≥ 9` is stated as `∀ d : ℕ, 9 ≤ d → ∃ K ...`, with K depending on d.
   I did not fix a uniform construction; the source does not either.
8. The source's "diameter √2" is the non-strict equality, and the conclusion uses the strict
   bound; both are as written. I did not restate Theorem 1.1, which the brief says is settled.
9. Not included: the introduction's remark that Borsuk's assertion in dimension 9 is only the
   d = 9 case of this corollary. The corollary is taken as the literal statement above.
-/
