import Mathlib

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
