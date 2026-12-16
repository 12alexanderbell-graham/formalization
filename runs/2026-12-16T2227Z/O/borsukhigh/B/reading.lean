import Mathlib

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
