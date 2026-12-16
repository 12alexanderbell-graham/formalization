import Mathlib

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
