import Mathlib

namespace ReaderB

open Finset

/-- Symmetric nonnegative capacities on the unordered pairs of distinct vertices of `[n]`.
Stored as a function on ordered pairs; the diagonal is never read. -/
structure Capacity (n : ℕ) where
  c : Fin n → Fin n → ℝ
  symm : ∀ i j, c i j = c j i
  nonneg : ∀ i j, 0 ≤ c i j

/-- Crossing capacity of `B`: sum over `i ∈ B`, `j ∉ B` (each unordered crossing pair once). -/
def crossing {n : ℕ} (C : Capacity n) (B : Finset (Fin n)) : ℝ :=
  ∑ i ∈ B, ∑ j ∈ Bᶜ, C.c i j

/-- The ratio inside the minimum of (eq:opt); the denominator is `|B| (n - |B|)` computed in `ℝ`. -/
noncomputable def cutRatio {n : ℕ} (C : Capacity n) (B : Finset (Fin n)) : ℝ :=
  crossing C B / ((B.card : ℝ) * ((n : ℝ) - (B.card : ℝ)))

/-- Admissible `B`: `∅ ≠ B ⊊ [n]`. -/
def IsProperCut {n : ℕ} (B : Finset (Fin n)) : Prop := B.Nonempty ∧ B ≠ Finset.univ

/-- The set of values whose least element is `OPT(C)`. -/
def optValues {n : ℕ} (C : Capacity n) : Set ℝ := {r | ∃ B : Finset (Fin n), IsProperCut B ∧ r = cutRatio C B}

/-- `v = OPT(C)`, written as "least element of the set of cut ratios" (no junk value for `n ≤ 1`). -/
def IsOPT {n : ℕ} (C : Capacity n) (v : ℝ) : Prop := IsLeast (optValues C) v

/-- Negative-type semimetric on `Fin n`: `d i j = ‖x i - x j‖^2` for some vectors, and all
triangle inequalities hold. (Vectors taken in `ℝ^n`, as the text says is without loss.) -/
def IsNegativeTypeSemimetric {n : ℕ} (d : Fin n → Fin n → ℝ) : Prop :=
  (∃ x : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j, d i j = ‖x i - x j‖ ^ 2) ∧
  ∀ i j k, d i k ≤ d i j + d j k

/-- The index set of unordered pairs `i < j`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)

/-- The set of values `∑_{i<j} c_ij d(i,j)` over feasible `d`. -/
def glValues {n : ℕ} (C : Capacity n) : Set ℝ :=
  {r | ∃ d : Fin n → Fin n → ℝ, IsNegativeTypeSemimetric d ∧
        ∑ p ∈ pairs n, d p.1 p.2 = 1 ∧ r = ∑ p ∈ pairs n, C.c p.1 p.2 * d p.1 p.2}

/-- `v = GL(C)`: least element of the set of feasible objective values. -/
def IsGL {n : ℕ} (C : Capacity n) (v : ℝ) : Prop := IsLeast (glValues C) v

/-- Theorem 1.1. The minima are named by `IsOPT`/`IsGL` (existence is part of the claim);
`n_j → ∞`, and the inequality is asserted for all large `j` (with `3 ≤ n j` stated so that
`log (log n j) > 0` and nothing is junk). -/
theorem readingTheorem1_1 :
    ∃ c : ℝ, 0 < c ∧ ∃ (n : ℕ → ℕ), Filter.Tendsto n Filter.atTop Filter.atTop ∧
      ∃ C : (j : ℕ) → Capacity (n j),
        ∀ᶠ j in Filter.atTop, ∃ opt gl : ℝ, IsOPT (C j) opt ∧ IsGL (C j) gl ∧ 0 < gl ∧
          3 ≤ n j ∧
          c * (Real.sqrt (Real.log (n j)) / (Real.log (Real.log (n j))) ^ 3) ≤ opt / gl := by
  sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES
* Capacities: a symmetric function on ordered pairs with nonnegative values; the diagonal is
  ignored everywhere (OPT sums over i in B, j not in B; GL over i<j).
* OPT: the text writes `min`. To avoid a junk value for n <= 1 (no admissible B) and to avoid
  Finset.inf'/sInf, OPT is the predicate `IsOPT C v := IsLeast (optValues C) v`. The denominator
  |B|(n-|B|) is computed with real casts, so no natural subtraction; it is positive for proper B.
* Negative-type: the text says vectors in "a real Hilbert space" and remarks every finite
  configuration realizes in R^n. I fix EuclideanSpace R (Fin n) (avoids quantifying over universes).
  Semimetric: d i i = 0 and symmetry follow from the norm form; the triangle inequality is stated
  for all triples.
* GL: also a min; same IsLeast device. The text asserts the feasible set has a minimum (compactness);
  the theorem therefore existentially asserts the least element exists (that is part of the claim,
  not a junk value). The constraint is sum_{i<j} d = 1.
* Theorem 1.1: "absolute constant c>0" and "instances C^(j) on n_j -> infinity vertices with
  GL(C^(j)) > 0": c, a sequence n with Tendsto n atTop atTop, and a dependent family C j : Capacity (n j).
  "For all sufficiently large j" is Filter.Eventually; inside I add 3 <= n j so that log log n_j is
  positive (the logs are real logs of numbers >= 3 and log n >= 1 > 0 there, so no junk).
  I state OPT/GL >= c sqrt(log n)/(log log n)^3 with division by gl > 0 only (0 < gl asserted).
  Natural log is used (a different base only changes c, for large n).
* The pairs i<j in GL are given by a filter on Fin n x Fin n.
-/
