import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of sparsecut, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0028Z/O/sparsecut/A/reading.lean

/-!
# Blind reading A of O73: near square-root-logarithmic integrality gaps for uniform sparsest cut

Everything below is written from the excerpt only. Vertices `[n]` are `Fin n`.
-/

namespace ReaderA

open Filter Real

/-- Symmetric nonnegative capacities `C = (c_ij)` on the unordered pairs of distinct vertices of
`[n]`. Stored as a function on ordered pairs; the diagonal is never used. -/
structure Capacities (n : ℕ) where
  c : Fin n → Fin n → ℝ
  symm : ∀ i j, i ≠ j → c i j = c j i
  nonneg : ∀ i j, i ≠ j → 0 ≤ c i j

variable {n : ℕ}

/-- The uniform sparsity of a cut `B`: `(∑_{i ∈ B, j ∉ B} c_ij) / (|B| (n - |B|))`, with
`n - |B|` written as `|[n] \ B|` (no natural-number subtraction). -/
noncomputable def sparsity (C : Capacities n) (B : Finset (Fin n)) : ℝ :=
  (∑ i ∈ B, ∑ j ∈ Bᶜ, C.c i j) / ((B.card : ℝ) * (Bᶜ.card : ℝ))

/-- `B` is an admissible cut: `∅ ≠ B ⊊ [n]`. -/
def IsCut (B : Finset (Fin n)) : Prop := B.Nonempty ∧ B ≠ Finset.univ

/-- `IsOPT C v`: `v = OPT(C) = min_{∅ ≠ B ⊊ [n]} sparsity C B`, i.e. `v` is attained by some
admissible `B` and is at most the sparsity of every admissible `B`. -/
def IsOPT (C : Capacities n) (v : ℝ) : Prop :=
  (∃ B, IsCut B ∧ sparsity C B = v) ∧ ∀ B, IsCut B → v ≤ sparsity C B

/-- A negative-type semimetric on `[n]`: `d(i,j) = |x_i - x_j|^2` for vectors `x_i` in a real
Hilbert space, satisfying all triangle inequalities. -/
def IsNegTypeSemimetric (d : Fin n → Fin n → ℝ) : Prop :=
  (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (x : Fin n → H), ∀ i j, d i j = ‖x i - x j‖ ^ 2) ∧
    ∀ i j k, d i k ≤ d i j + d j k

/-- `∑_{i<j} f(i,j)`. -/
def sumLt (f : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j ∈ Finset.Ioi i, f i j

/-- Feasible points of the Goemans--Linial relaxation. -/
def GLFeasible (d : Fin n → Fin n → ℝ) : Prop :=
  sumLt d = 1 ∧ IsNegTypeSemimetric d

/-- The Goemans--Linial objective `∑_{i<j} c_ij d(i,j)`. -/
def GLObjective (C : Capacities n) (d : Fin n → Fin n → ℝ) : ℝ :=
  sumLt (fun i j => C.c i j * d i j)

/-- `IsGL C v`: `v = GL(C)`, the minimum of the objective over feasible `d`, i.e. it is attained
and is a lower bound. -/
def IsGL (C : Capacities n) (v : ℝ) : Prop :=
  (∃ d, GLFeasible d ∧ GLObjective C d = v) ∧ ∀ d, GLFeasible d → v ≤ GLObjective C d

/-- Theorem 1.1. There are an absolute constant `c > 0` and capacity instances `C^(j)` on
`n_j → ∞` vertices, with `GL(C^(j)) > 0`, such that
`OPT(C^(j)) / GL(C^(j)) ≥ c √(log n_j) / (log log n_j)^3` for all sufficiently large `j`. -/
theorem reading_thm_1_1 :
    ∃ c : ℝ, 0 < c ∧ ∃ (nj : ℕ → ℕ) (C : ∀ j, Capacities (nj j)),
      Tendsto nj atTop atTop ∧
      (∀ j, ∃ g : ℝ, IsGL (C j) g ∧ 0 < g) ∧
      ∀ᶠ j in atTop, ∃ opt g : ℝ, IsOPT (C j) opt ∧ IsGL (C j) g ∧
        c * √(log (nj j)) / (log (log (nj j))) ^ 3 ≤ opt / g :=
  sorry

end ReaderA

/-
## Ambiguities and choices

* Capacities. "Symmetric nonnegative capacities on the unordered pairs of distinct vertices" is
  a real function on ordered pairs, symmetric and nonnegative off the diagonal; the diagonal is
  unconstrained and never enters (cut sums have `i ∈ B`, `j ∉ B`; `∑_{i<j}` skips `i = j`).
  Capacities are "arbitrary" (no regularity), as in the text.
* OPT. Minimum over `∅ ≠ B ⊊ [n]`; `n - |B|` is written as `|Bᶜ|` (real cast), so no natural
  subtraction. The denominator is positive for every admissible `B`, so the division is never by
  zero. The minimum exists only when `n ≥ 2`; rather than a function with a junk value I use the
  predicate `IsOPT C v` ("`v` is the minimum": attained and a lower bound), and the theorem
  asserts the existence of such `v` (which is unique when it exists). So the claim is never
  satisfied through a junk value.
* Negative-type semimetric. Literal: there exist a real Hilbert space `H` (a complete real inner
  product space, taken in `Type`) and points `x_i` with `d(i,j) = ‖x_i - x_j‖^2`, and all triangle
  inequalities `d(i,k) ≤ d(i,j) + d(j,k)` hold (for all `i,j,k`, including degenerate triples,
  which are automatic). Distinct points may have distance zero (no injectivity imposed).
  Symmetry, `d(i,i) = 0` and nonnegativity follow from the representation. No unit-norm
  constraint.
* GL. The minimum over `d` with `∑_{i<j} d(i,j) = 1`. Again written as a predicate `IsGL C v`
  ("`v` is the minimum: attained and a lower bound") instead of `sInf`, so that the claim does not
  depend on a junk value of an infimum of an empty or unattained set; the theorem asserts that
  this minimum exists. (It does exist for `n ≥ 2`: the feasible set is compact and nonempty.)
  `∑_{i<j}` is `∑_i ∑_{j ∈ Ioi i}` over `Fin n`.
* Theorem 1.1. "Capacity instances `C^(j)` on `n_j → ∞` vertices": a sequence `n_j` with
  `n_j → ∞` and `C^(j)` on `[n_j]`. "With `GL(C^(j)) > 0`" is read as holding for every `j`
  (in particular the minimum exists for every `j`); the ratio bound is required for all
  sufficiently large `j` (`∀ᶠ j in atTop`). The OPT and GL values are asserted to exist (and they
  are then unique).
* Junk avoidance in the bound: `log n_j` and `log log n_j` are positive once `n_j ≥ 3 > e`,
  which holds for all large `j` since `n_j → ∞`; so the eventual inequality never involves the
  junk values `log 0 = 0` or `log` of a nonpositive number, the square root is of a positive
  number, and `(log log n_j)^3 > 0` so the division is genuine. `opt / g` has `g > 0`.
* "The demand is one between every pair of distinct vertices" is built into the uniform
  denominator `|B| (n - |B|)` and the normalization `∑_{i<j} d(i,j) = 1`.
* The remark `GL(C) ≤ OPT(C)` and the ARV comparison are not stated (not requested).
-/

-- ===== reader B: runs/2026-12-02T0028Z/O/sparsecut/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0028Z/O/sparsecut/C/reading.lean

namespace ReaderC

open Filter Finset

/-!
Blind reading C of the uniform sparsest-cut excerpt (target O73).
The vertex set [n] = {1, ..., n} is modelled by `Fin n` (0-based).
Definitions are written from the excerpt: OPT(C), negative-type semimetrics,
GL(C), and Theorem 1.1 (the sequence form with GL > 0).
-/

/-- Symmetric nonnegative capacities on pairs of distinct vertices.
The diagonal values are unconstrained; they never enter a cut sum. -/
structure Capacity (n : ℕ) where
  c : Fin n → Fin n → ℝ
  symm : ∀ i j, c i j = c j i
  nonneg : ∀ i j, 0 ≤ c i j

/-- Crossing capacity of B: sum over ordered pairs (i, j) with i in B and j outside B.
Each unordered crossing pair is counted exactly once. -/
def cutSum {n : ℕ} (C : Capacity n) (B : Finset (Fin n)) : ℝ :=
  ∑ i ∈ B, ∑ j ∈ Bᶜ, C.c i j

/-- The ratio of the uniform sparsest-cut objective for the set B. -/
noncomputable def cutRatio {n : ℕ} (C : Capacity n) (B : Finset (Fin n)) : ℝ :=
  cutSum C B / ((B.card : ℝ) * ((n : ℝ) - (B.card : ℝ)))

/-- OPT(C): the minimum of `cutRatio` over nonempty proper subsets B.
Written as `sInf` of the set of values. For n ≥ 2 the index set is finite and
nonempty, so this `sInf` is the minimum. -/
noncomputable def OPT {n : ℕ} (C : Capacity n) : ℝ :=
  sInf {r | ∃ B : Finset (Fin n), B.Nonempty ∧ B ≠ Finset.univ ∧ r = cutRatio C B}

/-- A negative-type semimetric on Fin n: d(i,j) = |x_i - x_j|^2 for vectors x_i in some
real inner product space H, with d symmetric and satisfying the triangle inequality
for d itself (the excerpt says "satisfies all triangle inequalities"). -/
def IsNegTypeSemimetric {n : ℕ} (d : Fin n → Fin n → ℝ) : Prop :=
  (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (x : Fin n → H),
      ∀ i j, d i j = ‖x i - x j‖ ^ 2) ∧
  (∀ i j, d i j = d j i) ∧
  (∀ i j k, d i k ≤ d i j + d j k)

/-- Sum over unordered pairs i < j of a function of two vertices. -/
def pairSum {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, f i j

/-- GL(C): the infimum of sum_{i<j} c_ij d(i,j) over negative-type semimetrics d
with sum_{i<j} d(i,j) = 1. For n ≥ 2 the feasible set is nonempty (normalized cut
semimetric) and bounded below by 0, so this `sInf` is the minimum. -/
noncomputable def GLval {n : ℕ} (C : Capacity n) : ℝ :=
  sInf {v | ∃ d : Fin n → Fin n → ℝ, IsNegTypeSemimetric d ∧ pairSum d = 1 ∧
    v = pairSum (fun i j => C.c i j * d i j)}

/-- Theorem 1.1 of the excerpt. There are an absolute constant c > 0 and capacity
instances C^(j) on n_j → ∞ vertices with GL(C^(j)) > 0, such that
OPT/GL ≥ c sqrt(log n_j) / (log log n_j)^3 for all sufficiently large j.
The demand is one between every pair of distinct vertices (built into OPT). -/
theorem reading_O73_thm11 :
    ∃ c : ℝ, 0 < c ∧
      ∃ (n : ℕ → ℕ) (C : (j : ℕ) → Capacity (n j)),
        Tendsto n atTop atTop ∧
        (∀ j, 2 ≤ n j) ∧
        (∀ j, 0 < GLval (C j)) ∧
        ∀ᶠ j in atTop,
          c * Real.sqrt (Real.log ((n j : ℕ) : ℝ)) / (Real.log (Real.log ((n j : ℕ) : ℝ))) ^ 3
            ≤ OPT (C j) / GLval (C j) := by
  sorry

/-
Comment block: ambiguities and choices (reading C, O73).

1. Vertices: [n] = {1..n} is modelled by Fin n (0-based). No effect on the values.
2. Capacities: `Capacity n` is symmetric and nonnegative on all ordered pairs; diagonal values
   are unconstrained but never enter any cut sum (cuts only use i in B, j outside B).
3. OPT: a minimum over nonempty proper subsets, written as `sInf` of the set of ratios.
   The set is finite and nonempty when n ≥ 2. The theorem assumes 2 ≤ n j for all j, so
   OPT is never an `sInf` of an empty set. The denominator |B|(n - |B|) is computed in ℝ
   (no ℕ subtraction); it is positive for nonempty proper B.
4. Negative-type semimetric: the excerpt says d(i,j) = |x_i - x_j|^2 for vectors in a real
   Hilbert space and that d "satisfies all triangle inequalities". I read the triangle
   inequality literally for d itself, d(i,k) ≤ d(i,j) + d(j,k). I did not require
   d(i,j) > 0 for distinct i, j, since the excerpt says distinct points may have distance
   zero. The Hilbert space is an arbitrary real inner product space H in Type 0; the
   excerpt says finite configurations embed in R^n, which I did not encode, since it is a
   stated equivalent rather than part of the definition.
5. GL(C): the feasible set is nonempty for n ≥ 2 and the objective is ≥ 0 (c ≥ 0, d ≥ 0
   for negative-type semimetrics because d = squared norms), so `sInf` is the minimum and
   is not junk when the set is nonempty. "Sum_{i<j}" is written as sum over j in Ioi i.
6. Theorem 1.1: "capacity instances C^(j) on n_j → ∞ vertices" is written as a sequence
   n : ℕ → ℕ with Tendsto n atTop atTop, and C j : Capacity (n j). I added the constraint
   2 ≤ n j for every j (the excerpt does not say this). It is harmless for "n_j → ∞", since
   the sequence can be reindexed, but it is an extra restriction on the statement as written.
7. "GL(C^(j)) > 0" is stated for every j, as in the text. The ratio OPT/GL is then a genuine
   quotient. "For all sufficiently large j" is ∀ᶠ j in atTop, so the log log junk for small
   n is excluded.
8. The constant c: ∃ c > 0 before the sequence, as "there are an absolute constant c > 0 and
   instances" reads.
9. Real.sqrt and Real.log are the usual functions; the argument of log log is positive
   for the large j where the eventual claim is required. The ∀ᶠ clause avoids division
   by zero at the finitely many small j.
10. Names: `GL` is written as `GLval` to avoid clashing with Mathlib's notation.
-/

end ReaderC
