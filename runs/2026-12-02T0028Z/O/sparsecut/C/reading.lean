import Mathlib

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
