import Mathlib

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
