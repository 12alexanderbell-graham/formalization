import Mathlib

/-!
# Reader C, O99: polynomial removal fails for ordered binary matrices

Only the excerpt `matrixremoval/sources/excerpts.tex` was used.
The reading theorems carry `sorry`; all definitions are complete.
-/

noncomputable section

namespace ReaderC

/-! ### Binary matrices, ordered copies, and distance -/

/-- A binary matrix is `Matrix (Fin n) (Fin n) Bool`, with `true` for `1` and `false` for `0`. -/
abbrev BinMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) Bool

/-- `N_H(A)`: the number of ordered copies of the `k × k` pattern `H` in the `n × n` matrix `A`.
An ordered copy is a pair of strictly increasing maps `r, c : Fin k → Fin n` with
`A (r i) (c j) = H i j` for all `i, j`. The set is finite, so `Set.ncard` is the true count. -/
def copiesOrd {k n : ℕ} (H : Matrix (Fin k) (Fin k) Bool) (A : BinMat n) : ℕ :=
  Set.ncard {rc : (Fin k → Fin n) × (Fin k → Fin n) |
    StrictMono rc.1 ∧ StrictMono rc.2 ∧ ∀ i j, A (rc.1 i) (rc.2 j) = H i j}

/-- `A` is `H`-free when `N_H(A) = 0`. -/
def IsHFree {k n : ℕ} (H : Matrix (Fin k) (Fin k) Bool) (A : BinMat n) : Prop :=
  copiesOrd H A = 0

/-- The number of cells where `A` and `B` differ. -/
def cellDiff {n : ℕ} (A B : BinMat n) : ℕ :=
  (Finset.univ.filter (fun rc : Fin n × Fin n => A rc.1 rc.2 ≠ B rc.1 rc.2)).card

/-- `dist_H(A) = (1 / n²) · min_{B H-free} |{(r,c) : A(r,c) ≠ B(r,c)}|`.
The minimum is over all `n × n` binary matrices `B` (every cell may change, in either direction).
The minimum is `sInf` in `ℕ` over a nonempty set: an `H`-free matrix always exists, since the
zero matrix is `H`-free if `H` has a `1`, and the all-ones matrix is `H`-free if `H` has no `1`
(then it has no zeros to match). So `sInf` is the true minimum, not the empty-set value `0`.
The division by `n²` is by `n²`, which is nonzero for `n ≥ 1`; for `n = 0` the matrix has no
cells and the value is set to `0` by Lean's convention (the theorems only use `n ≥ 1`). -/
def minDiff {k n : ℕ} (H : Matrix (Fin k) (Fin k) Bool) (A : BinMat n) : ℕ :=
  sInf ((fun B : BinMat n => cellDiff A B) '' {B : BinMat n | IsHFree H B})

def distH {k n : ℕ} (H : Matrix (Fin k) (Fin k) Bool) (A : BinMat n) : ℝ :=
  (minDiff H A : ℝ) / ((n : ℝ) * (n : ℝ))

/-! ### The pattern of eq:pattern-definition -/

/-- The anchor `S ∈ {0,1}^{[64] × [64]}`, indexed by `u, v ∈ [64] = {1, ..., 64}`.
The inputs are the 1-based indices `u, v` (so `u = i + 1` for `i : Fin 64`).
`S(u,v) = η_{v-59}(u-33)` when `33 ≤ u ≤ 64` and `60 ≤ v ≤ 64`, and `1[u ≠ v]` otherwise.
Here `η_b(a) = ⌊a / 2^{5-b}⌋ mod 2`. Natural subtraction `v - 59` and `u - 33` occur only in the
branch where the arguments are in range (`1 ≤ v - 59 ≤ 5`, `0 ≤ u - 33 ≤ 31`), so they are not
truncated. -/
def etaB (b a : ℕ) : Bool :=
  decide ((a / 2 ^ (5 - b)) % 2 = 1)

def anchorS (u v : ℕ) : Bool :=
  if 33 ≤ u ∧ u ≤ 64 ∧ 60 ≤ v ∧ v ≤ 64 then etaB (v - 59) (u - 33) else decide (u ≠ v)

/-- The body `P = [[1,0],[1,1]]`, the lower-right `2 × 2` block of `H`. -/
def bodyP : Matrix (Fin 2) (Fin 2) Bool :=
  fun i j => !(i.val = 0 && j.val = 1)

/-- The fixed `66 × 66` pattern `H` of eq:pattern-definition, with blocks
`[[S, e_1, e_2], [e_1^T, 1, 0], [e_2^T, 1, 1]]` (`S` is `64 × 64`, `e_1, e_2` are the first two
standard basis vectors of `ℝ^64`, indexed from `0`). Indices `i, j : Fin 66`. For `i, j < 64`
the entry is `S(i+1, j+1)`. Column `64` (block `e_1`) is `1` exactly at row `0`, column `65`
(block `e_2`) is `1` exactly at row `1`. Row `64` (block `e_1^T`) is `1` exactly at column `0`,
with `H(64,64) = 1` and `H(64,65) = 0`. Row `65` (block `e_2^T`) is `1` exactly at column `1`,
with `H(65,64) = 1` and `H(65,65) = 1`. -/
def patternH : Matrix (Fin 66) (Fin 66) Bool := fun i j =>
  if i.val < 64 ∧ j.val < 64 then anchorS (i.val + 1) (j.val + 1)
  else if i.val < 64 ∧ j.val = 64 then decide (i.val = 0)
  else if i.val < 64 ∧ j.val = 65 then decide (i.val = 1)
  else if i.val = 64 ∧ j.val < 64 then decide (j.val = 0)
  else if i.val = 64 ∧ j.val = 64 then true
  else if i.val = 64 ∧ j.val = 65 then false
  else if i.val = 65 ∧ j.val < 64 then decide (j.val = 1)
  else if i.val = 65 ∧ j.val = 64 then true
  else true

/-! ### Polynomial removal and the theorems -/

/-- The polynomial removal bound for a fixed pattern `H` of size `k`:
there are constants `c, C > 0` such that for every `n ≥ 1`, every `0 < ε < 1` and every
`n × n` binary matrix `A` with `dist_H(A) ≥ ε`, `N_H(A) ≥ c ε^C n^{2k}`. -/
def PolyRemoval {k : ℕ} (H : Matrix (Fin k) (Fin k) Bool) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : BinMat n,
      ε ≤ distH H A → c * ε ^ C * (n : ℝ) ^ (2 * k) ≤ (copiesOrd H A : ℝ)

/-- The polynomial ordered binary matrix-removal conjecture: for each fixed `H` there are
constants `c_H, C_H > 0` with the bound of `PolyRemoval H`. -/
def PolyRemovalConjecture : Prop :=
  ∀ (k : ℕ) (H : Matrix (Fin k) (Fin k) Bool), PolyRemoval H

/-- Theorem 1.1 for the pattern `H = patternH`: for every integer `h ≥ 1`, with
`n_h = (386h + 2) 2^h` and `ε_h = (386h + 2)^{-2}`, there is an `n_h × n_h` binary matrix `A_h`
with `dist_H(A_h) ≥ ε_h` and `N_H(A_h) / n_h^{132} ≤ ε_h 2^{-h}`. -/
theorem reading_thm1_1 :
    ∀ h : ℕ, 1 ≤ h →
      ∃ A : BinMat ((386 * h + 2) * 2 ^ h),
        (1 : ℝ) / ((386 * h + 2 : ℕ) : ℝ) ^ 2 ≤ distH patternH A ∧
        (copiesOrd patternH A : ℝ) / (((386 * h + 2) * 2 ^ h : ℕ) : ℝ) ^ (132 : ℕ) ≤
          (1 : ℝ) / ((386 * h + 2 : ℕ) : ℝ) ^ 2 * (1 / (2 : ℝ) ^ h) := by
  sorry

/-- "Consequently, no positive constants `c, C` give a polynomial removal bound for this fixed
`H`": the negation of `PolyRemoval patternH`. -/
theorem reading_consequently :
    ¬ PolyRemoval patternH := by
  sorry

end ReaderC

/-
## Ambiguities and choices (Reader C, O99)

1. **Binary matrices.** An `n × n` binary matrix is `Matrix (Fin n) (Fin n) Bool` (`true` is 1).
   The pattern `H` has size `k` and is `Matrix (Fin k) (Fin k) Bool`; the theorems use `k = 66`.
2. **Ordered copies.** `copiesOrd H A` counts pairs `(r, c)` of strictly increasing maps
   `Fin k → Fin n` with `A (r i) (c j) = H i j` for all `i, j`. Zeros and ones both match. The
   count is over the finite set of pairs, so `Set.ncard` is the true count.
3. **H-free.** `IsHFree H A` means `copiesOrd H A = 0`.
4. **Distance.** `distH H A = sInf {cellDiff A B : B H-free} / (n · n)`. The `sInf` is over a
   nonempty subset of `ℕ`, so it is the true minimum. A `H`-free matrix always exists (zero matrix
   if `H` has a one, all-ones matrix if `H` has no one). The division is by `n · n`, nonzero for
   `n ≥ 1`. For `n = 0` the division by zero gives `0` (Lean convention); no theorem uses it.
5. **Every cell may change.** The minimum ranges over all `n × n` binary matrices `B`, so a cell
   can change from `0` to `1` or from `1` to `0`.
6. **The pattern.** Indices are `Fin 66` in place of the excerpt's `[66] = {1, ..., 66}`.
   For the anchor `S` I use 1-based `u, v ∈ {1, ..., 64}` as the inputs to `anchorS`, so the
   `Fin 64` index `i` is passed as `i + 1`. The excerpt's index conditions `33 ≤ u ≤ 64` and
   `60 ≤ v ≤ 64` are kept, and `η_b(a) = ⌊a / 2^{5-b}⌋ mod 2` is `etaB b a`.
   `e_1` and `e_2` are the first two basis vectors of `ℝ^64`, so `e_1` is at excerpt index `1`
   (Lean index `0`) and `e_2` at excerpt index `2` (Lean index `1`).
   The block layout is `[[S, e_1, e_2], [e_1^T, 1, 0], [e_2^T, 1, 1]]`, matching
   eq:pattern-definition. The body `P = [[1,0],[1,1]]` is defined as `bodyP` (false only at
   position `(0,1)`). It is not used in the theorems; `patternH` is what the theorems use.
7. **Natural subtraction.** `v - 59` and `u - 33` occur only inside the branch where the
   arguments are in range, and `5 - b` only for `b ≤ 5`, so none is truncated.
8. **Polynomial removal.** `PolyRemoval H` uses real `c, C > 0`, the real power `ε ^ C` with
   `ε > 0`, and the bound `c ε^C n^{2k}` with natural exponent `2k`. The conjecture quantifies over
   every `k` and every `H`. The bound holds for every `n ≥ 1` and every `0 < ε < 1`.
9. **Theorem 1.1.** For every `h ≥ 1`, `n_h = (386h+2) 2^h` as a natural number, and
   `ε_h = (386h+2)^{-2}` written as `1 / (386h+2)^2`. The two inequalities are
   `dist_H(A_h) ≥ ε_h` and `N_H(A_h) / n_h^{132} ≤ ε_h 2^{-h}` with `2^{-h}` written as `1 / 2^h`.
   Both are real division, and `n_h ≥ 1` so `n_h^{132} ≠ 0`.
10. **"Consequently".** The statement `¬ PolyRemoval patternH` is the negation of the bound for
    this fixed `H`, namely that no positive `c, C` work.
-/
