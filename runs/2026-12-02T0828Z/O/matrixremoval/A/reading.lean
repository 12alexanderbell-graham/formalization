import Mathlib

/-!
# Reader A: blind reading of O99, "Polynomial removal fails for ordered binary matrices"

Binary square matrices, ordered copies and the count `N_H(A)`, `H`-freeness, the normalized
distance `dist_H(A)`, the polynomial removal conjecture for a fixed pattern, the pattern `H` of
(eq:pattern-definition), Theorem 1.1 for it, and the failure of polynomial removal for it.
-/

open scoped ENNReal

namespace ReaderA

/-- A binary `n × n` matrix, entries in `{0, 1} = Fin 2`; rows and columns indexed by `Fin n`
(index `i` stands for `i + 1 ∈ [n]`, which preserves the orders). -/
abbrev BinMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) (Fin 2)

/-- An ordered copy of the `k × k` pattern `H` in `A`: strictly increasing row choices
`r_1 < ⋯ < r_k` and column choices `c_1 < ⋯ < c_k` with `A(r_i, c_j) = H(i, j)` for all `i, j`. -/
def IsOrderedCopy {k n : ℕ} (H : BinMat k) (A : BinMat n) (r c : Fin k → Fin n) : Prop :=
  StrictMono r ∧ StrictMono c ∧ ∀ i j, A (r i) (c j) = H i j

/-- `N_H(A)`: the number of ordered copies (pairs of row and column choices). The type is finite,
so `Nat.card` is the true count. -/
noncomputable def copyCount {k n : ℕ} (H : BinMat k) (A : BinMat n) : ℕ :=
  Nat.card {rc : (Fin k → Fin n) × (Fin k → Fin n) // IsOrderedCopy H A rc.1 rc.2}

/-- `A` is `H`-free if `N_H(A) = 0`. -/
def IsHFree {k n : ℕ} (H : BinMat k) (A : BinMat n) : Prop :=
  copyCount H A = 0

/-- Number of cells `(r, c) ∈ [n]²` where `A` and `B` differ. -/
def hamming {n : ℕ} (A B : BinMat n) : ℕ :=
  (Finset.univ.filter fun rc : Fin n × Fin n => A rc.1 rc.2 ≠ B rc.1 rc.2).card

/-- `dist_H(A) = (1/n²) min_{B H-free} |{(r,c) : A(r,c) ≠ B(r,c)}|`, computed in `ℝ≥0∞`:
the minimum is an infimum in `ℝ≥0∞` over the finite set of `H`-free `B` (it would be `⊤` only if no
`H`-free matrix exists), and the division is by `n² > 0` for `n ≥ 1`. -/
noncomputable def distH {k n : ℕ} (H : BinMat k) (A : BinMat n) : ℝ≥0∞ :=
  (⨅ (B : BinMat n) (_ : IsHFree H B), (hamming A B : ℝ≥0∞)) / ((n : ℝ≥0∞) ^ 2)

/-- The polynomial ordered binary matrix-removal conjecture for a fixed `k × k` pattern `H`:
there are `c_H, C_H > 0` such that for every `n ≥ 1`, every `0 < ε < 1` and every binary `n × n`
matrix `A`, `dist_H(A) ≥ ε` implies `N_H(A) ≥ c_H ε^{C_H} n^{2k}`. -/
def PolyRemoval {k : ℕ} (H : BinMat k) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : BinMat n,
      ENNReal.ofReal ε ≤ distH H A →
        c * ε ^ C * (n : ℝ) ^ (2 * k) ≤ (copyCount H A : ℝ)

/-! ## The pattern -/

/-- `s = 64`. -/
abbrev s : ℕ := 64

/-- `η_b(a) = ⌊a / 2^{5-b}⌋ mod 2` for `0 ≤ a < 32`, `1 ≤ b ≤ 5` (natural division is the floor;
`5 - b` is a true subtraction on the stated range `b ≤ 5`). -/
def eta (b a : ℕ) : ℕ := (a / 2 ^ (5 - b)) % 2

/-- The anchor `S` with the excerpt's 1-based indices `u, v ∈ [64]`:
`S(u,v) = η_{v-59}(u-33)` if `33 ≤ u ≤ 64` and `60 ≤ v ≤ 64`, and `S(u,v) = 1[u ≠ v]` otherwise.
(The subtractions are true subtractions in the first case.) -/
def S1 (u v : ℕ) : Fin 2 :=
  if 33 ≤ u ∧ u ≤ 64 ∧ 60 ≤ v ∧ v ≤ 64 then ⟨eta (v - 59) (u - 33), Nat.mod_lt _ (by norm_num)⟩
  else if u ≠ v then 1 else 0

/-- `S ∈ {0,1}^{[s] × [s]}` as a matrix indexed by `Fin s` (entry `(u, v)` is `S1 (u+1) (v+1)`). -/
def S : Matrix (Fin s) (Fin s) (Fin 2) := Matrix.of fun u v => S1 (u.val + 1) (v.val + 1)

/-- `e_1`, the first standard basis vector of length `s` (entry `1` at index `1`). -/
def e1 : Fin s → Fin 2 := fun u => if u.val + 1 = 1 then 1 else 0

/-- `e_2`, the second standard basis vector of length `s` (entry `1` at index `2`). -/
def e2 : Fin s → Fin 2 := fun u => if u.val + 1 = 2 then 1 else 0

/-- The body `P = [[1, 0], [1, 1]]`. -/
def P : Matrix (Fin 2) (Fin 2) (Fin 2) := !![1, 0; 1, 1]

/-- `k = s + 2 = 66`. -/
abbrev k : ℕ := s + 2

/-- The pattern `H = [[S, e_1, e_2], [e_1ᵀ, 1, 0], [e_2ᵀ, 1, 1]]` as a block matrix with blocks of
sizes `s` and `2`, reindexed to `Fin k` with the `S` block first. -/
def Hpat : BinMat k :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks S (Matrix.of fun u j => ![e1 u, e2 u] j)
      (Matrix.of fun i v => ![e1 v, e2 v] i) P)

example : k = 66 := rfl

-- sanity checks of the block layout (Lean indices are 0-based: Lean `i` is the excerpt's `i+1`)
example : Hpat 64 64 = 1 ∧ Hpat 64 65 = 0 ∧ Hpat 65 64 = 1 ∧ Hpat 65 65 = 1 := by decide
example : Hpat 0 64 = 1 ∧ Hpat 1 64 = 0 ∧ Hpat 1 65 = 1 ∧ Hpat 0 65 = 0 := by decide
example : Hpat 64 0 = 1 ∧ Hpat 64 1 = 0 ∧ Hpat 65 1 = 1 ∧ Hpat 65 0 = 0 := by decide
example : Hpat 0 0 = 0 ∧ Hpat 0 1 = 1 ∧ Hpat 32 59 = 0 ∧ Hpat 63 63 = 1 ∧ Hpat 33 63 = 1 ∧
    Hpat 33 59 = 0 ∧ Hpat 48 59 = 1 := by decide

/-! ## Theorem 1.1 -/

/-- `n_h = (386h + 2) 2^h`. -/
def nh (h : ℕ) : ℕ := (386 * h + 2) * 2 ^ h

/-- `ε_h = (386h + 2)^{-2}`. -/
noncomputable def εh (h : ℕ) : ℝ := ((386 * h + 2 : ℕ) : ℝ) ^ (-2 : ℤ)

/-- Theorem 1.1 for the pattern of (eq:pattern-definition): for every integer `h ≥ 1` there is a
binary `n_h × n_h` matrix `A_h` with `dist_H(A_h) ≥ ε_h` and `N_H(A_h) / n_h^{132} ≤ ε_h 2^{-h}`. -/
theorem reading_thm_1_1 (h : ℕ) (hh : 1 ≤ h) :
    ∃ A : BinMat (nh h),
      ENNReal.ofReal (εh h) ≤ distH Hpat A ∧
      (copyCount Hpat A : ℝ) / (nh h : ℝ) ^ 132 ≤ εh h * (2 : ℝ) ^ (-(h : ℤ)) := sorry

/-- "Consequently, no positive constants `c, C` give a polynomial removal bound for this fixed
`H`." -/
theorem reading_no_poly_removal : ¬ PolyRemoval Hpat := sorry

end ReaderA

/-
Ambiguities and choices.

1. Matrices. Binary `n × n` matrices are `Matrix (Fin n) (Fin n) (Fin 2)`; Lean index `i` stands for
   the excerpt's `i + 1 ∈ [n]`, an order isomorphism, so ordered copies, counts and distances are
   unchanged. Ordered copies are pairs of strictly increasing maps `r, c : Fin k → Fin n` with
   `A (r i) (c j) = H i j` for all `i, j` (zeros and ones both matched; row and column choices
   independent). `N_H(A)` is `Nat.card` of the finite subtype of such pairs (finite, so no junk).

2. dist_H. The minimum over `H`-free `B` is an infimum in `ℝ≥0∞` of the Hamming counts, so if there
   were no `H`-free `n × n` matrix the value would be `⊤` (honestly "infinitely far"), not a junk 0;
   for `k ≥ 1` a constant matrix avoiding some entry of `H` is `H`-free, so the infimum is the true
   minimum of a nonempty finite set. The division by `n²` is in `ℝ≥0∞`; every statement uses
   `n ≥ 1`, so the divisor is a positive finite number (the `n = 0` value is unused).
   "dist_H(A) ≥ ε" is `ENNReal.ofReal ε ≤ distH H A` (with `ε > 0` this is the real inequality).

3. Conjecture. For a fixed `k × k` `H`: `∃ c C > 0` such that for all `n ≥ 1`, all real
   `0 < ε < 1`, all `A`, `dist_H(A) ≥ ε → N_H(A) ≥ c ε^C n^{2k}`. `ε^C` is `Real.rpow` with
   positive base; `n^{2k}` is a natural power. Constants are reals.

4. Pattern. `s = 64`, `k = s + 2 = 66`. `η_b(a) = ⌊a / 2^{5-b}⌋ mod 2` via natural division (floor)
   and `% 2`. `S` is defined on the excerpt's 1-based indices `u, v ∈ [64]` exactly as written:
   `η_{v-59}(u-33)` when `33 ≤ u ≤ 64` and `60 ≤ v ≤ 64` (so `v - 59 ∈ [1,5]`, `u - 33 ∈ [0,31]`,
   true subtractions), else `1[u ≠ v]`. `e_1, e_2` are the first two standard basis vectors of
   length `s` (1-based positions 1 and 2), with entries in `{0,1}` (the excerpt places them in
   `ℝ^s`; only their 0/1 entries are used in the binary matrix `H`). `H` is the block matrix
   `[[S, e_1, e_2], [e_1ᵀ, 1, 0], [e_2ᵀ, 1, 1]]`, built with `Matrix.fromBlocks S (col e_1 e_2)
   (rows e_1ᵀ, e_2ᵀ) P`, `P = [[1,0],[1,1]]`, then reindexed so the `S` block takes rows and
   columns `1..64` and the extra rows/columns are `65, 66` in that order.

5. Theorem 1.1. Stated for this specific `H` (the excerpt's "there is a fixed H" is witnessed by
   the pattern of Section 2, as the brief asks). For every natural `h ≥ 1`: `n_h = (386h+2)2^h`
   (natural number), `ε_h = (386h+2)^{-2}` as a real `zpow` of a positive base, and a matrix
   `A_h : BinMat n_h` with both inequalities. `N_H(A_h)/n_h^{132}` is a real division by a positive
   number; `2^{-h}` is a real `zpow`. `132 = 2k`.

6. "Consequently, no positive constants c, C give a polynomial removal bound for this fixed H" is
   `¬ PolyRemoval Hpat`, the negation of the conjecture for this `H`.
-/
