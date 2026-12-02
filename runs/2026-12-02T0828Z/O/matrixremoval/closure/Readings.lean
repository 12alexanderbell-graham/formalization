import Mathlib

/-! Target O, run 2026-12-02T0828Z: readers A, B, C of matrixremoval, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0828Z/O/matrixremoval/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0828Z/O/matrixremoval/B/reading.lean

open Classical
open scoped ENNReal

noncomputable section
namespace ReaderB

/-- Binary `n × n` matrices: `Matrix (Fin n) (Fin n) Bool` (`false` = 0, `true` = 1). -/
abbrev BMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) Bool

/-- `N_H(A)`: ordered copies of the `k × k` pattern `H` in `A`: pairs of strictly increasing
row choices `r` and column choices `c` (independent) with `A (r i) (c j) = H i j`. -/
def NH {k n : ℕ} (H : Matrix (Fin k) (Fin k) Bool) (A : BMat n) : ℕ :=
  Nat.card {rc : (Fin k → Fin n) × (Fin k → Fin n) //
    StrictMono rc.1 ∧ StrictMono rc.2 ∧ ∀ i j, A (rc.1 i) (rc.2 j) = H i j}

/-- `A` is `H`-free. -/
def IsFree {k n : ℕ} (H : Matrix (Fin k) (Fin k) Bool) (A : BMat n) : Prop := NH H A = 0

/-- Number of cells where `A` and `B` differ. -/
def diffCount {n : ℕ} (A B : BMat n) : ℕ :=
  (Finset.univ.filter fun rc : Fin n × Fin n => A rc.1 rc.2 ≠ B rc.1 rc.2).card

/-- The minimum number of changed cells over `H`-free `B`, as an infimum in `ℕ∞`
(equals `⊤` if there is no `H`-free matrix; otherwise it is attained). -/
def distCount {k n : ℕ} (H : Matrix (Fin k) (Fin k) Bool) (A : BMat n) : ℕ∞ :=
  ⨅ B : BMat n, ⨅ _ : IsFree H B, (diffCount A B : ℕ∞)

/-- `dist_H(A) = (1/n²) · min …`, in `ℝ≥0∞` (divide by `n²`; meant for `n ≥ 1`). -/
def distH {k n : ℕ} (H : Matrix (Fin k) (Fin k) Bool) (A : BMat n) : ℝ≥0∞ :=
  ((distCount H A : ℕ∞) : ℝ≥0∞) / ((n : ℝ≥0∞) ^ 2)

/-- The polynomial ordered binary matrix-removal conjecture for the fixed pattern `H`. -/
def PolyRemoval {k : ℕ} (H : Matrix (Fin k) (Fin k) Bool) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : BMat n,
      ENNReal.ofReal ε ≤ distH H A →
        c * ε ^ C * (n : ℝ) ^ (2 * k) ≤ (NH H A : ℝ)

/-! ## The pattern (indices are 1-based as in the excerpt) -/

/-- `η_b(a) = ⌊a / 2^(5-b)⌋ mod 2`, for `0 ≤ a < 32`, `1 ≤ b ≤ 5` (so `5 - b` is a true
difference). Returned as a `Bool` (`1 ↦ true`). -/
def eta (b a : ℕ) : Bool := decide ((a / 2 ^ (5 - b)) % 2 = 1)

/-- The anchor `S(u,v)` for `u, v ∈ [64]` (1-based): `η_{v-59}(u-33)` in the block
`33 ≤ u ≤ 64, 60 ≤ v ≤ 64` (the subtractions are then true differences), else `1[u ≠ v]`. -/
def S1 (u v : ℕ) : Bool :=
  if 33 ≤ u ∧ u ≤ 64 ∧ 60 ≤ v ∧ v ≤ 64 then eta (v - 59) (u - 33) else decide (u ≠ v)

/-- The pattern `H` of eq:pattern-definition, 1-based indices `u, v ∈ [66]`:
`[[S, e₁, e₂], [e₁ᵀ, 1, 0], [e₂ᵀ, 1, 1]]`. -/
def H1 (u v : ℕ) : Bool :=
  if u ≤ 64 ∧ v ≤ 64 then S1 u v
  else if u ≤ 64 ∧ v = 65 then decide (u = 1)
  else if u ≤ 64 ∧ v = 66 then decide (u = 2)
  else if u = 65 ∧ v ≤ 64 then decide (v = 1)
  else if u = 66 ∧ v ≤ 64 then decide (v = 2)
  else if u = 65 ∧ v = 65 then true
  else if u = 65 ∧ v = 66 then false
  else if u = 66 ∧ v = 65 then true
  else true

/-- `H` as a `66 × 66` binary matrix on `Fin 66` (index `i : Fin 66` stands for `i + 1`). -/
def Hpat : Matrix (Fin 66) (Fin 66) Bool := fun i j => H1 (i.1 + 1) (j.1 + 1)

/-- `n_h = (386 h + 2) 2^h`. -/
def nh (h : ℕ) : ℕ := (386 * h + 2) * 2 ^ h

/-- `ε_h = (386 h + 2)^(-2)`. -/
def epsh (h : ℕ) : ℝ := (((386 * h + 2 : ℕ) : ℝ) ^ 2)⁻¹

/-- Theorem 1.1 for this `H`: for every `h ≥ 1` there is a binary `n_h × n_h` matrix `A_h`
with `dist_H(A_h) ≥ ε_h` and `N_H(A_h) / n_h^132 ≤ ε_h 2^{-h}`. -/
theorem readingMain (h : ℕ) (hh : 1 ≤ h) :
    ∃ A : BMat (nh h),
      ENNReal.ofReal (epsh h) ≤ distH Hpat A ∧
      (NH Hpat A : ℝ) / ((nh h : ℝ) ^ 132) ≤ epsh h * ((2 : ℝ) ^ h)⁻¹ := sorry

/-- "Consequently, no positive constants `c, C` give a polynomial removal bound for this `H`." -/
theorem readingNoPolyRemoval : ¬ PolyRemoval Hpat := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES (reader B)

1. Matrices: `Matrix (Fin n) (Fin n) Bool`, `true` = 1. Rows/columns ordered by `Fin`.
2. Ordered copy: a pair `(r, c)` of `StrictMono` functions `Fin k → Fin n` with
   `A (r i) (c j) = H i j` for all i, j (independent row/column choices, zeros matched). Count is
   `Nat.card` of that subtype (finite: subtype of a Pi/Prod over finite types), so no infinite-set junk.
   Note k > n gives no strictly monotone maps, count 0.
3. dist_H: the min over H-free B is an `⨅` in `ℕ∞` (so `⊤`, not a junk 0, if no H-free matrix exists;
   for k ≥ 1, n ≥ 1 an H-free matrix exists: all-zero or all-one) and is thus a true min when attained.
   The division by `n²` is in `ℝ≥0∞`: `n ≥ 1` gives a nonzero finite denominator. "ε-far" is
   `ENNReal.ofReal ε ≤ distH`. For `n = 0` the division would be 0/0 = 0 (junk) but
   all uses have n ≥ 1 (the conjecture assumes `1 ≤ n`, and `nh h ≥ 1`).
4. Conjecture `PolyRemoval H`: ∃ c C > 0 with, for all n ≥ 1, all real ε ∈ (0,1), all A,
   `distH ≥ ε → c ε^C n^(2k) ≤ N_H(A)`. `ε^C` is `Real.rpow` with a positive base. C is a real
   exponent (the excerpt does not say integer). `n^(2k)` is a ℕ-power cast to ℝ.
5. Pattern: indices are 1-based in `S1`, `H1`; `Hpat i j = H1 (i+1) (j+1)`. η_b(a) = (a / 2^(5-b)) % 2 with
   ℕ floor division; (5 - b) is a true difference since 1 ≤ b ≤ 5 (b = v - 59 with 60 ≤ v ≤ 64),
   and u - 33 only evaluated for u ≥ 33, a ≤ 31. The entry is 1 iff the bit is 1. The "otherwise"
   case of S is `1[u ≠ v]` on all other (u, v) ∈ [64]², including the block
   `u ≤ 32` with `v ≥ 60`. The border: column 65 is e₁ in rows 1..64 (1 at row 1), column 66 is e₂ (1 at row 2);
   row 65 is e₁ᵀ (1 at column 1), row 66 is e₂ᵀ (1 at column 2); lower-right `P = [[1,0],[1,1]]`.
6. Theorem 1.1: `n_h = (386h+2)·2^h` natural; `ε_h = (386h+2)^(-2)` as the inverse of a real square.
   The ratio `N_H/n_h^132` is real division by a positive number (no junk) and `ε_h 2^{-h}` is
   `ε_h * (2^h)⁻¹`. Existence of `A_h` for every `h ≥ 1` (fixed H, universally over h).
7. "Consequently" is stated as `¬ PolyRemoval Hpat`, i.e. no c, C > 0 work for all n ≥ 1, ε ∈ (0,1), A.
-/

-- ===== reader C: runs/2026-12-02T0828Z/O/matrixremoval/C/reading.lean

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
