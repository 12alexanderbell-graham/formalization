import Mathlib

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
