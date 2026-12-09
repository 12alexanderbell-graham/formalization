import Mathlib

/-!
# Pair spin `Q-1` on `U_Q ⊗ U_Q` is spanned by OpenAI's `pairCoefficient` vectors (all `Q`)

Closure for target O (Laughlin), run 2026-12-09T0428Z. OpenAI's frozen Laughlin statements take on
trust the formula `lem:pair`: the vectors `c_p(x,y) = OAI.Laughlin.pairCoefficient Q p x y` span the
pair-spin-`(Q-1)` subspace of `U_Q ⊗ U_Q`. This file proves it for every `Q ≥ 1` (so in particular
every `Q ≥ 2`), from the spin definition (no challenge module imported).

Setting (copied from reader A, `runs/2026-12-09T0428Z/O/laughlin/A/reading.lean`, and the probe
`probe/probe.py`): `U_Q = ℂ^{Q+1}`, `J₋ e_p = √((p+1)(Q-p)) e_{p+1}`, `J₊ = J₋ᴴ`,
`J_z = diag(Q/2 - p)`; on `U_Q ⊗ U_Q` (index `Fin (Q+1) × Fin (Q+1)`, Kronecker products)
`T = J ⊗ 1 + 1 ⊗ J` and `C2 = T_z² + (T₊T₋ + T₋T₊)/2`. `pairCoefficient` below is OpenAI's
definition restated character for character.

Main results:
* `C2_mulVec_pairVec`  : `C2 c_p = (Q-1)Q c_p` for all `Q, p` (step 1).
* `eigvec_eq_zero_of_boundary` : an eigenvector of `C2` vanishing on `{x=0} ∪ {y=Q}` is zero
  (step 2: `C2` is tridiagonal with nonzero off-diagonal entries inside each sector `x+y = s`).
* `eigenspace_eq_span` : `ker (C2 - (Q-1)Q) = span {c_p : p < 2Q-1}` (functions `Idx Q → ℂ`).
* `pairCoefficient_orthonormal` : `∑_{x,y} c_p c_q = δ_pq` (step 3, via `(1+X)^Q`).
* `pairSpinSub_eq_span`, `finrank_pairSpinSub`, `starProjection_pairSpinSub` : in
  `EuclideanSpace ℂ (Idx Q)`, the eigenspace is `span {c_p}`, has dimension `2Q-1`, and its
  orthogonal projector is `v ↦ ∑_p ⟪c_p, v⟫ c_p`, i.e. `∑_p |c_p⟩⟨c_p|`.

Not done here: connecting these names to reader A's `N`-particle `pairCasimir`/`pairProj` (sites
`i, j` of `Fin N → Fin (Q+1)`) and to OpenAI's `pairAmplitude`/`energy`; that is a separate step.
-/

namespace TargetO.LaughlinPairSpin

open Matrix
open scoped Kronecker

set_option linter.deprecated false

noncomputable section

/-- index set of the two-particle space `U_Q ⊗ U_Q` (product basis `e_x ⊗ e_y`). -/
abbrev Idx (Q : ℕ) := Fin (Q + 1) × Fin (Q + 1)

def Jminus (Q : ℕ) : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ :=
  fun p' p => if (p' : ℕ) = (p : ℕ) + 1 then
    ((Real.sqrt (((p : ℝ) + 1) * ((Q : ℝ) - (p : ℝ))) : ℝ) : ℂ) else 0

def Jplus (Q : ℕ) : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ := (Jminus Q)ᴴ

def Jz (Q : ℕ) : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ :=
  Matrix.diagonal fun p => (Q : ℂ) / 2 - (p : ℂ)

def Tz (Q : ℕ) : Matrix (Idx Q) (Idx Q) ℂ := Jz Q ⊗ₖ (1 : Matrix _ _ ℂ) + (1 : Matrix _ _ ℂ) ⊗ₖ Jz Q
def Tp (Q : ℕ) : Matrix (Idx Q) (Idx Q) ℂ := Jplus Q ⊗ₖ (1 : Matrix _ _ ℂ) + (1 : Matrix _ _ ℂ) ⊗ₖ Jplus Q
def Tm (Q : ℕ) : Matrix (Idx Q) (Idx Q) ℂ := Jminus Q ⊗ₖ (1 : Matrix _ _ ℂ) + (1 : Matrix _ _ ℂ) ⊗ₖ Jminus Q

def C2 (Q : ℕ) : Matrix (Idx Q) (Idx Q) ℂ :=
  Tz Q * Tz Q + (1 / 2 : ℂ) • (Tp Q * Tm Q + Tm Q * Tp Q)

/-- lowering amplitude `a_n = √((n+1)(Q-n))`. -/
def amp (Q n : ℕ) : ℝ := Real.sqrt (((n : ℝ) + 1) * ((Q : ℝ) - (n : ℝ)))

lemma sum_fin_ite_val {Q : ℕ} (n : ℕ) (f : Fin (Q + 1) → ℂ) :
    (∑ j : Fin (Q + 1), if (j : ℕ) = n then f j else 0) =
      if h : n < Q + 1 then f ⟨n, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (Fin.ext hb')
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hj
    omega

lemma Jminus_mulVec (Q : ℕ) (u : Fin (Q + 1) → ℂ) (i : Fin (Q + 1)) :
    (Jminus Q *ᵥ u) i =
      if h : 0 < (i : ℕ) then (amp Q (i - 1) : ℂ) * u ⟨i - 1, by omega⟩ else 0 := by
  simp only [mulVec, dotProduct, Jminus]
  have : ∀ j : Fin (Q + 1), ((if (i : ℕ) = (j : ℕ) + 1 then
      ((Real.sqrt (((j : ℝ) + 1) * ((Q : ℝ) - (j : ℝ))) : ℝ) : ℂ) else 0) * u j) =
      if (j : ℕ) = (i : ℕ) - 1 ∧ 0 < (i : ℕ) then (amp Q j : ℂ) * u j else 0 := by
    intro j
    by_cases h : (i : ℕ) = (j : ℕ) + 1
    · rw [if_pos h, if_pos (by omega), amp]
    · rw [if_neg h, if_neg (by omega), zero_mul]
  simp_rw [this]
  by_cases hi : 0 < (i : ℕ)
  · simp only [hi, and_true, dif_pos]
    rw [sum_fin_ite_val (i - 1) (fun j => (amp Q j : ℂ) * u j), dif_pos (by omega)]
  · simp [hi]

lemma Jplus_mulVec (Q : ℕ) (u : Fin (Q + 1) → ℂ) (i : Fin (Q + 1)) :
    (Jplus Q *ᵥ u) i =
      if h : (i : ℕ) < Q then (amp Q i : ℂ) * u ⟨i + 1, by omega⟩ else 0 := by
  simp only [mulVec, dotProduct, Jplus, Jminus, conjTranspose_apply]
  have : ∀ j : Fin (Q + 1), (star (if (j : ℕ) = (i : ℕ) + 1 then
      ((Real.sqrt (((i : ℝ) + 1) * ((Q : ℝ) - (i : ℝ))) : ℝ) : ℂ) else 0) * u j) =
      if (j : ℕ) = (i : ℕ) + 1 then (amp Q i : ℂ) * u j else 0 := by
    intro j
    by_cases h : (j : ℕ) = (i : ℕ) + 1
    · rw [if_pos h, if_pos h, amp, Complex.star_def, Complex.conj_ofReal]
    · rw [if_neg h, if_neg h, star_zero, zero_mul]
  simp_rw [this]
  rw [sum_fin_ite_val (i + 1) (fun j => (amp Q i : ℂ) * u j)]
  by_cases hi : (i : ℕ) < Q
  · rw [dif_pos (by omega), dif_pos hi]
  · rw [dif_neg (by omega), dif_neg hi]

lemma Jz_mulVec (Q : ℕ) (u : Fin (Q + 1) → ℂ) (i : Fin (Q + 1)) :
    (Jz Q *ᵥ u) i = ((Q : ℂ) / 2 - (i : ℂ)) * u i := by
  simp [Jz, mulVec_diagonal]

lemma kron_one_mulVec {Q : ℕ} (A : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) (v : Idx Q → ℂ)
    (x y : Fin (Q + 1)) :
    ((A ⊗ₖ (1 : Matrix _ _ ℂ)) *ᵥ v) (x, y) = (A *ᵥ fun x' => v (x', y)) x := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma one_kron_mulVec {Q : ℕ} (A : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) (v : Idx Q → ℂ)
    (x y : Fin (Q + 1)) :
    (((1 : Matrix _ _ ℂ) ⊗ₖ A) *ᵥ v) (x, y) = (A *ᵥ fun y' => v (x, y')) y := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma Tz_mulVec (Q : ℕ) (v : Idx Q → ℂ) (x y : Fin (Q + 1)) :
    (Tz Q *ᵥ v) (x, y) = ((Q : ℂ) - x - y) * v (x, y) := by
  rw [Tz, add_mulVec, Pi.add_apply, kron_one_mulVec, one_kron_mulVec, Jz_mulVec, Jz_mulVec]
  ring

lemma Tm_mulVec (Q : ℕ) (v : Idx Q → ℂ) (x y : Fin (Q + 1)) :
    (Tm Q *ᵥ v) (x, y) =
      (if h : 0 < (x : ℕ) then (amp Q (x - 1) : ℂ) * v (⟨x - 1, by omega⟩, y) else 0) +
      (if h : 0 < (y : ℕ) then (amp Q (y - 1) : ℂ) * v (x, ⟨y - 1, by omega⟩) else 0) := by
  rw [Tm, add_mulVec, Pi.add_apply, kron_one_mulVec, one_kron_mulVec, Jminus_mulVec,
    Jminus_mulVec]

lemma Tp_mulVec (Q : ℕ) (v : Idx Q → ℂ) (x y : Fin (Q + 1)) :
    (Tp Q *ᵥ v) (x, y) =
      (if h : (x : ℕ) < Q then (amp Q x : ℂ) * v (⟨x + 1, by omega⟩, y) else 0) +
      (if h : (y : ℕ) < Q then (amp Q y : ℂ) * v (x, ⟨y + 1, by omega⟩) else 0) := by
  rw [Tp, add_mulVec, Pi.add_apply, kron_one_mulVec, one_kron_mulVec, Jplus_mulVec,
    Jplus_mulVec]


lemma amp_sq (Q n : ℕ) (h : n ≤ Q) :
    (amp Q n : ℂ) * (amp Q n : ℂ) = ((n : ℂ) + 1) * ((Q : ℂ) - (n : ℂ)) := by
  rw [← Complex.ofReal_mul, amp, Real.mul_self_sqrt]
  · push_cast; ring
  · have : (n : ℝ) ≤ Q := by exact_mod_cast h
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith

/-- diagonal entry of the Casimir in the product basis -/
def dd (Q : ℕ) (x y : ℕ) : ℂ := (Q : ℂ) ^ 2 + Q - Q * ((x : ℂ) + y) + 2 * (x : ℂ) * y

lemma C2_mulVec_apply (Q : ℕ) (v : Idx Q → ℂ) (x y : Fin (Q + 1)) :
    (C2 Q *ᵥ v) (x, y) = dd Q x y * v (x, y) +
      (if h : (x : ℕ) < Q ∧ 0 < (y : ℕ) then
        (amp Q x : ℂ) * (amp Q (y - 1) : ℂ) * v (⟨x + 1, by omega⟩, ⟨y - 1, by omega⟩) else 0) +
      (if h : 0 < (x : ℕ) ∧ (y : ℕ) < Q then
        (amp Q (x - 1) : ℂ) * (amp Q y : ℂ) * v (⟨x - 1, by omega⟩, ⟨y + 1, by omega⟩) else 0) := by
  rw [C2, add_mulVec, smul_mulVec, ← mulVec_mulVec, add_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tz_mulVec, Tp_mulVec, Tm_mulVec]
  have hx := x.isLt
  have hy := y.isLt
  have k1 : 0 < (x : ℕ) → (x : ℕ) - 1 + 1 = x := by omega
  have k2 : 0 < (y : ℕ) → (y : ℕ) - 1 + 1 = y := by omega
  have k3 : 0 < (x : ℕ) → (x : ℕ) - 1 < Q := by omega
  have k4 : 0 < (y : ℕ) → (y : ℕ) - 1 < Q := by omega
  have E1 : (if (x : ℕ) < Q then (amp Q x : ℂ) * (amp Q x : ℂ) else 0) =
      ((x : ℕ) + 1 : ℂ) * ((Q : ℂ) - (x : ℕ)) := by
    split_ifs with h
    · exact amp_sq Q x (by omega)
    · have : (x : ℕ) = Q := by omega
      rw [this]; ring
  have E2 : (if (y : ℕ) < Q then (amp Q y : ℂ) * (amp Q y : ℂ) else 0) =
      ((y : ℕ) + 1 : ℂ) * ((Q : ℂ) - (y : ℕ)) := by
    split_ifs with h
    · exact amp_sq Q y (by omega)
    · have : (y : ℕ) = Q := by omega
      rw [this]; ring
  have E3 : (if 0 < (x : ℕ) then (amp Q (x - 1) : ℂ) * (amp Q (x - 1) : ℂ) else 0) =
      ((x : ℕ) : ℂ) * ((Q : ℂ) - (x : ℕ) + 1) := by
    split_ifs with h
    · rw [amp_sq Q _ (by omega)]
      have : (((x : ℕ) - 1 : ℕ) : ℂ) = ((x : ℕ) : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this]; ring
    · have : (x : ℕ) = 0 := by omega
      rw [this]; simp
  have E4 : (if 0 < (y : ℕ) then (amp Q (y - 1) : ℂ) * (amp Q (y - 1) : ℂ) else 0) =
      ((y : ℕ) : ℂ) * ((Q : ℂ) - (y : ℕ) + 1) := by
    split_ifs with h
    · rw [amp_sq Q _ (by omega)]
      have : (((y : ℕ) - 1 : ℕ) : ℂ) = ((y : ℕ) : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this]; ring
    · have : (y : ℕ) = 0 := by omega
      rw [this]; simp
  by_cases h1 : (x : ℕ) < Q <;> by_cases h2 : 0 < (x : ℕ) <;>
    by_cases h3 : (y : ℕ) < Q <;> by_cases h4 : 0 < (y : ℕ) <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] at E1 E2 E3 E4 <;>
    simp [h1, h2, h3, h4, k1, k2, k3, k4, dd] <;>
    linear_combination (v (x, y) / 2) * (E1 + E2 + E3 + E4)


/-! ## The pair coefficient -/

/-- OpenAI's frozen `pairCoefficient`, restated literally. -/
def pairCoefficient (Q p : ℕ) (x y : Fin (Q+1)) : ℝ :=
  if x.val + y.val = p+1 then
    ((x.val : ℝ) - (y.val : ℝ)) *
      Real.sqrt (((Q.descFactorial x.val : ℝ) * (Q.descFactorial y.val : ℝ) *
        (p.factorial : ℝ)) /
        ((Q : ℝ) * ((2*Q-2).descFactorial p : ℝ) *
          (x.val.factorial : ℝ) * (y.val.factorial : ℝ))) / Real.sqrt 2
  else 0

/-- `√(binom Q n)` -/
def bc (Q n : ℕ) : ℝ := Real.sqrt (Q.choose n : ℝ)

/-- the `p`-dependent normalisation `√(p!/(Q (2Q-2)_p))/√2` -/
def kappa (Q p : ℕ) : ℝ :=
  Real.sqrt ((p.factorial : ℝ) / ((Q : ℝ) * ((2*Q-2).descFactorial p : ℝ))) / Real.sqrt 2

lemma pairCoefficient_eq (Q p : ℕ) (x y : Fin (Q + 1)) :
    pairCoefficient Q p x y =
      if (x : ℕ) + y = p + 1 then
        (((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)) * (bc Q x * bc Q y) * kappa Q p else 0 := by
  unfold pairCoefficient
  split_ifs with h
  · rw [bc, bc, kappa, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hx : ((x : ℕ).factorial : ℝ) ≠ 0 := by positivity
    have hy : ((y : ℕ).factorial : ℝ) ≠ 0 := by positivity
    have : ((((x : ℕ).factorial * Q.choose x : ℕ) : ℝ) * (((y : ℕ).factorial * Q.choose y : ℕ) : ℝ)
        * (p.factorial : ℝ)) / ((Q : ℝ) * ((2*Q-2).descFactorial p : ℝ) *
          ((x : ℕ).factorial : ℝ) * ((y : ℕ).factorial : ℝ)) =
        (Q.choose x : ℝ) * (Q.choose y : ℝ) *
          ((p.factorial : ℝ) / ((Q : ℝ) * ((2*Q-2).descFactorial p : ℝ))) := by
      push_cast
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
      field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring
  · rfl

/-- the unnormalised sector vector `f_s(x,y) = [x+y=s] (x-y) √(binom Q x binom Q y)` -/
def secVec (Q s : ℕ) : Idx Q → ℂ := fun xy =>
  if (xy.1 : ℕ) + xy.2 = s then
    ((((xy.1 : ℕ) : ℝ) - ((xy.2 : ℕ) : ℝ)) * (bc Q xy.1 * bc Q xy.2) : ℝ) else 0

/-- OpenAI's pair vector `c_p` as an element of `ℂ^{(Q+1)×(Q+1)}`. -/
def pairVec (Q p : ℕ) : Idx Q → ℂ := fun xy => (pairCoefficient Q p xy.1 xy.2 : ℂ)

lemma pairVec_eq (Q p : ℕ) : pairVec Q p = (kappa Q p : ℂ) • secVec Q (p + 1) := by
  funext xy
  simp only [pairVec, secVec, Pi.smul_apply, smul_eq_mul, pairCoefficient_eq]
  split_ifs <;> push_cast <;> ring

lemma amp_bc_succ (Q n : ℕ) (h : n < Q) :
    amp Q n * bc Q (n + 1) = ((Q : ℝ) - n) * bc Q n := by
  have hc := Nat.choose_succ_right_eq Q n
  have hc' : ((Q.choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) = (Q.choose n : ℝ) * ((Q : ℝ) - n) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) hc
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [this, Nat.cast_sub h.le]
  have hQn : (0 : ℝ) ≤ (Q : ℝ) - n := by
    have : (n : ℝ) ≤ Q := by exact_mod_cast h.le
    linarith
  rw [amp, bc, bc, ← Real.sqrt_mul (by positivity)]
  rw [show ((n : ℝ) + 1) * ((Q : ℝ) - n) * (Q.choose (n + 1) : ℝ) =
      ((Q : ℝ) - n) ^ 2 * (Q.choose n : ℝ) by linear_combination ((Q : ℝ) - n) * hc']
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hQn]

lemma amp_bc (Q n : ℕ) (h : n < Q) :
    amp Q n * bc Q n = ((n : ℝ) + 1) * bc Q (n + 1) := by
  have hc := Nat.choose_succ_right_eq Q n
  have hc' : ((Q.choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) = (Q.choose n : ℝ) * ((Q : ℝ) - n) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) hc
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [this, Nat.cast_sub h.le]
  have hQn : (0 : ℝ) ≤ (Q : ℝ) - n := by
    have : (n : ℝ) ≤ Q := by exact_mod_cast h.le
    linarith
  rw [amp, bc, bc, ← Real.sqrt_mul (by positivity)]
  rw [show ((n : ℝ) + 1) * ((Q : ℝ) - n) * (Q.choose n : ℝ) =
      ((n : ℝ) + 1) ^ 2 * (Q.choose (n + 1) : ℝ) by linear_combination (-((n : ℝ) + 1)) * hc']
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Step 1 (eigen-equation), unnormalised form: every sector vector is a Casimir eigenvector
with eigenvalue `(Q-1)Q`. -/
theorem C2_mulVec_secVec (Q s : ℕ) :
    C2 Q *ᵥ secVec Q s = (((Q : ℂ) - 1) * Q) • secVec Q s := by
  funext ⟨x, y⟩
  rw [C2_mulVec_apply]
  have hx := x.isLt
  have hy := y.isLt
  have G1 : (if (x : ℕ) < Q ∧ 0 < (y : ℕ) then
      (amp Q x : ℂ) * (amp Q (y - 1) : ℂ) * ((bc Q (x + 1) : ℂ) * (bc Q (y - 1) : ℂ)) else 0) =
      ((Q : ℂ) - (x : ℕ)) * ((y : ℕ) : ℂ) * ((bc Q x : ℂ) * (bc Q y : ℂ)) := by
    split_ifs with h
    · have e1 := amp_bc_succ Q x h.1
      have e2 := amp_bc Q (y - 1) (by omega)
      rw [Nat.sub_add_cancel h.2, Nat.cast_sub h.2] at e2
      have e1c := congrArg (fun r : ℝ => (r : ℂ)) e1
      have e2c := congrArg (fun r : ℝ => (r : ℂ)) e2
      push_cast at e1c e2c
      linear_combination ((amp Q (y - 1) : ℂ) * (bc Q (y - 1) : ℂ)) * e1c +
        (((Q : ℂ) - (x : ℕ)) * (bc Q x : ℂ)) * e2c
    · rcases not_and_or.mp h with h | h
      · have : (x : ℕ) = Q := by omega
        rw [this]; ring
      · have : (y : ℕ) = 0 := by omega
        rw [this]; simp
  have G2 : (if 0 < (x : ℕ) ∧ (y : ℕ) < Q then
      (amp Q (x - 1) : ℂ) * (amp Q y : ℂ) * ((bc Q (x - 1) : ℂ) * (bc Q (y + 1) : ℂ)) else 0) =
      ((x : ℕ) : ℂ) * ((Q : ℂ) - (y : ℕ)) * ((bc Q x : ℂ) * (bc Q y : ℂ)) := by
    split_ifs with h
    · have e1 := amp_bc_succ Q y h.2
      have e2 := amp_bc Q (x - 1) (by omega)
      rw [Nat.sub_add_cancel h.1, Nat.cast_sub h.1] at e2
      have e1c := congrArg (fun r : ℝ => (r : ℂ)) e1
      have e2c := congrArg (fun r : ℝ => (r : ℂ)) e2
      push_cast at e1c e2c
      linear_combination ((amp Q (x - 1) : ℂ) * (bc Q (x - 1) : ℂ)) * e1c +
        (((Q : ℂ) - (y : ℕ)) * (bc Q y : ℂ)) * e2c
    · rcases not_and_or.mp h with h | h
      · have : (x : ℕ) = 0 := by omega
        rw [this]; simp
      · have : (y : ℕ) = Q := by omega
        rw [this]; ring
  have k1 : 0 < (x : ℕ) → (x : ℕ) - 1 + ((y : ℕ) + 1) = x + y := by omega
  have k2 : 0 < (y : ℕ) → (x : ℕ) + 1 + ((y : ℕ) - 1) = x + y := by omega
  have k3 : 0 < (x : ℕ) → (((x : ℕ) - 1 : ℕ) : ℝ) = ((x : ℕ) : ℝ) - 1 := fun h => by
    rw [Nat.cast_sub h]; simp
  have k4 : 0 < (y : ℕ) → (((y : ℕ) - 1 : ℕ) : ℝ) = ((y : ℕ) : ℝ) - 1 := fun h => by
    rw [Nat.cast_sub h]; simp
  by_cases hs : (x : ℕ) + y = s
  · by_cases h1 : (x : ℕ) < Q ∧ 0 < (y : ℕ) <;> by_cases h2 : 0 < (x : ℕ) ∧ (y : ℕ) < Q <;>
      simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte] at G1 G2 ⊢ <;>
      simp [secVec, h1, h2, hs, k1, k2, k3, k4, dd, -mul_eq_mul_right_iff,
        -mul_eq_mul_left_iff] <;>
      linear_combination (((x : ℕ) : ℂ) - (y : ℕ) + 2) * G1 + (((x : ℕ) : ℂ) - (y : ℕ) - 2) * G2
  · have k5 : 0 < (y : ℕ) → ((x : ℕ) + 1 + ((y : ℕ) - 1) = s ↔ False) := fun h => by
      constructor
      · intro h'; omega
      · intro h'; exact h'.elim
    have k6 : 0 < (x : ℕ) → ((x : ℕ) - 1 + ((y : ℕ) + 1) = s ↔ False) := fun h => by
      constructor
      · intro h'; omega
      · intro h'; exact h'.elim
    by_cases h1 : (x : ℕ) < Q ∧ 0 < (y : ℕ) <;> by_cases h2 : 0 < (x : ℕ) ∧ (y : ℕ) < Q <;>
      simp only [h1, h2, and_self, ↓reduceDIte] <;>
      simp [secVec, hs, h1, h2, k5, k6]


/-- Step 1 (eigen-equation) for OpenAI's pair vectors: `C2 c_p = (Q-1)Q c_p`, for every `Q` and `p`. -/
theorem C2_mulVec_pairVec (Q p : ℕ) :
    C2 Q *ᵥ pairVec Q p = (((Q : ℂ) - 1) * Q) • pairVec Q p := by
  rw [pairVec_eq, mulVec_smul, C2_mulVec_secVec, smul_comm]

lemma amp_pos (Q n : ℕ) (h : n < Q) : 0 < amp Q n := by
  rw [amp]
  apply Real.sqrt_pos.mpr
  have : (n : ℝ) < Q := by exact_mod_cast h
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-- Step 2 (uniqueness): an eigenvector of `C2` (any eigenvalue) vanishing on the boundary
`{x = 0} ∪ {y = Q}` (one point per weight sector) vanishes. -/
theorem eigvec_eq_zero_of_boundary (Q : ℕ) (μ : ℂ) (v : Idx Q → ℂ) (hv : C2 Q *ᵥ v = μ • v)
    (h0 : ∀ y, v (0, y) = 0) (hQ : ∀ x, v (x, Fin.last Q) = 0) : v = 0 := by
  have key : ∀ n, ∀ x y : Fin (Q + 1), (x : ℕ) = n → v (x, y) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hxn
      rcases n with _ | m
      · have : x = 0 := Fin.ext (by simpa using hxn)
        rw [this]; exact h0 y
      · by_cases hy : (y : ℕ) = Q
        · have : y = Fin.last Q := Fin.ext (by simpa using hy)
          rw [this]; exact hQ x
        · have hm : m < Q := by omega
          have hyQ : (y : ℕ) < Q := by omega
          have hx' : x = ⟨m + 1, by omega⟩ := Fin.ext hxn
          rw [hx']
          have e := congrFun hv (⟨m, by omega⟩, ⟨(y : ℕ) + 1, by omega⟩)
          rw [C2_mulVec_apply, Pi.smul_apply, smul_eq_mul, ih m (by omega) _ _ rfl] at e
          have hz : ∀ h : 0 < m ∧ (y : ℕ) + 1 < Q,
              v (⟨m - 1, by omega⟩, ⟨(y : ℕ) + 1 + 1, Nat.succ_lt_succ h.2⟩) = 0 :=
            fun h => ih (m - 1) (by omega) _ _ rfl
          simp only [mul_zero, zero_add] at e
          rw [dif_pos ⟨hm, by omega⟩] at e
          rw [dite_eq_right_iff.mpr (fun h => by rw [hz h, mul_zero]), add_zero] at e
          simp only [Nat.add_sub_cancel] at e
          rcases mul_eq_zero.mp e with e | e
          · rcases mul_eq_zero.mp e with e | e
            · exact absurd (Complex.ofReal_eq_zero.mp e) (amp_pos Q m hm).ne'
            · exact absurd (Complex.ofReal_eq_zero.mp e) (amp_pos Q y hyQ).ne'
          · exact e
  funext ⟨x, y⟩
  exact key x x y rfl


/-- the point of the weight sector `x + y = p + 1` lying on the boundary `{x = 0} ∪ {y = Q}` -/
def bpt (Q p : ℕ) : Idx Q :=
  (⟨min (p + 1 - min (p + 1) Q) Q, by omega⟩, ⟨min (p + 1) Q, by omega⟩)

lemma bc_pos (Q n : ℕ) (h : n ≤ Q) : 0 < bc Q n :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos h))

lemma kappa_pos (Q p : ℕ) (hQ : 1 ≤ Q) (hp : p < 2 * Q - 1) : 0 < kappa Q p := by
  have hd : 0 < (2 * Q - 2).descFactorial p :=
    Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hd' : (0 : ℝ) < ((2 * Q - 2).descFactorial p : ℝ) := by exact_mod_cast hd
  unfold kappa
  apply div_pos _ (Real.sqrt_pos.mpr (by norm_num))
  apply Real.sqrt_pos.mpr
  apply div_pos (by exact_mod_cast Nat.factorial_pos p)
  exact mul_pos hQ' hd'

lemma pairVec_bpt_ne (Q p : ℕ) (hQ : 1 ≤ Q) (hp : p < 2 * Q - 1) :
    pairVec Q p (bpt Q p) ≠ 0 := by
  simp only [pairVec, bpt]
  rw [pairCoefficient_eq, if_pos (by simp only; omega)]
  apply Complex.ofReal_ne_zero.mpr
  apply mul_ne_zero (mul_ne_zero _ _) (kappa_pos Q p hQ hp).ne'
  · rw [sub_ne_zero]
    simp only [ne_eq, Nat.cast_inj]
    omega
  · exact mul_ne_zero (bc_pos Q _ (by simp only; omega)).ne' (bc_pos Q _ (by simp only; omega)).ne'

lemma pairVec_apply_of_ne (Q p : ℕ) (xy : Idx Q) (h : (xy.1 : ℕ) + xy.2 ≠ p + 1) :
    pairVec Q p xy = 0 := by
  simp [pairVec, pairCoefficient, h]

lemma pairVec_diag (Q p : ℕ) (x : Fin (Q + 1)) : pairVec Q p (x, x) = 0 := by
  simp [pairVec, pairCoefficient]

/-- the two corner sectors `s = 0` and `s = 2Q` carry Casimir value `Q(Q+1) ≠ (Q-1)Q`. -/
lemma eig_corners (Q : ℕ) (hQ : 1 ≤ Q) (v : Idx Q → ℂ)
    (hv : C2 Q *ᵥ v = (((Q : ℂ) - 1) * Q) • v) :
    v (0, 0) = 0 ∧ v (Fin.last Q, Fin.last Q) = 0 := by
  have hQc : (2 * (Q : ℂ)) ≠ 0 := by
    have : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    exact mul_ne_zero two_ne_zero this
  constructor
  · have e := congrFun hv (0, 0)
    rw [C2_mulVec_apply, dif_neg (by simp), dif_neg (by simp)] at e
    simp only [dd, Fin.val_zero, Nat.cast_zero, Pi.smul_apply, smul_eq_mul] at e
    have : (2 * (Q : ℂ)) * v (0, 0) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left hQc
  · have e := congrFun hv (Fin.last Q, Fin.last Q)
    rw [C2_mulVec_apply, dif_neg (by simp), dif_neg (by simp)] at e
    simp only [dd, Fin.val_last, Pi.smul_apply, smul_eq_mul] at e
    have : (2 * (Q : ℂ)) * v (Fin.last Q, Fin.last Q) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left hQc

/-- **Main theorem (span form).** For every `Q ≥ 1`, the `(Q-1)Q`-eigenspace of the two-particle
Casimir on `ℂ^{Q+1} ⊗ ℂ^{Q+1}` (pair spin `Q-1`) is exactly the span of OpenAI's `2Q-1` pair
vectors `c_p`, `p < 2Q-1`. -/
theorem eigenspace_eq_span (Q : ℕ) (hQ : 1 ≤ Q) :
    Module.End.eigenspace (Matrix.toLin' (C2 Q)) (((Q : ℂ) - 1) * Q) =
      Submodule.span ℂ (Set.range fun p : Fin (2 * Q - 1) => pairVec Q p) := by
  apply le_antisymm
  · intro v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    set α : Fin (2 * Q - 1) → ℂ := fun p => v (bpt Q p) / pairVec Q p (bpt Q p) with hα
    have bnd : ∀ a b : Fin (Q + 1), ((a : ℕ) = 0 ∨ (b : ℕ) = Q) →
        (v - ∑ p, α p • pairVec Q p) (a, b) = 0 := by
      intro a b hab
      rw [Pi.sub_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hd : a = b
      · subst hd
        simp only [pairVec_diag, mul_zero, Finset.sum_const_zero, sub_zero]
        rcases hab with h | h
        · have : a = 0 := Fin.ext h
          rw [this]; exact (eig_corners Q hQ v hv).1
        · have : a = Fin.last Q := Fin.ext h
          rw [this]; exact (eig_corners Q hQ v hv).2
      · have hd' : (a : ℕ) ≠ b := fun h => hd (Fin.ext h)
        have ha := a.isLt
        have hb := b.isLt
        let p0 : Fin (2 * Q - 1) := ⟨(a : ℕ) + b - 1, by omega⟩
        have hpt : bpt Q p0 = (a, b) := by
          refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [bpt, p0] <;> omega
        rw [Finset.sum_eq_single p0]
        · rw [← hpt, hα]
          simp only
          rw [div_mul_cancel₀ _ (pairVec_bpt_ne Q p0 hQ p0.isLt), sub_self]
        · intro p _ hp
          rw [pairVec_apply_of_ne, mul_zero]
          intro h
          apply hp
          ext
          simp only [p0]
          simp only at h
          omega
        · simp
    have hw : v - ∑ p, α p • pairVec Q p = 0 := by
      apply eigvec_eq_zero_of_boundary Q (((Q : ℂ) - 1) * Q)
      · rw [mulVec_sub, mulVec_sum, hv, smul_sub, Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        rw [mulVec_smul, C2_mulVec_pairVec, smul_comm]
      · intro y; exact bnd 0 y (Or.inl rfl)
      · intro x; exact bnd x (Fin.last Q) (Or.inr (by simp))
    have : v = ∑ p, α p • pairVec Q p := sub_eq_zero.mp hw
    rw [this]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact C2_mulVec_pairVec Q p


/-! ## Step 3: normalisation (a Vandermonde-type binomial sum, via `(1+X)^Q`) -/

open Polynomial in
lemma coeff_XD (f : ℝ[X]) (n : ℕ) : (X * derivative f).coeff n = (n : ℝ) * f.coeff n := by
  cases n with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

open Polynomial in
lemma sum_antidiag_sq_eq (f : ℝ[X]) (s : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, ((ij.1 : ℝ) - ij.2) ^ 2 * f.coeff ij.1 * f.coeff ij.2 =
      2 * ((f * (X * derivative (X * derivative f))).coeff s -
        ((X * derivative f) * (X * derivative f)).coeff s) := by
  rw [coeff_mul, coeff_mul]
  simp only [coeff_XD]
  have h1 : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, (ij.1 : ℝ) ^ 2 * f.coeff ij.1 * f.coeff ij.2 =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, (ij.2 : ℝ) ^ 2 * f.coeff ij.1 * f.coeff ij.2 := by
    conv_lhs => rw [← Finset.Nat.sum_antidiagonal_swap]
    apply Finset.sum_congr rfl
    intro ij _
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  have e : ∀ ij : ℕ × ℕ, ((ij.1 : ℝ) - ij.2) ^ 2 * f.coeff ij.1 * f.coeff ij.2 =
      (2 * (f.coeff ij.1 * ((ij.2 : ℝ) * ((ij.2 : ℝ) * f.coeff ij.2))) -
        2 * (((ij.1 : ℝ) * f.coeff ij.1) * ((ij.2 : ℝ) * f.coeff ij.2))) +
      ((ij.1 : ℝ) ^ 2 * f.coeff ij.1 * f.coeff ij.2 - (ij.2 : ℝ) ^ 2 * f.coeff ij.1 * f.coeff ij.2) := by
    intro ij; ring
  rw [Finset.sum_congr rfl (fun ij _ => e ij), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, h1, sub_self, add_zero, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub]

open Polynomial in
lemma wronskian_identity (Q : ℕ) (hQ : 1 ≤ Q) :
    ((X + 1 : ℝ[X]) ^ Q * (X * derivative (X * derivative ((X + 1 : ℝ[X]) ^ Q))) -
        (X * derivative ((X + 1 : ℝ[X]) ^ Q)) * (X * derivative ((X + 1 : ℝ[X]) ^ Q))) =
      (Q : ℝ[X]) * (X * (X + 1) ^ (2 * Q - 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, Q = n + 1 := ⟨Q - 1, by omega⟩
  rcases n with _ | n
  · simp
    ring
  · have h2 : 2 * (n + 1 + 1) - 2 = 2 * n + 2 := by omega
    rw [h2]
    simp only [derivative_pow, derivative_mul, derivative_X, derivative_add, derivative_one,
      Polynomial.C_eq_natCast]
    simp only [Nat.add_sub_cancel, derivative_natCast, derivative_zero]
    push_cast
    ring

lemma sum_sector_sq (Q : ℕ) (hQ : 1 ≤ Q) (s : ℕ) (hs : 1 ≤ s) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, ((ij.1 : ℝ) - ij.2) ^ 2 * (Q.choose ij.1 : ℝ) *
      (Q.choose ij.2 : ℝ) = 2 * Q * ((2 * Q - 2).choose (s - 1) : ℝ) := by
  have := sum_antidiag_sq_eq ((Polynomial.X + 1 : Polynomial ℝ) ^ Q) s
  simp only [Polynomial.coeff_X_add_one_pow] at this
  rw [this, ← Polynomial.coeff_sub, wronskian_identity Q hQ, Polynomial.coeff_natCast_mul]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_add_one_pow, Nat.add_sub_cancel]
  ring

lemma sum_fin_sector (Q s : ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ i j, (Q < i ∨ Q < j) → g i j = 0) :
    ∑ xy : Idx Q, (if (xy.1 : ℕ) + xy.2 = s then g xy.1 xy.2 else 0) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, g ij.1 ij.2 := by
  rw [← Finset.sum_filter]
  have himg : ∑ ij ∈ (Finset.univ.filter (fun xy : Idx Q => (xy.1 : ℕ) + xy.2 = s)).image
      (fun xy : Idx Q => ((xy.1 : ℕ), (xy.2 : ℕ))), g ij.1 ij.2 =
      ∑ xy ∈ Finset.univ.filter (fun xy : Idx Q => (xy.1 : ℕ) + xy.2 = s), g xy.1 xy.2 := by
    rw [Finset.sum_image]
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  rw [← himg]
  apply Finset.sum_subset
  · intro ij hij
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    obtain ⟨xy, hxy, rfl⟩ := hij
    simpa [Finset.mem_antidiagonal] using hxy
  · intro ij hij hnot
    apply hg
    by_contra hc
    simp only [not_or, not_lt] at hc
    apply hnot
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(⟨ij.1, by omega⟩, ⟨ij.2, by omega⟩), ?_, rfl⟩
    simpa [Finset.mem_antidiagonal] using hij

/-- **Step 3 (normalisation).** Each `c_p`, `p < 2Q-1`, is a unit vector:
`∑_{x,y} c_p(x,y)² = 1`. -/
theorem pairCoefficient_sum_sq (Q p : ℕ) (hQ : 1 ≤ Q) (hp : p < 2 * Q - 1) :
    ∑ xy : Idx Q, pairCoefficient Q p xy.1 xy.2 * pairCoefficient Q p xy.1 xy.2 = 1 := by
  have e : ∀ xy : Idx Q, pairCoefficient Q p xy.1 xy.2 * pairCoefficient Q p xy.1 xy.2 =
      if (xy.1 : ℕ) + xy.2 = p + 1 then
        (((xy.1 : ℕ) : ℝ) - ((xy.2 : ℕ) : ℝ)) ^ 2 * (Q.choose xy.1 : ℝ) * (Q.choose xy.2 : ℝ) *
          (kappa Q p * kappa Q p) else 0 := by
    intro xy
    rw [pairCoefficient_eq]
    split_ifs
    · have hx : bc Q xy.1 * bc Q xy.1 = (Q.choose xy.1 : ℝ) := Real.mul_self_sqrt (by positivity)
      have hy : bc Q xy.2 * bc Q xy.2 = (Q.choose xy.2 : ℝ) := Real.mul_self_sqrt (by positivity)
      rw [← hx, ← hy]; ring
    · simp
  simp_rw [e]
  rw [sum_fin_sector Q (p + 1)
    (fun i j => ((i : ℝ) - (j : ℝ)) ^ 2 * (Q.choose i : ℝ) * (Q.choose j : ℝ) *
      (kappa Q p * kappa Q p))]
  · rw [← Finset.sum_mul, sum_sector_sq Q hQ (p + 1) (by omega), Nat.add_sub_cancel]
    have hk : kappa Q p * kappa Q p =
        (p.factorial : ℝ) / ((Q : ℝ) * ((2*Q-2).descFactorial p : ℝ)) / 2 := by
      unfold kappa
      rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by norm_num)]
    rw [hk, Nat.descFactorial_eq_factorial_mul_choose]
    have hc : ((2 * Q - 2).choose p : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    have hf : (p.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · intro i j h
    rcases h with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [Nat.choose_eq_zero_of_lt h]

lemma pairCoefficient_mul_of_ne (Q p q : ℕ) (hpq : p ≠ q) (x y : Fin (Q + 1)) :
    pairCoefficient Q p x y * pairCoefficient Q q x y = 0 := by
  unfold pairCoefficient
  split_ifs <;> first | omega | simp

/-- **Orthonormality** of OpenAI's pair vectors (real form). -/
theorem pairCoefficient_orthonormal (Q : ℕ) (hQ : 1 ≤ Q) (p q : Fin (2 * Q - 1)) :
    ∑ xy : Idx Q, pairCoefficient Q p xy.1 xy.2 * pairCoefficient Q q xy.1 xy.2 =
      if p = q then 1 else 0 := by
  split_ifs with h
  · rw [h]; exact pairCoefficient_sum_sq Q q hQ q.isLt
  · apply Finset.sum_eq_zero
    intro xy _
    exact pairCoefficient_mul_of_ne Q p q (fun h' => h (Fin.ext h')) _ _


/-! ## Hilbert-space form: the projector onto pair spin `Q-1` -/

/-- `c_p` as a vector of the Hilbert space `U_Q ⊗ U_Q = EuclideanSpace ℂ (Idx Q)`. -/
def pairVecE (Q p : ℕ) : EuclideanSpace ℂ (Idx Q) := WithLp.toLp 2 (pairVec Q p)

/-- The pair-spin-`(Q-1)` subspace of `U_Q ⊗ U_Q`: the `(Q-1)Q`-eigenspace of the Casimir
(same shape as reader A's `pairSpinSub`, for the two tensor factors). -/
def pairSpinSub (Q : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Idx Q)) :=
  Module.End.eigenspace (Matrix.toEuclideanLin (C2 Q)) (((Q : ℂ) - 1) * Q)

theorem pairVecE_orthonormal (Q : ℕ) (hQ : 1 ≤ Q) :
    Orthonormal ℂ (fun p : Fin (2 * Q - 1) => pairVecE Q p) := by
  rw [orthonormal_iff_ite]
  intro p q
  have h := congrArg (fun r : ℝ => (r : ℂ)) (pairCoefficient_orthonormal Q hQ p q)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
  have h' : (((if p = q then 1 else 0 : ℝ)) : ℂ) = if p = q then 1 else 0 := by
    split_ifs <;> simp
  rw [h'] at h
  rw [← h, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro xy _
  simp [pairVecE, pairVec, mul_comm]

theorem pairSpinSub_eq_span (Q : ℕ) (hQ : 1 ≤ Q) :
    pairSpinSub Q = Submodule.span ℂ (Set.range fun p : Fin (2 * Q - 1) => pairVecE Q p) := by
  apply le_antisymm
  · intro v hv
    have hv' : WithLp.ofLp v ∈ Module.End.eigenspace (Matrix.toLin' (C2 Q)) (((Q : ℂ) - 1) * Q) := by
      rw [pairSpinSub, Module.End.mem_eigenspace_iff] at hv
      rw [Module.End.mem_eigenspace_iff]
      have := congrArg WithLp.ofLp hv
      rw [Matrix.ofLp_toLpLin, WithLp.ofLp_smul] at this
      exact this
    rw [eigenspace_eq_span Q hQ, Submodule.mem_span_range_iff_exists_fun] at hv'
    obtain ⟨c, hc⟩ := hv'
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    apply WithLp.ofLp_injective 2
    rw [← hc]
    simp [pairVecE]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, pairSpinSub, Module.End.mem_eigenspace_iff]
    show Matrix.toLpLin 2 2 (C2 Q) (WithLp.toLp 2 (pairVec Q p)) =
      (((Q : ℂ) - 1) * Q) • WithLp.toLp 2 (pairVec Q p)
    rw [Matrix.toLpLin_toLp, Matrix.toLin'_apply, C2_mulVec_pairVec, WithLp.toLp_smul]

/-- The pair-spin-`(Q-1)` subspace has dimension `2Q-1`. -/
theorem finrank_pairSpinSub (Q : ℕ) (hQ : 1 ≤ Q) :
    Module.finrank ℂ (pairSpinSub Q) = 2 * Q - 1 := by
  rw [pairSpinSub_eq_span Q hQ, finrank_span_eq_card (pairVecE_orthonormal Q hQ).linearIndependent,
    Fintype.card_fin]

/-- **Main theorem (projector form).** For every `Q ≥ 1`, `∑_p |c_p⟩⟨c_p|` (OpenAI's pair vectors)
is the orthogonal projector onto pair spin `Q-1` (the `(Q-1)Q`-eigenspace of the pair Casimir). -/
theorem starProjection_pairSpinSub (Q : ℕ) (hQ : 1 ≤ Q) (v : EuclideanSpace ℂ (Idx Q)) :
    (pairSpinSub Q).starProjection v =
      ∑ p : Fin (2 * Q - 1), inner ℂ (pairVecE Q p) v • pairVecE Q p := by
  have hon := pairVecE_orthonormal Q hQ
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [pairSpinSub_eq_span Q hQ]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · intro w hw
    rw [pairSpinSub_eq_span Q hQ, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro q _
    rw [inner_smul_right, inner_sub_left, sum_inner]
    simp only [inner_smul_left]
    rw [Finset.sum_eq_single q]
    · rw [orthonormal_iff_ite.mp hon q q, if_pos rfl, mul_one, inner_conj_symm, sub_self, mul_zero]
    · intro p _ hpq
      rw [orthonormal_iff_ite.mp hon p q, if_neg hpq, mul_zero]
    · simp

#print axioms C2_mulVec_pairVec
#print axioms eigenspace_eq_span
#print axioms pairCoefficient_orthonormal
#print axioms pairSpinSub_eq_span
#print axioms finrank_pairSpinSub
#print axioms starProjection_pairSpinSub

end
end TargetO.LaughlinPairSpin
