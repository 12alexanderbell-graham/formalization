-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T1428Z/O/epni/ortho/Ortho.lean with the comparator challenge import replaced by OpenAI's library
-- module OAI.InformationTheory.PhotonNumber.Inequality (which restates the challenge's declarations) and earlier
-- closure imports replaced by their library-environment copies (Closure.X -> Closure.XLib), so that library
-- theorems can be used alongside (a module cannot import both).
import OAI.InformationTheory.PhotonNumber.Inequality

namespace EpniOrtho

open OAI.EntropyPhotonNumber MvPolynomial Finset

noncomputable section

abbrev R2 := MvPolynomial (Fin 2) ℝ

/-- Factorial weight of a two-variable exponent. -/
def wt (m : Fin 2 →₀ ℕ) : ℝ := ((m 0).factorial : ℝ) * (m 1).factorial

/-- The Fischer (apolar) pairing. -/
def fis (p q : R2) : ℝ := ∑ m ∈ p.support, p.coeff m * wt m * q.coeff m

lemma fis_eq_sum (p q : R2) (S : Finset (Fin 2 →₀ ℕ)) (h : p.support ⊆ S) :
    fis p q = ∑ m ∈ S, p.coeff m * wt m * q.coeff m := by
  unfold fis
  apply Finset.sum_subset h
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.1 hm]
  ring

lemma fis_add_left (p p' q : R2) : fis (p + p') q = fis p q + fis p' q := by
  classical
  rw [fis_eq_sum _ _ (p.support ∪ p'.support) (support_add),
    fis_eq_sum p _ (p.support ∪ p'.support) subset_union_left,
    fis_eq_sum p' _ (p.support ∪ p'.support) subset_union_right, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [show (p + p').coeff m = p.coeff m + p'.coeff m by simp]; ring

lemma fis_smul_left (r : ℝ) (p q : R2) : fis (r • p) q = r * fis p q := by
  classical
  rw [fis_eq_sum _ _ p.support (support_smul), fis, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_smul, smul_eq_mul]; ring

lemma fis_add_right (p q q' : R2) : fis p (q + q') = fis p q + fis p q' := by
  unfold fis
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [show (q + q').coeff m = q.coeff m + q'.coeff m by simp]; ring

lemma fis_smul_right (r : ℝ) (p q : R2) : fis p (r • q) = r * fis p q := by
  unfold fis
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_smul, smul_eq_mul]; ring

lemma fis_monomial (m : Fin 2 →₀ ℕ) (r : ℝ) (q : R2) :
    fis (monomial m r) q = r * wt m * q.coeff m := by
  classical
  rw [fis_eq_sum _ _ {m} (support_monomial_subset), sum_singleton]
  simp

lemma fis_one (q : R2) : fis 1 q = q.coeff 0 := by
  rw [← C_1, C_apply, fis_monomial]
  simp [wt]

lemma wt_add_single (m : Fin 2 →₀ ℕ) (i : Fin 2) :
    wt (m + Finsupp.single i 1) = wt m * ((m i : ℝ) + 1) := by
  fin_cases i <;> simp [wt, Finsupp.single_apply, Nat.factorial_succ] <;> ring

lemma fis_X_mul (i : Fin 2) (p q : R2) : fis (X i * p) q = fis p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [X]
    first | rw [monomial_mul_monomial] | rw [monomial_mul]
    rw [one_mul, fis_monomial, fis_monomial, coeff_pderiv,
      add_comm (Finsupp.single i 1) m, wt_add_single]
    ring
  | add p p' hp hp' =>
    rw [mul_add, fis_add_left, fis_add_left, hp, hp']

/-- Linear form `α c + β d`. -/
def L (α β : ℝ) : R2 := C α * X 0 + C β * X 1

/-- The dual derivation `α ∂_c + β ∂_d`. -/
def D (α β : ℝ) : Derivation ℝ R2 R2 := α • pderiv 0 + β • pderiv 1

lemma fis_L_mul (α β : ℝ) (p q : R2) : fis (L α β * p) q = fis p (D α β q) := by
  rw [L, add_mul, mul_assoc, mul_assoc, C_mul', C_mul', fis_add_left, fis_smul_left,
    fis_smul_left, fis_X_mul, fis_X_mul, D, Derivation.add_apply, Derivation.smul_apply,
    Derivation.smul_apply, fis_add_right, fis_smul_right, fis_smul_right]

lemma fis_L_pow_mul (α β : ℝ) (a : ℕ) :
    ∀ p q : R2, fis (L α β ^ a * p) q = fis p ((D α β)^[a] q) := by
  induction a with
  | zero => intro p q; simp
  | succ a ih =>
    intro p q
    rw [pow_succ', mul_assoc, fis_L_mul, ih, Function.iterate_succ_apply]

lemma D_L (α β γ δ : ℝ) : D α β (L γ δ) = C (α * γ + β * δ) := by
  simp [D, L, Derivation.add_apply, Derivation.smul_apply, pderiv_C_mul, smul_eq_C_mul]
  try ring

/-- Iterating a derivation on `A^n B^m` when `D A = 1`, `D B = 0`. -/
lemma iter_D (Dr : Derivation ℝ R2 R2) (A B : R2) (hA : Dr A = 1) (hB : Dr B = 0)
    (r : ℝ) (n m j : ℕ) :
    (⇑Dr)^[j] (r • (A ^ n * B ^ m)) = (r * n.descFactorial j) • (A ^ (n - j) * B ^ m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, Derivation.leibniz,
      Derivation.leibniz_pow, Derivation.leibniz_pow, hA, hB, Nat.descFactorial_succ]
    simp only [smul_eq_C_mul, smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, add_zero, mul_one,
      map_mul, map_natCast, Nat.cast_mul, show n - j - 1 = n - (j + 1) by omega]
    ring

lemma iter_D' (Dr : Derivation ℝ R2 R2) (A B : R2) (hA : Dr A = 0) (hB : Dr B = 1)
    (r : ℝ) (n m j : ℕ) :
    (⇑Dr)^[j] (r • (A ^ n * B ^ m)) = (r * m.descFactorial j) • (A ^ n * B ^ (m - j)) := by
  rw [mul_comm, iter_D Dr B A hB hA, mul_comm (B ^ (m - j))]

lemma coeff_zero_LL (α β γ δ : ℝ) (x y : ℕ) :
    (L α β ^ x * L γ δ ^ y).coeff 0 = (0 : ℝ) ^ x * (0 : ℝ) ^ y := by
  change constantCoeff (L α β ^ x * L γ δ ^ y) = _
  simp [L, constantCoeff_X]

/-- The pairing of the rotated monomials. -/
lemma pairing (s u : ℝ) (hsu : s ^ 2 + u ^ 2 = 1) (N a b : ℕ) (hb : b ≤ N) :
    fis (L s (-u) ^ a * L u s ^ (N - a)) (L s (-u) ^ b * L u s ^ (N - b))
      = if a = b then (a.factorial : ℝ) * (N - a).factorial else 0 := by
  have h11 : D s (-u) (L s (-u)) = 1 := by
    rw [D_L, show s * s + -u * -u = 1 by nlinarith]; simp
  have h12 : D s (-u) (L u s) = 0 := by
    rw [D_L, show s * u + -u * s = 0 by ring]; simp
  have h21 : D u s (L s (-u)) = 0 := by
    rw [D_L, show u * s + s * -u = 0 by ring]; simp
  have h22 : D u s (L u s) = 1 := by
    rw [D_L, show u * u + s * s = 1 by nlinarith]; simp
  have e2 := fis_L_pow_mul u s (N - a) 1
  rw [mul_one] at e2
  have e1 := iter_D (D s (-u)) _ _ h11 h12 1 b (N - b) a
  rw [one_smul] at e1
  rw [fis_L_pow_mul, e1, e2, iter_D' (D u s) _ _ h21 h22, fis_one, coeff_smul, coeff_zero_LL,
    smul_eq_mul]
  split_ifs with h
  · subst h
    simp [Nat.descFactorial_self]
  · rcases Nat.lt_or_gt_of_ne h with h' | h'
    · rw [zero_pow (by omega : b - a ≠ 0)]; ring
    · rw [(Nat.descFactorial_eq_zero_iff_lt).2 h']; simp

/-- The inner double sum of the frozen coefficient, with `s = √η`, `u = √(1-η)`. -/
def Bsu (s u : ℝ) (a b k : ℕ) : ℝ :=
  ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1),
    if p + q = k then
      (a.choose p : ℝ) * b.choose q * s ^ p * (-u) ^ (a - p) * u ^ q * s ^ (b - q)
    else 0

/-- The exponent `c^k d^(N-k)`. -/
def mk (N k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (N - k)

lemma mk_apply_zero (N k : ℕ) : mk N k 0 = k := by simp [mk]

lemma mk_apply_one (N k : ℕ) : mk N k 1 = N - k := by simp [mk]

lemma mono_eq (N x y k : ℕ) (h : x + y = N) :
    Finsupp.single 0 x + Finsupp.single 1 y = mk N k ↔ x = k := by
  constructor
  · intro e
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) e
    simpa [mk_apply_zero] using this
  · rintro rfl
    unfold mk
    congr 2
    omega

lemma monomial_two (x y : ℕ) (r : ℝ) :
    (monomial (Finsupp.single 0 x + Finsupp.single 1 y) r : R2) = C r * X 0 ^ x * X 1 ^ y := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one]
  first | rw [monomial_mul_monomial] | rw [monomial_mul]
  rw [mul_one]

lemma expand (s u : ℝ) (a c : ℕ) :
    L s (-u) ^ a * L u s ^ c = ∑ p ∈ range (a + 1), ∑ q ∈ range (c + 1),
      monomial (Finsupp.single 0 (p + q) + Finsupp.single 1 ((a - p) + (c - q)))
        ((a.choose p : ℝ) * c.choose q * s ^ p * (-u) ^ (a - p) * u ^ q * s ^ (c - q)) := by
  rw [L, L, add_pow, add_pow, sum_mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [monomial_two]
  simp only [map_mul, map_pow, map_natCast, mul_pow, pow_add]
  ring

lemma coeff_P_out (s u : ℝ) (N a : ℕ) (ha : a ≤ N) (m : Fin 2 →₀ ℕ)
    (hm : m ∉ (range (N + 1)).image (mk N)) :
    (L s (-u) ^ a * L u s ^ (N - a)).coeff m = 0 := by
  classical
  rw [expand, coeff_sum]
  refine sum_eq_zero fun p hp => ?_
  rw [coeff_sum]
  refine sum_eq_zero fun q hq => ?_
  rw [coeff_monomial]
  split_ifs with e
  · exfalso
    apply hm
    rw [← e]
    rw [mem_range] at hp hq
    refine mem_image.2 ⟨p + q, mem_range.2 (by omega), ?_⟩
    exact ((mono_eq N (p + q) ((a - p) + (N - a - q)) (p + q) (by omega)).2 rfl).symm
  · rfl

lemma coeff_P_in (s u : ℝ) (N a k : ℕ) (ha : a ≤ N) :
    (L s (-u) ^ a * L u s ^ (N - a)).coeff (mk N k) = Bsu s u a (N - a) k := by
  classical
  rw [expand, coeff_sum, Bsu]
  refine sum_congr rfl fun p hp => ?_
  rw [coeff_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hp hq
  have := mono_eq N (p + q) ((a - p) + (N - a - q)) k (by omega)
  rw [coeff_monomial]
  exact if_congr this rfl rfl

lemma wt_mk (N k : ℕ) : wt (mk N k) = (k.factorial : ℝ) * (N - k).factorial := by
  simp [wt, mk_apply_zero, mk_apply_one]

lemma mk_injective (N : ℕ) : Function.Injective (mk N) := by
  intro k l h
  have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simpa [mk_apply_zero] using this

lemma fis_P (s u : ℝ) (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    fis (L s (-u) ^ a * L u s ^ (N - a)) (L s (-u) ^ b * L u s ^ (N - b))
      = ∑ k ∈ range (N + 1),
          Bsu s u a (N - a) k * ((k.factorial : ℝ) * (N - k).factorial) * Bsu s u b (N - b) k := by
  classical
  rw [fis_eq_sum _ _ ((range (N + 1)).image (mk N)), sum_image]
  · refine sum_congr rfl fun k _ => ?_
    rw [coeff_P_in s u N a k ha, coeff_P_in s u N b k hb, wt_mk]
  · intro k _ l _ h
    exact mk_injective N h
  · intro m hm
    by_contra hm'
    exact (mem_support_iff.1 hm) (coeff_P_out s u N a ha m hm')

lemma sqrt_aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x / y) * Real.sqrt (x / z) = x / Real.sqrt (y * z) := by
  rw [← Real.sqrt_mul (div_nonneg hx hy), div_mul_div_comm, Real.sqrt_div (mul_self_nonneg x),
    Real.sqrt_mul_self hx]

lemma coeff_eq (η : ℝ) (N k a : ℕ) (hk : k ≤ N) (ha : a ≤ N) :
    oneModeBeamCoefficient η k (N - k) a (N - a) =
      Real.sqrt (((k.factorial : ℝ) * (N - k).factorial) / (a.factorial * (N - a).factorial)) *
        Bsu (Real.sqrt η) (Real.sqrt (1 - η)) a (N - a) k := by
  unfold oneModeBeamCoefficient
  rw [if_pos (by omega)]
  rfl

/-- **Column orthonormality** of the frozen one-mode beam-splitter coefficients. -/
theorem oneMode_orthonormal (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N a b : ℕ) (ha : a ≤ N)
    (hb : b ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
      oneModeBeamCoefficient η k (N - k) a (N - a) * oneModeBeamCoefficient η k (N - k) b (N - b)
    = if a = b then 1 else 0 := by
  set s := Real.sqrt η with hs
  set u := Real.sqrt (1 - η) with hu
  have hsu : s ^ 2 + u ^ 2 = 1 := by
    rw [hs, hu, Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.2 h1)]; ring
  have key := pairing s u hsu N a b hb
  rw [fis_P s u N a b ha hb] at key
  have hya : (0 : ℝ) < (a.factorial : ℝ) * (N - a).factorial := by positivity
  have hyb : (0 : ℝ) < (b.factorial : ℝ) * (N - b).factorial := by positivity
  have hterm : ∀ k ∈ range (N + 1),
      oneModeBeamCoefficient η k (N - k) a (N - a) * oneModeBeamCoefficient η k (N - k) b (N - b)
        = Bsu s u a (N - a) k * ((k.factorial : ℝ) * (N - k).factorial) * Bsu s u b (N - b) k
          / Real.sqrt (((a.factorial : ℝ) * (N - a).factorial) * (b.factorial * (N - b).factorial)) := by
    intro k hk
    rw [mem_range] at hk
    rw [coeff_eq η N k a (by omega) ha, coeff_eq η N k b (by omega) hb]
    have := sqrt_aux ((k.factorial : ℝ) * (N - k).factorial) _
      ((b.factorial : ℝ) * (N - b).factorial) (by positivity) hya.le
    calc _ = (Real.sqrt (((k.factorial : ℝ) * (N - k).factorial) / (a.factorial * (N - a).factorial))
          * Real.sqrt (((k.factorial : ℝ) * (N - k).factorial) / (b.factorial * (N - b).factorial)))
          * (Bsu s u a (N - a) k * Bsu s u b (N - b) k) := by ring
      _ = _ := by rw [this]; ring
  rw [sum_congr rfl hterm, ← sum_div, key]
  split_ifs with h
  · subst h
    rw [Real.sqrt_mul_self hya.le, div_self hya.ne']
  · exact zero_div _

/-- **Row orthonormality** (the matrix `U_N(k,a)` is real orthogonal). -/
theorem oneMode_orthonormal_rows (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N k l : ℕ) (hk : k ≤ N)
    (hl : l ≤ N) :
    ∑ a ∈ Finset.range (N + 1),
      oneModeBeamCoefficient η k (N - k) a (N - a) * oneModeBeamCoefficient η l (N - l) a (N - a)
    = if k = l then 1 else 0 := by
  let U : ℕ → ℕ → ℝ := fun i j => oneModeBeamCoefficient η i (N - i) j (N - j)
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i j => U i j
  have hT : M.transpose * M = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    rw [show (∑ i : Fin (N + 1), U i a * U i b) = ∑ i ∈ range (N + 1), U i a * U i b from
      Fin.sum_univ_eq_sum_range (fun i => U i a * U i b) (N + 1)]
    rw [oneMode_orthonormal η h0 h1 N a b (Nat.lt_succ_iff.1 a.2) (Nat.lt_succ_iff.1 b.2)]
    simp [Fin.ext_iff]
  have hR : M * M.transpose = 1 := by
    first
      | exact Matrix.mul_eq_one_comm.1 hT
      | exact mul_eq_one_comm.1 hT
      | exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hT
  have hk' : k < N + 1 := by omega
  have hl' : l < N + 1 := by omega
  have := congrFun (congrFun hR ⟨k, hk'⟩) ⟨l, hl'⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [Matrix.transpose_apply, M, Matrix.of_apply] at this
  rw [show (∑ i : Fin (N + 1), U k i * U l i) = ∑ i ∈ range (N + 1), U k i * U l i from
      Fin.sum_univ_eq_sum_range (fun i => U k i * U l i) (N + 1)] at this
  rw [this]
  simp [Fin.ext_iff]

end

end EpniOrtho

#print axioms EpniOrtho.oneMode_orthonormal
#print axioms EpniOrtho.oneMode_orthonormal_rows
