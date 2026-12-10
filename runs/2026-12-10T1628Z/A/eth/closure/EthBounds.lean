import MainResults
import Closure.EthPad

/-!
# Growth bounds for the closure of the frozen ETH statements

* `pow_le_exp`: a polynomial is at most `c · 2^{δn}`.
* `eth_small`: from `ETHIsFalse`, some `InTime 3 δ'` with `δ' < δ`.
* `timeMin_three_le`: the Main Theorem's time at `k = 3` on `n + 4` variables is `≤ c_δ 2^{δn}`.
* `thm1_bound`: the Main Theorem's time on `pad4 φ` plus a polynomial is `2^{O(Eref + 1)}`.
-/

namespace ClosureETH

open MainResults Real

/-! ### Facts about `lg` -/

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  Real.logb_le_logb_of_le one_lt_two hx h

theorem lg_two_pow (j : ℕ) : lg ((2 : ℝ) ^ j) = j := by
  rw [lg, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

theorem lg_two : lg 2 = 1 := by simpa using lg_two_pow 1

theorem lg_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ lg x := Real.logb_nonneg one_lt_two hx

theorem lg_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : lg (x * y) = lg x + lg y :=
  Real.logb_mul hx hy

theorem lg_pow (x : ℝ) (j : ℕ) : lg (x ^ j) = j * lg x := Real.logb_pow 2 x j

theorem lg_le_four_sqrt {y : ℝ} (hy : 0 < y) : lg y ≤ 4 * √y := by
  unfold lg Real.logb
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ hl2]
  have h1 : Real.log y = 2 * Real.log √y := by rw [Real.log_sqrt hy.le]; ring
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  have h3 := Real.log_two_gt_d9
  have h4 := Real.sqrt_nonneg y
  have h5 : √y * 0.6931471803 ≤ √y * Real.log 2 := mul_le_mul_of_nonneg_left h3.le h4
  nlinarith

theorem lg_natCast_le (n : ℕ) : lg n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lg]
  · have h : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    calc lg n ≤ lg ((2 : ℝ) ^ n) := lg_mono (by exact_mod_cast hn) h
      _ = n := lg_two_pow n

theorem lg_le_three_of_le_eight {x : ℝ} (hx : 0 < x) (h : x ≤ 8) : lg x ≤ 3 := by
  have := lg_mono hx (h.trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3))
  rw [lg_two_pow] at this
  exact_mod_cast this

theorem lg_ge_three_halves {x : ℝ} (hx : 3 ≤ x) : 3 / 2 ≤ lg x := by
  have h9 : lg 9 = 2 * lg 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, lg_pow]; push_cast; ring
  have h8 : (3 : ℝ) ≤ lg 9 := by
    have := lg_mono (by norm_num) (by norm_num : ((2 : ℝ) ^ 3) ≤ 9)
    rw [lg_two_pow] at this
    exact_mod_cast this
  have := lg_mono (by norm_num) hx
  linarith

theorem lglg_ge_half {x : ℝ} (hx : 3 ≤ x) : 1 / 2 ≤ lg (lg x) := by
  have h1 := lg_ge_three_halves hx
  have h94 : lg (9 / 4) = 2 * lg (3 / 2) := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, lg_pow]; push_cast; ring
  have h2 : (1 : ℝ) ≤ lg (9 / 4) := by
    have := lg_mono (by norm_num) (by norm_num : (2 : ℝ) ≤ 9 / 4)
    rwa [lg_two] at this
  have := lg_mono (by norm_num) h1
  linarith

theorem lg_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ lg x := by
  have := lg_mono (by norm_num) hx
  rwa [lg_two] at this

/-! ### Elementary bounds on `expN`, `expM` -/

theorem expN_nonneg {k n : ℕ} (hn : 3 ≤ n) : 0 ≤ expN k n := by
  unfold expN
  have := lglg_ge_half (x := n) (by exact_mod_cast hn)
  have : (0 : ℝ) ≤ n := by positivity
  apply div_nonneg _ (Real.sqrt_nonneg _)
  apply mul_nonneg (by positivity)
  linarith

theorem expM_nonneg (k m : ℕ) : 0 ≤ expM k m := by
  unfold expM; positivity

/-- For `x ≥ 2`, `expN k x ≤ 4 k² x` (the factor `lg lg x / √(lg x)` is at most 4). -/
theorem expN_le_lin (k : ℕ) {x : ℕ} (hx : 2 ≤ x) : expN k x ≤ 4 * (k : ℝ) ^ 2 * x := by
  unfold expN
  have hL : 1 ≤ lg x := lg_ge_one (by exact_mod_cast hx)
  have hs : 0 < √(lg x) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ hs]
  have h1 := lg_le_four_sqrt (y := lg x) (by linarith)
  have h2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 * x := by positivity
  calc (k : ℝ) ^ 2 * x * lg (lg x) ≤ (k : ℝ) ^ 2 * x * (4 * √(lg x)) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = 4 * (k : ℝ) ^ 2 * x * √(lg x) := by ring

theorem timeMin_le_rpow (C k m n : ℕ) :
    (timeMin C k m n : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * min (expM k m) (expN k n)) :=
  Nat.floor_le (by positivity)

/-! ### Polynomials against exponentials -/

theorem pow_le_exp (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℕ, ∀ n : ℕ, ((n : ℝ) + 1) ^ d ≤ c * (2 : ℝ) ^ (δ * n) := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = δ * Real.log 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact mul_pos hδ (Real.log_pos one_lt_two)
  set K : ℝ := (d.factorial : ℝ) * Real.exp a / a ^ d
  refine ⟨⌈K⌉₊, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := Real.pow_div_factorial_le_exp (x := a * ((n : ℝ) + 1)) (by positivity) d
  rw [div_le_iff₀ (by positivity)] at h
  have h2 : (2 : ℝ) ^ (δ * n) = Real.exp (a * n) := by
    rw [Real.rpow_def_of_pos two_pos, ha_def]; ring_nf
  have key : ((n : ℝ) + 1) ^ d ≤ K * Real.exp (a * n) := by
    have hpos : 0 < a ^ d := pow_pos ha d
    have : K * Real.exp (a * n) = (d.factorial : ℝ) * Real.exp (a * ((n : ℝ) + 1)) / a ^ d := by
      simp only [K]
      rw [show a * ((n : ℝ) + 1) = a + a * n by ring, Real.exp_add]
      ring
    rw [this, le_div_iff₀ hpos]
    calc ((n : ℝ) + 1) ^ d * a ^ d = (a * ((n : ℝ) + 1)) ^ d := by rw [mul_pow, mul_comm]
      _ ≤ Real.exp (a * ((n : ℝ) + 1)) * d.factorial := h
      _ = _ := by ring
  rw [h2]
  calc ((n : ℝ) + 1) ^ d ≤ K * Real.exp (a * n) := key
    _ ≤ ⌈K⌉₊ * Real.exp (a * n) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Real.exp_pos _).le

/-! ### ETH is false: small exponents -/

theorem eth_small (h : ETHIsFalse) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' : NNReal, (δ' : ℝ) < δ ∧ InTime 3 δ' := by
  have hs : s 3 = 0 := by
    unfold ETHIsFalse ETH at h
    exact nonpos_iff_eq_zero.1 (not_lt.1 h)
  have hlt : s 3 < ENNReal.ofReal δ := by rw [hs]; exact ENNReal.ofReal_pos.2 hδ
  unfold s at hlt
  obtain ⟨δ', hδ'⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hT, hlt'⟩ := iInf_lt_iff.1 hδ'
  refine ⟨δ', ?_, hT⟩
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hδ] at hlt'
  exact hlt'

/-! ### The Main Theorem's time at k = 3 is `2^{o(n)}` -/

/-- `lg L / √L ≤ 8 / L^{1/4}`, in the form `lg L ≤ 8 · √√L`. -/
theorem lg_le_eight_sqrt_sqrt {L : ℝ} (hL : 0 < L) : lg L ≤ 8 * √(√L) := by
  have hsL : 0 < √L := Real.sqrt_pos.2 hL
  have : lg L = 2 * lg √L := by
    conv_lhs => rw [← Real.sq_sqrt hL.le]
    rw [lg_pow]; push_cast; ring
  rw [this]
  have := lg_le_four_sqrt hsL
  linarith

theorem expN_three_bound (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ n : ℕ, (C : ℝ) * expN 3 (n + 4) ≤ δ * n + K := by
  set T : ℝ := 144 * C / δ + 1 with hT_def
  have hT : 0 < T := by positivity
  refine ⟨36 * C * (2 : ℝ) ^ (T ^ 4) + 2 * δ, fun n => ?_⟩
  set x : ℝ := ((n + 4 : ℕ) : ℝ) with hx_def
  have hx4 : (4 : ℝ) ≤ x := by simp [hx_def]
  have hxpos : 0 < x := by linarith
  set L : ℝ := lg x with hL_def
  have hL2 : 2 ≤ L := by
    have := lg_mono (by norm_num) (show ((2 : ℝ) ^ 2) ≤ x by linarith)
    rw [lg_two_pow] at this
    simp only [hL_def]; exact_mod_cast this
  have hLpos : 0 < L := by linarith
  set u : ℝ := √(√L) with hu_def
  have hsL : √L = u ^ 2 := by rw [hu_def, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hLu : L = u ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hsL, Real.sq_sqrt hLpos.le]
  have hu : 0 < u := by
    rw [hu_def]; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 hLpos)
  have hE : expN 3 (n + 4) = 9 * x * (lg L / √L) := by
    simp only [expN, hx_def, hL_def]; push_cast; ring
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hxn : x = n + 4 := by simp [hx_def]
  have hlgL : 0 ≤ lg L := lg_nonneg (by linarith)
  rw [hE]
  by_cases hTu : T ≤ u
  · -- large n: `9 C · lg L / √L ≤ δ / 2`
    have h1 : lg L / √L ≤ 8 / u := by
      rw [hsL, div_le_div_iff₀ (by positivity) hu]
      have := lg_le_eight_sqrt_sqrt hLpos
      rw [← hu_def] at this
      nlinarith
    have h2 : (8 : ℝ) / u ≤ 8 / T := div_le_div_of_nonneg_left (by norm_num) hT hTu
    have h3 : 72 * (C : ℝ) / T ≤ δ / 2 := by
      rw [div_le_iff₀ hT, hT_def]
      field_simp
      nlinarith
    have h4 : (C : ℝ) * (9 * x * (lg L / √L)) ≤ x * (72 * C / T) := by
      have : (C : ℝ) * (9 * x * (lg L / √L)) ≤ (C : ℝ) * (9 * x * (8 / T)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)) hC
      calc _ ≤ (C : ℝ) * (9 * x * (8 / T)) := this
        _ = x * (72 * C / T) := by ring
    have h5 : x * (72 * C / T) ≤ x * (δ / 2) := mul_le_mul_of_nonneg_left h3 hxpos.le
    have h6 : 0 ≤ 36 * (C : ℝ) * (2 : ℝ) ^ (T ^ 4) := by positivity
    rw [hxn] at h5
    nlinarith
  · -- small n: `x ≤ 2^{T^4}`
    replace hTu := not_le.1 hTu
    have h1 : lg L / √L ≤ 4 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hLpos)]
      exact lg_le_four_sqrt hLpos
    have hLT : L ≤ T ^ 4 := by
      rw [hLu]; exact pow_le_pow_left₀ hu.le hTu.le 4
    have hxT : x ≤ (2 : ℝ) ^ (T ^ 4) := by
      calc x = (2 : ℝ) ^ L := (Real.rpow_logb two_pos (by norm_num) hxpos).symm
        _ ≤ (2 : ℝ) ^ (T ^ 4) := Real.rpow_le_rpow_of_exponent_le one_le_two hLT
    have h2 : (C : ℝ) * (9 * x * (lg L / √L)) ≤ 36 * C * (2 : ℝ) ^ (T ^ 4) := by
      calc (C : ℝ) * (9 * x * (lg L / √L)) ≤ (C : ℝ) * (9 * x * 4) := by gcongr
        _ = 36 * C * x := by ring
        _ ≤ 36 * C * (2 : ℝ) ^ (T ^ 4) := by gcongr
    nlinarith

theorem timeMin_three_le (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℕ, ∀ n m : ℕ, (timeMin C 3 m (n + 4) : ℝ) ≤ c * (2 : ℝ) ^ (δ * n) := by
  obtain ⟨K, hK⟩ := expN_three_bound C hδ
  refine ⟨⌈(2 : ℝ) ^ K⌉₊, fun n m => ?_⟩
  calc (timeMin C 3 m (n + 4) : ℝ)
      ≤ (2 : ℝ) ^ ((C : ℝ) * min (expM 3 m) (expN 3 (n + 4))) := timeMin_le_rpow _ _ _ _
    _ ≤ (2 : ℝ) ^ (δ * n + K) := by
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg C)).trans (hK n)
    _ = (2 : ℝ) ^ K * (2 : ℝ) ^ (δ * n) := by rw [Real.rpow_add two_pos]; ring
    _ ≤ ⌈(2 : ℝ) ^ K⌉₊ * (2 : ℝ) ^ (δ * n) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

/-! ### Theorem 1: the time on `pad4 φ` plus a polynomial is `2^{O(Eref + 1)}` -/

/-- The readers' exponent for Theorem 1, with the junk cases `n ≤ 2` (n-side 0) and `m ≤ 1`
(m-side `k·m`) made explicit. -/
noncomputable def Eref (k n m : ℕ) : ℝ :=
  min (if 3 ≤ n then expN k n else 0) (if 2 ≤ m then expM k m else (k : ℝ) * m)

theorem Eref_nonneg (k n m : ℕ) : 0 ≤ Eref k n m := by
  unfold Eref
  apply le_min
  · split_ifs with h
    · exact expN_nonneg h
    · exact le_refl 0
  · split_ifs
    · exact expM_nonneg k m
    · positivity

theorem aux_b {k' k n L L4 l l4 : ℝ} (hk0 : 0 ≤ k') (hk : k' ≤ k) (hn : 3 ≤ n) (hL : 0 < L)
    (hLL4 : L ≤ L4) (hl : 1 / 2 ≤ l) (hl4 : 0 ≤ l4) (hl4l : l4 ≤ 1 + l) :
    k' ^ 2 * (n + 4) * l4 / √L4 ≤ 7 * (k ^ 2 * n * l / √L) := by
  have hsL : 0 < √L := Real.sqrt_pos.2 hL
  have hs : √L ≤ √L4 := Real.sqrt_le_sqrt hLL4
  have h1 : k' ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hk0 hk 2
  have h2 : n + 4 ≤ 7 / 3 * n := by linarith
  have h3 : l4 ≤ 3 * l := by linarith
  have hnn : 0 ≤ k ^ 2 * (7 / 3 * n) * (3 * l) :=
    mul_nonneg (mul_nonneg (sq_nonneg k) (by linarith)) (by linarith)
  have hnum : k' ^ 2 * (n + 4) * l4 ≤ k ^ 2 * (7 / 3 * n) * (3 * l) :=
    mul_le_mul (mul_le_mul h1 h2 (by linarith) (sq_nonneg k)) h3 hl4
      (mul_nonneg (sq_nonneg k) (by linarith))
  calc k' ^ 2 * (n + 4) * l4 / √L4 ≤ k ^ 2 * (7 / 3 * n) * (3 * l) / √L4 :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    _ ≤ k ^ 2 * (7 / 3 * n) * (3 * l) / √L := div_le_div_of_nonneg_left hnn hsL hs
    _ = 7 * (k ^ 2 * n * l / √L) := by ring

/-- n-side of the frozen time: `expN k' (n+4) ≤ 7 · expN k n` for `n ≥ 3`, `k' ≤ k`. -/
theorem expN_shift_le {k k' n : ℕ} (hn : 3 ≤ n) (hk : k' ≤ k) :
    expN k' (n + 4) ≤ 7 * expN k n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : expN k' (n + 4) =
      (k' : ℝ) ^ 2 * ((n : ℝ) + 4) * lg (lg ((n : ℝ) + 4)) / √(lg ((n : ℝ) + 4)) := by
    unfold expN; push_cast; ring
  have e2 : expN k n = (k : ℝ) ^ 2 * n * lg (lg n) / √(lg n) := rfl
  rw [e1, e2]
  have hL1 : 3 / 2 ≤ lg n := lg_ge_three_halves hn'
  have hLL4 : lg n ≤ lg ((n : ℝ) + 4) := lg_mono (by linarith) (by linarith)
  have hL4 : lg ((n : ℝ) + 4) ≤ 2 * lg n := by
    have h := lg_mono (by linarith) (show (n : ℝ) + 4 ≤ (n : ℝ) ^ 2 by nlinarith)
    rw [lg_pow] at h
    push_cast at h
    exact h
  have hl4l : lg (lg ((n : ℝ) + 4)) ≤ 1 + lg (lg n) := by
    have h := lg_mono (by linarith) hL4
    rw [lg_mul (by norm_num) (by linarith), lg_two] at h
    exact h
  exact aux_b (Nat.cast_nonneg _) (by exact_mod_cast hk) hn' (by linarith) hLL4
    (lglg_ge_half hn') (lg_nonneg (by linarith)) hl4l

/-- n-side of the polynomial: `lg (n + m + k' + 2) ≤ 16 (expN k n + 1)` for `n ≥ 3`. -/
theorem lgN_le_nside {k k' n m : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k') (hk : k' ≤ k)
    (hm : m ≤ (2 * n + 1) ^ k') :
    lg ((n + m + k' + 2 : ℕ) : ℝ) ≤ 16 * (expN k n + 1) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1.trans hk
  -- `N ≤ 5 (2n+1)^k`
  have hN : n + m + k' + 2 ≤ 5 * (2 * n + 1) ^ k := by
    have h1 : n ≤ (2 * n + 1) ^ k :=
      (show n ≤ 2 * n + 1 by omega).trans (Nat.le_self_pow (by omega) _)
    have h2 : m ≤ (2 * n + 1) ^ k := hm.trans (Nat.pow_le_pow_right (by omega) hk)
    have h3 : k' ≤ (2 * n + 1) ^ k :=
      hk.trans ((Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by omega) k))
    have h4 : 1 ≤ (2 * n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    omega
  have hN' : ((n + m + k' + 2 : ℕ) : ℝ) ≤ 5 * (2 * (n : ℝ) + 1) ^ k := by exact_mod_cast hN
  have h1 : lg ((n + m + k' + 2 : ℕ) : ℝ) ≤ lg (5 * (2 * (n : ℝ) + 1) ^ k) :=
    lg_mono (by positivity) hN'
  rw [lg_mul (by norm_num) (by positivity), lg_pow] at h1
  have h3 : lg 5 ≤ 3 := lg_le_three_of_le_eight (by norm_num) (by norm_num)
  have h4 : lg (2 * (n : ℝ) + 1) ≤ 4 * √(2 * (n : ℝ) + 1) := lg_le_four_sqrt (by positivity)
  have h5 : √(2 * (n : ℝ) + 1) ≤ 2 * √(n : ℝ) := by
    have a1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n + 1 by positivity)
    have a2 := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have a3 := Real.sqrt_nonneg (2 * (n : ℝ) + 1)
    have a4 := Real.sqrt_nonneg (n : ℝ)
    nlinarith
  -- `expN k n ≥ k² √n / 2`
  have hL0 : 0 < lg n := by linarith [lg_ge_three_halves hn']
  have hLn : lg n ≤ n := lg_natCast_le n
  have hl : 1 / 2 ≤ lg (lg n) := lglg_ge_half hn'
  have h6 : (k : ℝ) ^ 2 * √(n : ℝ) / 2 ≤ expN k n := by
    have hdiv : (n : ℝ) / √(n : ℝ) = √(n : ℝ) := Real.div_sqrt
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 * n * (1 / 2) := by positivity
    calc (k : ℝ) ^ 2 * √(n : ℝ) / 2 = (k : ℝ) ^ 2 * ((n : ℝ) / √(n : ℝ)) / 2 := by rw [hdiv]
      _ = (k : ℝ) ^ 2 * n * (1 / 2) / √(n : ℝ) := by ring
      _ ≤ (k : ℝ) ^ 2 * n * (1 / 2) / √(lg n) :=
          div_le_div_of_nonneg_left hk2 (Real.sqrt_pos.2 hL0) (Real.sqrt_le_sqrt hLn)
      _ ≤ (k : ℝ) ^ 2 * n * lg (lg n) / √(lg n) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
            (Real.sqrt_nonneg _)
  have h7 : (k : ℝ) * lg (2 * (n : ℝ) + 1) ≤ (k : ℝ) * (8 * √(n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h8 : (k : ℝ) * √(n : ℝ) ≤ (k : ℝ) ^ 2 * √(n : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  linarith

/-- m-side of the frozen time, `m ≥ 2`. -/
theorem expM_shift_le {k k' m : ℕ} (hm : 2 ≤ m) (hk : k' ≤ k) :
    expM k' (m + 4) ≤ 3 * expM k m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have e1 : expM k' (m + 4) = (k' : ℝ) * ((m : ℝ) + 4) / √(lg ((m : ℝ) + 4)) := by
    unfold expM; push_cast; ring
  have e2 : expM k m = (k : ℝ) * m / √(lg m) := rfl
  rw [e1, e2]
  have hL1 : 1 ≤ lg m := lg_ge_one hm'
  have hLL4 : lg m ≤ lg ((m : ℝ) + 4) := lg_mono (by linarith) (by linarith)
  have hkk : (k' : ℝ) ≤ k := by exact_mod_cast hk
  have hnum : (k' : ℝ) * ((m : ℝ) + 4) ≤ (k : ℝ) * (3 * m) :=
    mul_le_mul hkk (by linarith) (by positivity) (by positivity)
  calc (k' : ℝ) * ((m : ℝ) + 4) / √(lg ((m : ℝ) + 4)) ≤ (k : ℝ) * (3 * m) / √(lg ((m : ℝ) + 4)) :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    _ ≤ (k : ℝ) * (3 * m) / √(lg m) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith))
          (Real.sqrt_le_sqrt hLL4)
    _ = 3 * ((k : ℝ) * m / √(lg m)) := by ring

/-- m-side of the frozen time, `m = 1`. -/
theorem expM_five_le {k k' : ℕ} (hk : k' ≤ k) : expM k' (1 + 4) ≤ 5 * ((k : ℝ) * (1 : ℕ)) := by
  have e1 : expM k' (1 + 4) = (k' : ℝ) * 5 / √(lg 5) := by
    unfold expM; push_cast; ring_nf
  rw [e1]
  have hs : 1 ≤ √(lg 5) := Real.one_le_sqrt.2 (lg_ge_one (by norm_num))
  have hkk : (k' : ℝ) ≤ k := by exact_mod_cast hk
  calc (k' : ℝ) * 5 / √(lg 5) ≤ (k' : ℝ) * 5 := div_le_self (by positivity) hs
    _ ≤ 5 * ((k : ℝ) * (1 : ℕ)) := by push_cast; linarith

/-- m-side of the polynomial, `m ≥ 2`: `lg N ≤ 5 (expM k m + 1)`. -/
theorem lgN_le_mside {k k' n m : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k') (hk : k' ≤ k)
    (hnm : n ≤ k' * m) :
    lg ((n + m + k' + 2 : ℕ) : ℝ) ≤ 5 * (expM k m + 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1.trans hk
  have hN : n + m + k' + 2 ≤ 5 * (k * m) := by
    have a1 : k' * m ≤ k * m := Nat.mul_le_mul_right m hk
    have a2 : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
    have a3 : k ≤ k * m := Nat.le_mul_of_pos_right k (by omega)
    have a4 : 1 ≤ k * m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hN' : ((n + m + k' + 2 : ℕ) : ℝ) ≤ 5 * ((k : ℝ) * m) := by exact_mod_cast hN
  have h1 : lg ((n + m + k' + 2 : ℕ) : ℝ) ≤ lg (5 * ((k : ℝ) * m)) := lg_mono (by positivity) hN'
  rw [lg_mul (by norm_num) (by positivity), lg_mul (by positivity) (by positivity)] at h1
  have h3 : lg 5 ≤ 3 := lg_le_three_of_le_eight (by norm_num) (by norm_num)
  have h4 : lg k ≤ k := lg_natCast_le k
  have h5 : lg m ≤ 4 * √(m : ℝ) := lg_le_four_sqrt (by positivity)
  have hs1 : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 (by linarith)
  -- `expM k m ≥ k √m`
  have hL0 : 0 < lg m := by linarith [lg_ge_one hm']
  have h6 : (k : ℝ) * √(m : ℝ) ≤ expM k m := by
    have hdiv : (m : ℝ) / √(m : ℝ) = √(m : ℝ) := Real.div_sqrt
    calc (k : ℝ) * √(m : ℝ) = (k : ℝ) * m / √(m : ℝ) := by rw [mul_div_assoc, hdiv]
      _ ≤ (k : ℝ) * m / √(lg m) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hL0)
            (Real.sqrt_le_sqrt (lg_natCast_le m))
  have h7 : (k : ℝ) ≤ (k : ℝ) * √(m : ℝ) := le_mul_of_one_le_right (by positivity) hs1
  have h8 : √(m : ℝ) ≤ (k : ℝ) * √(m : ℝ) := le_mul_of_one_le_left (by positivity) hk1'
  linarith

/-- m-side of the polynomial, `m = 1` (then `n ≤ k' ≤ k`). -/
theorem lgN_le_mone {k k' n : ℕ} (hk1 : 1 ≤ k') (hk : k' ≤ k) (hnm : n ≤ k' * 1) :
    lg ((n + 1 + k' + 2 : ℕ) : ℝ) ≤ 5 * ((k : ℝ) * (1 : ℕ) + 1) := by
  have hN : n + 1 + k' + 2 ≤ 5 * k := by omega
  have hN' : ((n + 1 + k' + 2 : ℕ) : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast hN
  have h1 : lg ((n + 1 + k' + 2 : ℕ) : ℝ) ≤ lg (5 * (k : ℝ)) := lg_mono (by positivity) hN'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [lg_mul (by norm_num) hk0.ne'] at h1
  have h3 : lg 5 ≤ 3 := lg_le_three_of_le_eight (by norm_num) (by norm_num)
  have h4 : lg k ≤ k := lg_natCast_le k
  rw [Nat.cast_one, mul_one]
  linarith

/-- The case `n ≤ 2`: everything is bounded (`k' ≤ 4`, `m ≤ 5⁴`). -/
theorem small_case {k' n m : ℕ} (hn : n ≤ 2) (hk1 : 1 ≤ k') (hk2 : k' ≤ 2 * n)
    (hm : m ≤ (2 * n + 1) ^ k') :
    expN k' (n + 4) ≤ 384 ∧ lg ((n + m + k' + 2 : ℕ) : ℝ) ≤ 10 := by
  have hk4 : k' ≤ 4 := by omega
  constructor
  · have h := expN_le_lin k' (x := n + 4) (by omega)
    have a1 : (k' : ℝ) ≤ 4 := by exact_mod_cast hk4
    have a2 : ((n + 4 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show n + 4 ≤ 6 by omega)
    have a3 : (k' : ℝ) ^ 2 ≤ 16 := by nlinarith [(Nat.cast_nonneg k' : (0 : ℝ) ≤ k')]
    have a4 : (0 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hm' : m ≤ 625 :=
      hm.trans ((Nat.pow_le_pow_left (show 2 * n + 1 ≤ 5 by omega) k').trans
        (Nat.pow_le_pow_right (by norm_num) hk4))
    have hN : ((n + m + k' + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 10 := by
      exact_mod_cast (show n + m + k' + 2 ≤ 2 ^ 10 by omega)
    have := lg_mono (by positivity) hN
    rw [lg_two_pow] at this
    exact_mod_cast this

/-- The core estimate: the exponent of the frozen time and `lg` of the size are `O(Eref + 1)`. -/
theorem core_bound {k k' n m : ℕ} (hk1 : 1 ≤ k') (hk : k' ≤ k) (hk2 : k' ≤ 2 * n)
    (hnm : n ≤ k' * m) (hm : m ≤ (2 * n + 1) ^ k') :
    min (expM k' (m + 4)) (expN k' (n + 4)) ≤ 400 * (Eref k n m + 1) ∧
      lg ((n + m + k' + 2 : ℕ) : ℝ) ≤ 20 * (Eref k n m + 1) := by
  have hE := Eref_nonneg k n m
  by_cases hn : n ≤ 2
  · obtain ⟨h1, h2⟩ := small_case hn hk1 hk2 hm
    exact ⟨(min_le_right _ _).trans (by linarith), by linarith⟩
  push Not at hn
  replace hn : 3 ≤ n := hn
  have hA0 : 0 ≤ expN k n := expN_nonneg hn
  have hb := expN_shift_le (k := k) (k' := k') hn hk
  have hNA := lgN_le_nside (m := m) hn hk1 hk hm
  -- the m-side value
  set B : ℝ := if 2 ≤ m then expM k m else (k : ℝ) * m with hB
  have hEq : Eref k n m = min (expN k n) B := by
    simp only [Eref, if_pos hn, hB]
  have hB0 : 0 ≤ B := by
    simp only [hB]; split_ifs
    · exact expM_nonneg k m
    · positivity
  have hmB : expM k' (m + 4) ≤ 5 * B ∧ lg ((n + m + k' + 2 : ℕ) : ℝ) ≤ 5 * (B + 1) := by
    by_cases hm2 : 2 ≤ m
    · simp only [hB, if_pos hm2]
      have := expM_shift_le (k := k) (k' := k') hm2 hk
      exact ⟨by linarith [expM_nonneg k m], lgN_le_mside hm2 hk1 hk hnm⟩
    · have hm1 : m = 1 := by
        rcases Nat.lt_or_ge m 1 with h | h
        · have : m = 0 := by omega
          subst this; simp at hnm; omega
        · omega
      subst hm1
      simp only [hB, if_neg hm2]
      exact ⟨expM_five_le hk, lgN_le_mone hk1 hk hnm⟩
  rw [hEq]
  rcases le_total (expN k n) B with h | h
  · rw [min_eq_left h]
    exact ⟨(min_le_right _ _).trans (by linarith), by linarith⟩
  · rw [min_eq_right h]
    exact ⟨(min_le_left _ _).trans (by linarith [hmB.1]), by linarith [hmB.2]⟩

theorem thm1_bound (C d : ℕ) : ∃ C' : ℕ, ∀ k k' n m : ℕ, 1 ≤ k' → k' ≤ k → k' ≤ 2 * n →
    n ≤ k' * m → m ≤ (2 * n + 1) ^ k' →
    (timeMin C k' (m + 4) (n + 4) : ℝ) + ((n + m + k' + 2 : ℕ) : ℝ) ^ d ≤
      (2 : ℝ) ^ ((C' : ℝ) * (Eref k n m + 1)) := by
  refine ⟨400 * C + 20 * d + 1, fun k k' n m hk1 hk hk2 hnm hm => ?_⟩
  obtain ⟨h1, h2⟩ := core_bound hk1 hk hk2 hnm hm
  set E := Eref k n m
  have hE := Eref_nonneg k n m
  set K : ℝ := 400 * C + 20 * d
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hT : (timeMin C k' (m + 4) (n + 4) : ℝ) ≤ (2 : ℝ) ^ (K * (E + 1)) := by
    refine (timeMin_le_rpow _ _ _ _).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have := mul_le_mul_of_nonneg_left h1 hC
    nlinarith
  have hP : ((n + m + k' + 2 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ (K * (E + 1)) := by
    have hNpos : (0 : ℝ) < ((n + m + k' + 2 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_logb two_pos (by norm_num) hNpos, ← Real.rpow_mul_natCast (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have := mul_le_mul_of_nonneg_right h2 hd
    change lg _ * (d : ℝ) ≤ _
    nlinarith
  have hcast : (((400 * C + 20 * d + 1 : ℕ) : ℝ)) = K + 1 := by push_cast; ring
  rw [hcast]
  calc (timeMin C k' (m + 4) (n + 4) : ℝ) + ((n + m + k' + 2 : ℕ) : ℝ) ^ d
      ≤ (2 : ℝ) ^ (K * (E + 1)) + (2 : ℝ) ^ (K * (E + 1)) := add_le_add hT hP
    _ = (2 : ℝ) ^ (K * (E + 1) + 1) := by rw [Real.rpow_add_one two_ne_zero]; ring
    _ ≤ (2 : ℝ) ^ ((K + 1) * (E + 1)) := by
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        nlinarith

end ClosureETH

#print axioms ClosureETH.pow_le_exp
#print axioms ClosureETH.eth_small
#print axioms ClosureETH.timeMin_three_le
#print axioms ClosureETH.thm1_bound
