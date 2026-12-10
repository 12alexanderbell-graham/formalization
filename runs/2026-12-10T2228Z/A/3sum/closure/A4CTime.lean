import Closure.A4CProg

/-!
# A4, reader C: the time and size side conditions (writer 3, run 2026-12-10T2228Z)

Real-valued forms of `EndStatement.BigO`, the word size `W = c * clog 2 (n + 2)` against `log2`, the
eventual size and name bounds, the signed decoding of a bit vector, and two `rpow` comparisons.
-/

namespace A4C

open Reader3SC Filter

theorem bigO_real (T : ℕ → ℕ) (r : ℚ) (hr : 0 ≤ r) (h : EndStatement.BigO T r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 2, (T n : ℝ) ≤ K * (n : ℝ) ^ (r : ℝ) := by
  obtain ⟨K, hK⟩ := h
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have hd0 : r.den ≠ 0 := r.den_nz
  refine ⟨(K : ℝ) ^ ((r.den : ℝ)⁻¹), by positivity, fun n hn => ?_⟩
  have key : ((T n : ℝ)) ^ r.den ≤ (K : ℝ) * (n : ℝ) ^ r.num.toNat := by exact_mod_cast hK n hn
  have hcast : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hr' : (r : ℝ) = (r.num.toNat : ℝ) * (r.den : ℝ)⁻¹ := by
    rw [hcast, Rat.cast_def, div_eq_mul_inv]
  calc (T n : ℝ) = (((T n : ℝ)) ^ r.den) ^ ((r.den : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) hd0).symm
    _ ≤ ((K : ℝ) * (n : ℝ) ^ r.num.toNat) ^ ((r.den : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) key (by positivity)
    _ = (K : ℝ) ^ ((r.den : ℝ)⁻¹) * (n : ℝ) ^ (r : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), hr', Real.rpow_mul hn0,
          Real.rpow_natCast]

theorem log2_le_clog (n : ℕ) : Nat.log2 n + 1 ≤ Nat.clog 2 (n + 2) := by
  rw [Nat.log2_eq_log_two]
  have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.log 2 n ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp h); omega
  by_contra hc
  have hc' : Nat.clog 2 (n + 2) ≤ Nat.log 2 n := by omega
  have := Nat.pow_le_pow_right (by norm_num : 2 > 0) hc'
  omega

theorem clog_pos (n : ℕ) : 1 ≤ Nat.clog 2 (n + 2) := by
  have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  rcases Nat.eq_zero_or_pos (Nat.clog 2 (n + 2)) with h | h
  · rw [h] at h1; simp at h1
  · exact h

/-- Words grow faster than any quadratic: with `c ≥ 3`, eventually `A (n+1)² + A < 2^(W-1)`. -/
theorem eventually_size (c : ℕ) (hc : 3 ≤ c) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (n + 1) ^ 2 + A < 2 ^ (c * Nat.clog 2 (n + 2) - 1) := by
  filter_upwards [eventually_ge_atTop (2 * A)] with n hn
  have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have hL := clog_pos n
  set L := Nat.clog 2 (n + 2)
  have h2 : 2 ^ (3 * L - 1) ≤ 2 ^ (c * L - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by have := Nat.mul_le_mul_right L hc; omega)
  have h3 : 2 * 2 ^ (3 * L - 1) = (2 ^ L) ^ 3 := by
    rw [← pow_mul, ← pow_succ']; congr 1; omega
  have h4 : (n + 2) ^ 3 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left h1 3
  have h6 : 2 * A * (n + 2) ^ 2 ≤ n * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hn
  have h5 : 2 * (A * (n + 1) ^ 2 + A) < (n + 2) ^ 3 := by nlinarith
  generalize 2 ^ (3 * L - 1) = P at *
  generalize 2 ^ (c * L - 1) = Q at *
  generalize (2 ^ L) ^ 3 = Z at *
  generalize (n + 2) ^ 3 = Y at *
  generalize A * (n + 1) ^ 2 = X at *
  omega

theorem namesOK_eventually (P : List EndStatement.Instr) (c : ℕ) (hc : 1 ≤ c) :
    ∀ᶠ n : ℕ in atTop, NamesOK (c * Nat.clog 2 (n + 2)) P := by
  set M := ((P.flatMap names).map Int.natAbs).sum
  filter_upwards [eventually_ge_atTop (2 * M)] with n hn
  intro ins hins i hi
  have hM : i.natAbs ≤ M :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨ins, hins, hi⟩))
  have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have hL := clog_pos n
  set L := Nat.clog 2 (n + 2)
  have h2 : 2 ^ L ≤ 2 ^ (c * L) :=
    Nat.pow_le_pow_right (by norm_num) (by have := Nat.mul_le_mul_right L hc; omega)
  have h3 : 2 ^ (c * L) = 2 * 2 ^ (c * L - 1) := by
    rw [← pow_succ']; congr 1; have := Nat.mul_le_mul_right L hc; omega
  have h4 : i.natAbs < 2 ^ (c * L - 1) := by omega
  have h5 : ((i.natAbs : ℕ) : ℤ) < (2 : ℤ) ^ (c * L - 1) := by exact_mod_cast h4
  rw [Int.natCast_natAbs] at h5
  have h6 := abs_lt.mp h5
  exact ⟨h6.1.le, h6.2⟩

theorem decodeInt_toNat (W : ℕ) (hW : 1 ≤ W) (x : BitVec W) : decodeInt W x.toNat = x.toInt := by
  unfold decodeInt
  rw [BitVec.toInt_eq_toNat_cond]
  have hp : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  by_cases h : x.toNat < 2 ^ (W - 1)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]; push_cast; rfl

theorem natAbs_le_ceil (ν : ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℤ) (h : |(x : ℝ)| ≤ (n : ℝ) ^ ν) :
    x.natAbs ≤ n ^ ⌈ν⌉₊ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ ν ≤ (n : ℝ) ^ (⌈ν⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn' (Nat.le_ceil ν)
  rw [Real.rpow_natCast] at h1
  have h2 : ((x.natAbs : ℕ) : ℝ) ≤ ((n ^ ⌈ν⌉₊ : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs]; push_cast; linarith
  exact_mod_cast h2

theorem pow_le_rpow (e : ℕ) (r : ℝ) (her : (e : ℝ) ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ e ≤ (n : ℝ) ^ r := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) her

end A4C

#print axioms A4C.bigO_real
#print axioms A4C.log2_le_clog
#print axioms A4C.eventually_size
#print axioms A4C.namesOK_eventually
#print axioms A4C.decodeInt_toNat
#print axioms A4C.natAbs_le_ceil
#print axioms A4C.pow_le_rpow
