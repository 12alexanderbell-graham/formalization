import Mathlib

/-! # Target O, family O9: the Flint–Hills series converges (run 2026-12-10T0628Z).

Helper module `Closure.PiExpFlintHills`. From the first conjunct of the frozen statement
(`|π - p/q| ≥ q^(-ν)` for `q ≥ Q(ν)`, used at `ν = 9/4`) we prove that
`∑_{n ≥ 1} 1/(n³ sin² n)` converges (Alekseyev's argument):
* `unif`: `d ≤ b^5 |a - bπ|^4` for all integers `a`, `b > 0` (frozen bound for `b ≥ Q`; for `b < Q`
  the minimum of `dist(bπ, ℤ)^4` over finitely many `b`, positive since `π` is irrational);
* `sin_bound`, `term_bound`: with `e(n) = n - round(n/π) π`, `|sin n| ≥ (2/π)|e(n)|`;
* `spacing`: `s`-separated reals with `|e| ≥ s` have `∑ 1/e² ≤ 4/s²` (floor map is injective);
* `block`: on `[16^j, 16^(j+1))` the values `e(n)` are `s`-separated with `s = d/32^(j+1)`,
  giving a block sum `≤ (1024 π²/d²) (1/4)^j`; `dyadic` sums the blocks.
Imports only Mathlib. -/

open Real

namespace Closure.PiExpFlintHills

/-- From the frozen bound at ν = 9/4: for q ≥ Q, `1 ≤ q^5 |p - qπ|^4`. -/
theorem big_q {p q : ℤ} (hq : 0 < q)
    (h : (q : ℝ) ^ (-(9 / 4 : ℝ)) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) :
    1 ≤ (q : ℝ) ^ 5 * |(p : ℝ) - q * π| ^ 4 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set y := |Real.pi - (p : ℝ) / (q : ℝ)|
  have h4 : ((q : ℝ) ^ (-(9 / 4 : ℝ))) ^ 4 ≤ y ^ 4 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hq'.le _) h 4
  have e1 : ((q : ℝ) ^ (-(9 / 4 : ℝ))) ^ 4 = ((q : ℝ) ^ 9)⁻¹ := by
    rw [← Real.rpow_mul_natCast hq'.le]
    rw [show (-(9 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -((9 : ℕ) : ℝ) by norm_num]
    rw [Real.rpow_neg hq'.le, Real.rpow_natCast]
  have e2 : |(p : ℝ) - q * π| = q * y := by
    rw [show (p : ℝ) - q * π = -(q * (Real.pi - p / q)) by field_simp; ring]
    rw [abs_neg, abs_mul, abs_of_pos hq']
  rw [e1] at h4
  rw [e2]
  rw [mul_pow, ← mul_assoc, ← pow_add]
  have : (0 : ℝ) < (q : ℝ) ^ 9 := by positivity
  calc (1 : ℝ) = (q : ℝ) ^ 9 * ((q : ℝ) ^ 9)⁻¹ := by field_simp
    _ ≤ (q : ℝ) ^ (5 + 4) * y ^ 4 := by norm_num; exact mul_le_mul_of_nonneg_left h4 this.le

/-- Uniform bound: `d ≤ b^5 |a - bπ|^4` for all `b > 0`. -/
theorem unif (h : ∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ a b : ℤ, 0 < b → d ≤ (b : ℝ) ^ 5 * |(a : ℝ) - b * π| ^ 4 := by
  obtain ⟨Q, hQ2, hQ⟩ := h (9 / 4) (by norm_num)
  let g : ℤ → ℝ := fun b => |(b : ℝ) * π - round ((b : ℝ) * π)| ^ 4
  have hne : (Finset.Icc (1 : ℤ) Q).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image _ g hne
  have hb0' : (1 : ℤ) ≤ b0 := (Finset.mem_Icc.1 hb0).1
  have hgpos : 0 < g b0 := by
    have hirr : Irrational ((b0 : ℝ) * π) := irrational_pi.intCast_mul (by omega)
    have : (b0 : ℝ) * π - round ((b0 : ℝ) * π) ≠ 0 := sub_ne_zero.2 (hirr.ne_int _)
    positivity
  refine ⟨min 1 (g b0), lt_min one_pos hgpos, min_le_left _ _, fun a b hb => ?_⟩
  by_cases hbQ : Q ≤ b
  · exact (min_le_left _ _).trans (big_q hb (by simpa using hQ a b hbQ))
  · have hbmem : b ∈ Finset.Icc (1 : ℤ) Q := Finset.mem_Icc.2 ⟨hb, by omega⟩
    refine (min_le_right _ _).trans ((hmin b hbmem).trans ?_)
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hb)
    have h2 : g b ≤ |(a : ℝ) - b * π| ^ 4 := by
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_sub_comm (a : ℝ)]; exact round_le ((b : ℝ) * π) a
    calc g b ≤ |(a : ℝ) - b * π| ^ 4 := h2
      _ = 1 * |(a : ℝ) - b * π| ^ 4 := by ring
      _ ≤ (b : ℝ) ^ 5 * |(a : ℝ) - b * π| ^ 4 := by gcongr


theorem sep_pos {d s : ℝ} (hd : ∀ a b : ℤ, 0 < b → d ≤ (b : ℝ) ^ 5 * |(a : ℝ) - b * π| ^ 4)
    (hs0 : 0 ≤ s) {M : ℕ} (hsM : s ^ 4 * (M : ℝ) ^ 5 ≤ d) (a b : ℤ) (hb : 0 < b)
    (hbM : b ≤ M) : s ≤ |(a : ℝ) - b * π| := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbM' : (b : ℝ) ≤ M := by exact_mod_cast hbM
  have hM : (0 : ℝ) < M := by linarith
  have h1 := hd a b hb
  have h2 : (b : ℝ) ^ 5 * |(a : ℝ) - b * π| ^ 4 ≤ (M : ℝ) ^ 5 * |(a : ℝ) - b * π| ^ 4 := by
    gcongr
  have h3 : s ^ 4 ≤ |(a : ℝ) - b * π| ^ 4 := by
    have : (M : ℝ) ^ 5 * s ^ 4 ≤ (M : ℝ) ^ 5 * |(a : ℝ) - b * π| ^ 4 := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  exact (pow_le_pow_iff_left₀ hs0 (abs_nonneg _) (by norm_num)).1 h3

theorem sep {d s : ℝ} (hd : ∀ a b : ℤ, 0 < b → d ≤ (b : ℝ) ^ 5 * |(a : ℝ) - b * π| ^ 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {M : ℕ} (hsM : s ^ 4 * (M : ℝ) ^ 5 ≤ d) (a b : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hbM : |b| ≤ M) : s ≤ |(a : ℝ) - b * π| := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have := sep_pos hd hs0 hsM (-a) (-b) (by omega) (by rw [abs_of_neg hb] at hbM; exact hbM)
    rw [show ((-a : ℤ) : ℝ) - ((-b : ℤ) : ℝ) * π = -((a : ℝ) - b * π) by push_cast; ring,
      abs_neg] at this
    exact this
  · have ha : a ≠ 0 := by tauto
    have : (1 : ℝ) ≤ |(a : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
    simp only [Int.cast_zero, zero_mul, sub_zero]
    linarith
  · exact sep_pos hd hs0 hsM a b hb (by rw [abs_of_pos hb] at hbM; exact hbM)

/-- One-sided spacing: positive, `s`-separated reals have `∑ 1/x² ≤ 2/s²`. -/
theorem spacing_pos {ι : Type*} (S : Finset ι) (x : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (hx : ∀ i ∈ S, s ≤ x i) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≤ |x i - x j|) :
    ∑ i ∈ S, 1 / x i ^ 2 ≤ 2 / s ^ 2 := by
  let f : ι → ℕ := fun i => ⌊x i / s⌋₊
  have hf1 : ∀ i ∈ S, 1 ≤ f i := by
    intro i hi
    exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hs]; linarith [hx i hi])
  have hinj : Set.InjOn f S := by
    intro i hi j hj hij
    by_contra hne
    have h := hsep i hi j hj hne
    have a1 := Nat.floor_le (div_nonneg (hs.le.trans (hx i hi)) hs.le)
    have a2 := Nat.lt_floor_add_one (x i / s)
    have b1 := Nat.floor_le (div_nonneg (hs.le.trans (hx j hj)) hs.le)
    have b2 := Nat.lt_floor_add_one (x j / s)
    have hij' : (f i : ℝ) = f j := by exact_mod_cast hij
    simp only [f] at hij'
    have : |x i / s - x j / s| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
    linarith
  have hterm : ∀ i ∈ S, 1 / x i ^ 2 ≤ 1 / s ^ 2 * ((f i : ℝ) ^ 2)⁻¹ := by
    intro i hi
    have hfi : (1 : ℝ) ≤ f i := by exact_mod_cast hf1 i hi
    have hle : (f i : ℝ) * s ≤ x i := by
      have := Nat.floor_le (div_nonneg (hs.le.trans (hx i hi)) hs.le)
      rwa [le_div_iff₀ hs] at this
    rw [one_div_mul_eq_div, div_eq_mul_inv, one_mul, div_eq_mul_inv, ← mul_inv, ← mul_pow]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) hle 2
  calc ∑ i ∈ S, 1 / x i ^ 2 ≤ ∑ i ∈ S, 1 / s ^ 2 * ((f i : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
    _ = 1 / s ^ 2 * ∑ k ∈ S.image f, ((k : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ 1 / s ^ 2 * ∑ k ∈ Finset.Ioo 0 ((S.image f).sup id + 1), ((k : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_Ioo]
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
          refine ⟨hf1 i hi, Nat.lt_succ_of_le ?_⟩
          exact Finset.le_sup (f := id) hk
        · intro k _ _; positivity
    _ ≤ 1 / s ^ 2 * (2 / ((0 : ℕ) + 1)) := by
        gcongr; exact sum_Ioo_inv_sq_le 0 _
    _ = 2 / s ^ 2 := by simp; ring

/-- Two-sided spacing: `∑ 1/e² ≤ 4/s²` for `s`-separated reals with `|e| ≥ s`. -/
theorem spacing {ι : Type*} (S : Finset ι) (e : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (he : ∀ i ∈ S, s ≤ |e i|) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≤ |e i - e j|) :
    ∑ i ∈ S, 1 / e i ^ 2 ≤ 4 / s ^ 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => 0 < e i)]
  have h1 : ∑ i ∈ S.filter (fun i => 0 < e i), 1 / e i ^ 2 ≤ 2 / s ^ 2 := by
    apply spacing_pos _ _ hs
    · intro i hi
      rw [Finset.mem_filter] at hi
      have := he i hi.1; rwa [abs_of_pos hi.2] at this
    · intro i hi j hj hij
      exact hsep i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij
  have h2 : ∑ i ∈ S.filter (fun i => ¬ 0 < e i), 1 / (-e i) ^ 2 ≤ 2 / s ^ 2 := by
    apply spacing_pos _ _ hs
    · intro i hi
      rw [Finset.mem_filter] at hi
      have := he i hi.1; rwa [abs_of_nonpos (not_lt.1 hi.2)] at this
    · intro i hi j hj hij
      have := hsep i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij
      rwa [show -e i - -e j = -(e i - e j) by ring, abs_neg]
  simp only [neg_sq] at h2
  calc _ ≤ 2 / s ^ 2 + 2 / s ^ 2 := add_le_add h1 h2
    _ = 4 / s ^ 2 := by ring

/-- `|n - kπ| ≤ π/2` and `(2/π)|n - kπ| ≤ |sin n|` with `k = round (x/π)`. -/
theorem sin_bound (x : ℝ) :
    |x - round (x / π) * π| ≤ π / 2 ∧ 2 / π * |x - round (x / π) * π| ≤ |Real.sin x| := by
  have hpi := Real.pi_pos
  have h1 : |x - round (x / π) * π| ≤ π / 2 := by
    have := abs_sub_round (x / π)
    rw [show x - round (x / π) * π = π * (x / π - round (x / π)) by field_simp, abs_mul,
      abs_of_pos hpi]
    nlinarith
  refine ⟨h1, ?_⟩
  have := Real.mul_abs_le_abs_sin h1
  rwa [Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul] at this

theorem term_bound {n N : ℕ} (hN : 0 < N) (hn : N ≤ n) {e : ℝ} (he0 : e ≠ 0)
    (he : 2 / π * |e| ≤ |Real.sin n|) :
    1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2) ≤ π ^ 2 / (4 * (N : ℝ) ^ 3) * (1 / e ^ 2) := by
  have hpi := Real.pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (2 / π * |e|) ^ 2 ≤ Real.sin n ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) he 2
  have hpos : 0 < (N : ℝ) ^ 3 * (2 / π * |e|) ^ 2 := by positivity
  calc 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2) ≤ 1 / ((N : ℝ) ^ 3 * (2 / π * |e|) ^ 2) := by
        apply one_div_le_one_div_of_le hpos
        gcongr
    _ = π ^ 2 / (4 * (N : ℝ) ^ 3) * (1 / e ^ 2) := by
        rw [mul_pow, div_pow, sq_abs]; field_simp; ring


/-- The Flint–Hills term (with junk value `0` at `n = 0`, since `1/0 = 0`). -/
noncomputable def fh (n : ℕ) : ℝ := 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2)

theorem fh_zero : fh 0 = 0 := by simp [fh]

theorem fh_nonneg (n : ℕ) : 0 ≤ fh n := by unfold fh; positivity

theorem k_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ round ((n : ℝ) / π) ∧ round ((n : ℝ) / π) ≤ n := by
  have hpi := Real.pi_gt_three
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := abs_sub_round ((n : ℝ) / π)
  rw [abs_le] at h
  have hx0 : 0 ≤ (n : ℝ) / π := by positivity
  have hx1 : (n : ℝ) / π ≤ n / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
  constructor
  · have : (-1 : ℝ) < round ((n : ℝ) / π) := by linarith
    have : (-1 : ℤ) < round ((n : ℝ) / π) := by exact_mod_cast this
    omega
  · have : (round ((n : ℝ) / π) : ℝ) ≤ ((n : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- Block bound over `[16^j, 16^(j+1))`. -/
theorem block {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hd : ∀ a b : ℤ, 0 < b → d ≤ (b : ℝ) ^ 5 * |(a : ℝ) - b * π| ^ 4) (j : ℕ) :
    ∑ n ∈ Finset.Ico (16 ^ j) (16 ^ (j + 1)), fh n ≤ 1024 * π ^ 2 / d ^ 2 * (1 / 4) ^ j := by
  have hpi := Real.pi_pos
  set N : ℕ := 16 ^ j with hNdef
  set M : ℕ := 16 ^ (j + 1) with hMdef
  set s : ℝ := d / 32 ^ (j + 1) with hsdef
  have hN : 0 < N := by positivity
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hsdef, div_le_one (by positivity)]
    exact hd1.trans (one_le_pow₀ (by norm_num))
  have hsM : s ^ 4 * (M : ℝ) ^ 5 ≤ d := by
    have e : ((32 : ℝ) ^ (j + 1)) ^ 4 = ((16 : ℝ) ^ (j + 1)) ^ 5 := by
      rw [← pow_mul, ← pow_mul, mul_comm, pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsdef, hMdef, div_pow, Nat.cast_pow, Nat.cast_ofNat, e, div_mul_cancel₀ _ (by positivity)]
    exact pow_le_of_le_one hd0.le hd1 (by norm_num)
  let k : ℕ → ℤ := fun n => round ((n : ℝ) / π)
  let e : ℕ → ℝ := fun n => (n : ℝ) - round ((n : ℝ) / π) * π
  have hmem : ∀ n ∈ Finset.Ico N M, 1 ≤ n ∧ n < M := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact ⟨le_trans (Nat.one_le_iff_ne_zero.2 hN.ne') hn.1, hn.2⟩
  have hkM : ∀ n ∈ Finset.Ico N M, 0 ≤ k n ∧ k n ≤ M := by
    intro n hn
    obtain ⟨h1, h2⟩ := hmem n hn
    obtain ⟨k0, k1⟩ := k_bounds n h1
    exact ⟨k0, by simp only [k]; omega⟩
  have he : ∀ n ∈ Finset.Ico N M, s ≤ |e n| := by
    intro n hn
    obtain ⟨h1, -⟩ := hmem n hn
    obtain ⟨k0, k1⟩ := hkM n hn
    have := sep hd hs.le hs1 hsM (n : ℤ) (k n) (Or.inl (by omega))
      (by rw [abs_of_nonneg k0]; exact k1)
    simpa [e, k] using this
  have hsep : ∀ n ∈ Finset.Ico N M, ∀ m ∈ Finset.Ico N M, n ≠ m → s ≤ |e n - e m| := by
    intro n hn m hm hnm
    obtain ⟨k0, k1⟩ := hkM n hn
    obtain ⟨l0, l1⟩ := hkM m hm
    have := sep hd hs.le hs1 hsM ((n : ℤ) - m) (k n - k m) (Or.inl (by omega))
      (abs_le.2 ⟨by omega, by omega⟩)
    have eq : e n - e m = (((n : ℤ) - m : ℤ) : ℝ) - ((k n - k m : ℤ) : ℝ) * π := by
      simp only [e, k]; push_cast; ring
    rw [eq]; exact this
  have hterm : ∀ n ∈ Finset.Ico N M, fh n ≤ π ^ 2 / (4 * (N : ℝ) ^ 3) * (1 / e n ^ 2) := by
    intro n hn
    have he0 : e n ≠ 0 := by
      intro h0; have := he n hn; rw [h0, abs_zero] at this; linarith
    exact term_bound hN (Finset.mem_Ico.1 hn).1 he0 (sin_bound (n : ℝ)).2
  calc ∑ n ∈ Finset.Ico N M, fh n
      ≤ ∑ n ∈ Finset.Ico N M, π ^ 2 / (4 * (N : ℝ) ^ 3) * (1 / e n ^ 2) := Finset.sum_le_sum hterm
    _ = π ^ 2 / (4 * (N : ℝ) ^ 3) * ∑ n ∈ Finset.Ico N M, 1 / e n ^ 2 := by rw [Finset.mul_sum]
    _ ≤ π ^ 2 / (4 * (N : ℝ) ^ 3) * (4 / s ^ 2) := by
        gcongr; exact spacing _ e hs he hsep
    _ = 1024 * π ^ 2 / d ^ 2 * (1 / 4) ^ j := by
        have e16 : (N : ℝ) = ((2 : ℝ) ^ j) ^ 4 := by
          rw [hNdef, Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
        have e32 : (32 : ℝ) ^ (j + 1) = 32 * ((2 : ℝ) ^ j) ^ 5 := by
          rw [pow_succ, ← pow_mul, mul_comm j 5, pow_mul]; norm_num; ring
        have e4 : (1 / 4 : ℝ) ^ j = 1 / ((2 : ℝ) ^ j) ^ 2 := by
          rw [one_div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
        have ht : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        rw [e16, hsdef, e32, e4]
        field_simp
        ring

theorem dyadic {C : ℝ}
    (hb : ∀ j : ℕ, ∑ n ∈ Finset.Ico (16 ^ j) (16 ^ (j + 1)), fh n ≤ C * (1 / 4) ^ j) (J : ℕ) :
    ∑ n ∈ Finset.range (16 ^ J), fh n ≤ C * (4 / 3) * (1 - (1 / 4) ^ J) := by
  induction J with
  | zero => simp [fh_zero]
  | succ J ih =>
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J))]
    have := hb J
    rw [pow_succ (1 / 4 : ℝ)]
    nlinarith

theorem fh_summable (h : ∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) : Summable fh := by
  obtain ⟨d, hd0, hd1, hd⟩ := unif h
  have hC : 0 ≤ 1024 * π ^ 2 / d ^ 2 := by positivity
  refine summable_of_sum_range_le fh_nonneg (c := 1024 * π ^ 2 / d ^ 2 * (4 / 3)) fun n => ?_
  calc ∑ i ∈ Finset.range n, fh i ≤ ∑ i ∈ Finset.range (16 ^ n), fh i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_subset_range.2 (Nat.lt_pow_self (by norm_num)).le
        · intro i _ _; exact fh_nonneg i
    _ ≤ 1024 * π ^ 2 / d ^ 2 * (4 / 3) * (1 - (1 / 4) ^ n) := dyadic (block hd0 hd1 hd) n
    _ ≤ 1024 * π ^ 2 / d ^ 2 * (4 / 3) := by
        have : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
        nlinarith

/-- The Flint–Hills series converges (summable form, indexed from `n = 1`), from the first
conjunct of the frozen statement. -/
theorem flintHills_summable (h : ∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) :
    Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.sin ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have := (summable_nat_add_iff (f := fh) 1).2 (fh_summable h)
  exact this

/-- The Flint–Hills series converges (partial sums over `[1, N]` have a finite limit). -/
theorem flintHills_tendsto (h : ∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) :
    ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2))
      Filter.atTop (nhds L) := by
  obtain ⟨L, hL⟩ := fh_summable h
  refine ⟨L, (hL.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun N => ?_⟩
  change ∑ n ∈ Finset.range (N + 1), fh n = ∑ n ∈ Finset.Icc 1 N, fh n
  symm
  apply Finset.sum_subset
  · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
  · intro x hx hx'
    have : x = 0 := by
      rw [Finset.mem_range] at hx; rw [Finset.mem_Icc] at hx'; omega
    rw [this, fh_zero]

end Closure.PiExpFlintHills
