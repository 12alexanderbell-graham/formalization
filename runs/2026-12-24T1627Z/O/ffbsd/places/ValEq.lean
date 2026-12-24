import Mathlib

/-!
# Two normalized discrete valuations with nested integers are equal (general tool, Mathlib only)

Run 2026-12-24T1627Z, places half of piece (v) of the curve-model route
(`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`): reader A's places of a function field are the surjective
valuations `K → ℤᵐ⁰`. A valuation of that kind is determined by its valuation ring, and even by any lower bound for it:
if the integers of `v` lie in the integers of `w` and both are surjective, then `v = w`.
-/

namespace FFCurveFin

open WithZero

variable {K : Type*} [Field K]

theorem ne_zero_of_val_ne_zero {v : Valuation K ℤᵐ⁰} {a : K} (h : v a ≠ 0) : a ≠ 0 := by
  rintro rfl; simp at h

/-- If the integers of `v` lie in those of `w` and `w` is surjective, then `v a < 1` forces `w a < 1`. -/
theorem lt_one_of_le (v w : Valuation K ℤᵐ⁰) (hw : Function.Surjective w)
    (hle : ∀ a, v a ≤ 1 → w a ≤ 1) (a : K) (ha : v a < 1) : w a < 1 := by
  refine lt_of_le_of_ne (hle a ha.le) fun h1 => ?_
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  -- every `b` then has `w b ≤ 1`
  have hall : ∀ b : K, w b ≤ 1 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    have hvb : v b ≠ 0 := (Valuation.ne_zero_iff v).mpr hb0
    have hva : v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha0
    set m := (v b).log
    set n := (v a).log
    have hn : n < 0 := by
      have : exp n < exp 0 := by rw [exp_log hva]; simpa using ha
      exact exp_lt_exp.mp this
    have key : v (b * a ^ m.natAbs) ≤ 1 := by
      rw [Valuation.map_mul, Valuation.map_pow, ← exp_log hvb, ← exp_log hva, ← exp_nsmul, ← exp_add]
      rw [show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp]
      have h1' : (m.natAbs : ℤ) * n ≤ -(m.natAbs : ℤ) := by nlinarith [Int.natCast_nonneg m.natAbs]
      have hm : m ≤ (m.natAbs : ℤ) := Int.le_natAbs
      simp only [nsmul_eq_mul, Int.natCast_natAbs] at h1' hm ⊢
      linarith
    have := hle _ key
    rwa [Valuation.map_mul, Valuation.map_pow, h1, one_pow, mul_one] at this
  obtain ⟨b, hb⟩ := hw (exp 1)
  have := hall b
  rw [hb, show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp] at this
  omega

/-- `v y = 1 → w y = 1` under the same hypotheses. -/
theorem eq_one_of_le (v w : Valuation K ℤᵐ⁰) (hle : ∀ a, v a ≤ 1 → w a ≤ 1) (y : K) (hy : v y = 1) :
    w y = 1 := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  refine le_antisymm (hle y hy.le) ?_
  have h2 := hle y⁻¹ (by rw [map_inv₀, hy, inv_one])
  rw [map_inv₀] at h2
  have hw0 : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy0
  exact (inv_le_one₀ (zero_lt_iff.mpr hw0)).mp h2

/-- **Two surjective `ℤᵐ⁰`-valuations on a field with the integers of `v` inside those of `w` are equal.** -/
theorem val_eq_of_le (v w : Valuation K ℤᵐ⁰) (hv : Function.Surjective v) (hw : Function.Surjective w)
    (hle : ∀ a, v a ≤ 1 → w a ≤ 1) : v = w := by
  obtain ⟨π, hπ⟩ := hv (exp (-1))
  have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact exp_ne_zero hπ.symm
  -- `w π = exp (-1)`
  have hwπ : w π = exp (-1) := by
    have hlt : w π < 1 := lt_one_of_le v w hw hle π (by rw [hπ]; decide)
    have hge : exp (-1) ≤ w π := by
      by_contra hcon
      push Not at hcon
      obtain ⟨c, hc⟩ := hw (exp (-1))
      have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact exp_ne_zero hc.symm
      have hvc : v c < 1 := by
        by_contra hcon2
        push Not at hcon2
        -- `v c⁻¹ ≤ 1`, so `w c⁻¹ ≤ 1`, so `w c ≥ 1`
        have : v c⁻¹ ≤ 1 := by
          rw [map_inv₀]; exact inv_le_one_of_one_le₀ hcon2
        have h3 := hle _ this
        rw [map_inv₀, hc] at h3
        exact absurd h3 (by decide)
      have hvc' : v c ≤ exp (-1) := by
        have hvc0 : v c ≠ 0 := (Valuation.ne_zero_iff v).mpr hc0
        rw [← exp_log hvc0] at hvc ⊢
        rw [exp_le_exp]
        have : (v c).log < 0 := exp_lt_exp.mp (by simpa using hvc)
        omega
      have h4 : v (c / π) ≤ 1 := by
        rw [map_div₀, hπ]
        exact div_le_one_of_le₀ hvc' zero_le
      have h5 := hle _ h4
      rw [map_div₀, hc] at h5
      have hwπ0 : w π ≠ 0 := (Valuation.ne_zero_iff w).mpr hπ0
      have : exp (-1) ≤ w π := by
        rwa [div_le_one₀ (zero_lt_iff.mpr hwπ0)] at h5
      exact absurd this (not_le.mpr hcon)
    have hwπ0 : w π ≠ 0 := (Valuation.ne_zero_iff w).mpr hπ0
    rw [← exp_log hwπ0] at hlt hge ⊢
    rw [exp_le_exp] at hge
    have : (w π).log < 0 := exp_lt_exp.mp (by simpa using hlt)
    congr 1; omega
  ext x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hvx0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx0
  set m := (v x).log
  have hy : v (x * π ^ m) = 1 := by
    rw [Valuation.map_mul, map_zpow₀, hπ, ← exp_log hvx0, ← exp_zsmul, ← exp_add]
    simp [m]
  have hwy := eq_one_of_le v w hle _ hy
  rw [Valuation.map_mul, map_zpow₀, hwπ] at hwy
  have hv' : v x = exp m := (exp_log hvx0).symm
  rw [hv']
  have hne : (exp (-1 : ℤ) : ℤᵐ⁰) ^ m ≠ 0 := zpow_ne_zero _ (by decide)
  rw [← exp_zsmul] at hwy hne
  rw [eq_inv_of_mul_eq_one_left hwy, ← exp_neg]
  simp

end FFCurveFin
