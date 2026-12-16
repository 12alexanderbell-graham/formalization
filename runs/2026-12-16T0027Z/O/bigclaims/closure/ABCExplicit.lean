import Mathlib
import Readings.BigA
import Readings.BigB
import Readings.BigC
import ComparatorChallenges.EffectiveABC

/-!
Closure for `reading_abc_explicit` (readers A, B, C) against `ComparatorChallenges/EffectiveABC.lean`.

The frozen file does NOT state `c ≤ max{tow₆(10¹⁵N), rad^{1+ε}}`.  Its relevant theorems are
`Effective.log_radical_bound` (for `log c ≥ heightThreshold η`: `(1-η) log c < log rad(abc)`) and
`Effective.explicit_abc_bound` (`c ≤ cutoff δ · rad^{1+δ}`, multiplier form).  We derive the reading from
`log_radical_bound` (taking `η = ε/(1+2ε)`, so `1/(1-η) ≤ 1+ε`) plus an explicit tower estimate
`3^(heightThreshold η) ≤ tow₄(50m+3) ≤ tow₆(10¹⁵ N)`, `m = ⌈64000/η⌉₊ ≤ 64000⌈1/ε⌉₊ + 128000`.
This is in a separate file from `Closure.BigABC` because `ClassicalABC` and `EffectiveABC` both define
`OAI.NumberTheory.ABC.radical`, so they cannot be imported together.
-/

namespace TargetO.BigABCExplicit

open OAI.NumberTheory.ABC


def towN : ℕ → ℕ → ℕ
  | 0, t => t
  | j + 1, t => 2 ^ towN j t

lemma towN_mono_t {x y : ℕ} (h : x ≤ y) : ∀ j, towN j x ≤ towN j y
  | 0 => h
  | j + 1 => Nat.pow_le_pow_right (by norm_num) (towN_mono_t h j)

lemma towN_le_succ (t : ℕ) : ∀ j, towN j t ≤ towN (j + 1) t
  | 0 => (Nat.lt_two_pow_self).le
  | j + 1 => Nat.pow_le_pow_right (by norm_num) (towN_le_succ t j)

lemma towN_le_add (t : ℕ) (j : ℕ) : ∀ k, towN j t ≤ towN (j + k) t
  | 0 => le_refl _
  | k + 1 => (towN_le_add t j k).trans (towN_le_succ t (j + k))

lemma two_pow_succ_le (n : ℕ) : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
  have := Nat.one_le_two_pow (n := n); rw [pow_succ]; omega

lemma key (m : ℕ) : 3 ^ (2 ^ ((2 ^ ((2 ^ m) ^ 50)) ^ 3)) ≤ 2 ^ 2 ^ 2 ^ 2 ^ (50 * m + 3) := by
  have h1 : (2 ^ m) ^ 50 = 2 ^ (50 * m) := by rw [← pow_mul]; ring_nf
  have h2 : (2 ^ (2 ^ (50 * m))) ^ 3 = 2 ^ (2 ^ (50 * m) * 3) := by rw [← pow_mul]
  have hE : 2 ^ (50 * m) * 3 ≤ 2 ^ (50 * m + 2) := by
    rw [pow_add]; omega
  rw [h1, h2]
  set D3 := 2 ^ (2 ^ (50 * m) * 3) with hD3
  have hD3le : D3 ≤ 2 ^ 2 ^ (50 * m + 2) := Nat.pow_le_pow_right (by norm_num) hE
  have hD3pos : 1 ≤ D3 := Nat.one_le_two_pow
  have hD1 : D3 + 1 ≤ 2 ^ 2 ^ (50 * m + 3) := by
    calc D3 + 1 ≤ 2 * D3 := by omega
      _ ≤ 2 * 2 ^ 2 ^ (50 * m + 2) := by omega
      _ = 2 ^ (2 ^ (50 * m + 2) + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ (50 * m + 3) := Nat.pow_le_pow_right (by norm_num) (two_pow_succ_le _)
  have h3 : 3 ^ (2 ^ D3) ≤ 2 ^ (2 * 2 ^ D3) := by
    calc 3 ^ (2 ^ D3) ≤ 4 ^ (2 ^ D3) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * 2 ^ D3) := by rw [pow_mul]; norm_num
  have h4 : 2 * 2 ^ D3 ≤ 2 ^ 2 ^ 2 ^ (50 * m + 3) := by
    calc 2 * 2 ^ D3 = 2 ^ (D3 + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hD1
  exact h3.trans (Nat.pow_le_pow_right (by norm_num) h4)


lemma towN_cast_real (j : ℕ) (t : ℕ) : ReaderBigC.tow j (t : ℝ) = ((towN j t : ℕ) : ℝ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (2 : ℝ) ^ (ReaderBigC.tow j (t : ℝ)) = _
    rw [ih, Real.rpow_natCast]
    simp [towN]

lemma towA (j t : ℕ) : ReaderBigA.tow j t = towN j t := by
  induction j with
  | zero => rfl
  | succ j ih => simp [ReaderBigA.tow, towN, ih]

lemma towB (j t : ℕ) : ReaderBigB.tow j t = towN j t := by
  induction j with
  | zero => rfl
  | succ j ih => simp [ReaderBigB.tow, towN, ih]

lemma radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- The core: the explicit bound, from the frozen `log_radical_bound`. -/
theorem core (hfrozen : type_of% @Effective.log_radical_bound) (ε : ℝ) (hε : 0 < ε)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ max ((towN 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) : ℕ) : ℝ)
      ((radical (a * b * c) : ℝ) ^ (1 + ε)) := by
  set η : ℝ := ε / (1 + 2 * ε) with hηdef
  have h12 : 0 < 1 + 2 * ε := by positivity
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 2 := by
    rw [hηdef, div_lt_iff₀ h12]; linarith
  have hc2 : 2 ≤ c := by omega
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  set m : ℕ := ⌈64000 / η⌉₊ with hm
  set H : ℕ := Effective.heightThreshold η with hHdef
  have hH : H = 2 ^ ((2 ^ ((2 ^ m) ^ 50)) ^ 3) := rfl
  by_cases hc : (H : ℝ) ≤ Real.log c
  · -- large case
    have hlt := hfrozen η hη0 hη1 a b c ha hb hab hcop hc
    have hR : (0 : ℝ) < (radical (a * b * c) : ℝ) := by exact_mod_cast radical_pos _
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
    have hkey : (1 - η) * (1 + ε) ≥ 1 := by
      have : (1 - η) * (1 + ε) = (1 + ε) ^ 2 / (1 + 2 * ε) := by
        rw [hηdef]; field_simp; ring
      rw [this, ge_iff_le, le_div_iff₀ h12]; nlinarith [sq_nonneg ε]
    have h1 : Real.log c ≤ (1 + ε) * Real.log (radical (a * b * c) : ℝ) := by
      nlinarith [mul_nonneg hlogc (sub_nonneg.mpr hkey)]
    have h2 : (c : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) := by
      rw [← Real.log_le_log_iff hcpos (Real.rpow_pos_of_pos hR _), Real.log_rpow hR]
      linarith
    exact le_max_of_le_right h2
  · -- small case
    push_neg at hc
    have hexp : (c : ℝ) < Real.exp H := (Real.log_lt_iff_lt_exp hcpos).mp hc
    have he3 : Real.exp H ≤ (3 : ℝ) ^ H := by
      have := Real.exp_nat_mul (1 : ℝ) H
      rw [mul_one] at this
      rw [this]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    have hcH : c ≤ 3 ^ H := by
      have : (c : ℝ) < ((3 ^ H : ℕ) : ℝ) := by push_cast; exact hexp.trans_le he3
      exact_mod_cast this.le
    have hmle : m ≤ 64000 * ⌈1 / ε⌉₊ + 128000 := by
      rw [hm]
      apply Nat.ceil_le.mpr
      have hk : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have : 64000 / η = 64000 * (1 / ε) + 128000 := by
        rw [hηdef]; field_simp; ring
      rw [this]; push_cast; linarith
    have hx : 50 * m + 3 ≤ 10 ^ 15 * (1 + ⌈1 / ε⌉₊) := by omega
    have hnat : c ≤ towN 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) := by
      calc c ≤ 3 ^ H := hcH
        _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ (50 * m + 3) := by rw [hH]; exact key m
        _ = towN 4 (50 * m + 3) := rfl
        _ ≤ towN 4 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) := towN_mono_t hx 4
        _ ≤ towN 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) := towN_le_add _ 4 2
    exact le_max_of_le_left (by exact_mod_cast hnat)

theorem explicit_closes_A :
    type_of% @Effective.log_radical_bound → type_of% @ReaderBigA.reading_abc_explicit := by
  intro h ε hε a b c ⟨ha, hb, _, hcop, hab⟩
  have := core h ε hε a b c ha hb hab hcop
  rw [towA]
  exact this

theorem explicit_closes_B :
    type_of% @Effective.log_radical_bound → type_of% @ReaderBigB.reading_abc_explicit := by
  intro h ε hε a b c ha hb _ hcop _ _ hab
  have := core h ε hε a b c ha hb hab hcop
  rw [towB]
  exact this

theorem explicit_closes_C :
    type_of% @Effective.log_radical_bound → type_of% @ReaderBigC.reading_abc_explicit := by
  intro h ε hε a b c ⟨ha, hb, _, hcop, _, _, hab⟩
  have := core h ε hε a b c ha hb hab hcop
  have e : ((10 : ℝ) ^ (15 : ℕ) * ((1 + ⌈1 / ε⌉₊ : ℕ) : ℝ)) = ((10 ^ 15 * (1 + ⌈1 / ε⌉₊) : ℕ) : ℝ) := by
    push_cast; ring
  rw [e, towN_cast_real]
  exact this

#print axioms explicit_closes_A
#print axioms explicit_closes_B
#print axioms explicit_closes_C

end TargetO.BigABCExplicit
