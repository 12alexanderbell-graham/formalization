import Readings.dickman
import ComparatorChallenges.JointDickman

/-! # Target O, family O91 (scope document 012): Theorem 1.1 and Corollary 1.2 of readers A, B, C closed against the
frozen statements `OAI.JointDickmanPaper.joint_law`, `increasing_order`, `decreasing_order` (run 2026-12-02T0628Z).

Links.
* **ρ.** The frozen ρ is an explicit construction (`delay (-1)`: iterate `f ↦ 1 − ∫₁^{max 1 u} f(t−1)/max 1 t dt`,
  evaluated at iteration `⌈u⌉`); the readers characterise ρ by the text (continuous on `[0,∞)`, `1` on `[0,1]`,
  `u ρ'(u) = −ρ(u−1)` for `u > 1`) and quantify over every such ρ. `rho_eq` proves that every function with the
  readers' properties equals the frozen ρ on `[0, ∞)` (fundamental theorem of calculus on `[1,u]`, induction on
  the iteration), so the frozen limit is the readers' limit. This also proves reader A's uniqueness reading. Conversely `rho_isDick` proves that the frozen construction has
  the text's properties (continuous on `[0,∞)` by induction on `[0, n]`, the integral equation from the iteration's
  stabilisation, the derivative by the fundamental theorem of calculus), which closes reader A's existence reading
  and shows the readers' theorems, quantified over all such ρ, are not vacuous: the frozen ρ is the Dickman–de
  Bruijn function.
* **P⁺.** Every reader's `P⁺(n)` (largest element of `n.primeFactors`, by `max'` or `sup id`) is Mathlib's
  `Nat.maxPrimeFac n` for `n ≥ 2` (both are the greatest prime divisor).
* **Counting.** `(1/X) · #` is the frozen `#/X`; reader C's `ncard {n | 2 ≤ n ∧ n ≤ X ∧ …}` is the frozen
  `Icc 2 ⌊X⌋₊` count for `X ≥ 0`, so eventually. -/

open Filter Topology OAI.JointDickman OAI.JointDickmanPaper
open OAI.Erdos970.NumberTheoryLean

namespace TargetO.Dickman

/-! ## The Dickman function -/

/-- The text's characterisation, with the derivative written out. -/
def IsDick (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Set.Ici 0) ∧ (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ρ u = 1) ∧
    ∀ u : ℝ, 1 < u → HasDerivAt ρ (-ρ (u - 1) / u) u

theorem ftc (ρ : ℝ → ℝ) (h : IsDick ρ) (u : ℝ) (hu : 1 ≤ u) :
    ρ u = 1 - ∫ t in (1 : ℝ)..u, ρ (t - 1) / t := by
  have hc : ContinuousOn ρ (Set.Icc 1 u) := h.1.mono fun x hx => le_trans zero_le_one hx.1
  have hg : ContinuousOn (fun t : ℝ => ρ (t - 1) / t) (Set.Icc 1 u) := by
    refine ContinuousOn.div (h.1.comp (continuousOn_id.sub continuousOn_const) fun x hx => ?_)
      continuousOn_id fun x hx => ?_
    · show 0 ≤ x - 1
      linarith [hx.1]
    · exact ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  have hint : IntervalIntegrable (fun t : ℝ => -ρ (t - 1) / t) MeasureTheory.volume 1 u := by
    have : ContinuousOn (fun t : ℝ => -ρ (t - 1) / t) (Set.uIcc 1 u) := by
      rw [Set.uIcc_of_le hu]
      simp_rw [neg_div]
      exact hg.neg
    exact this.intervalIntegrable
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hc
    (fun x hx => h.2.2 x hx.1) hint
  have h1 : ρ 1 = 1 := h.2.1 1 zero_le_one le_rfl
  simp_rw [neg_div, intervalIntegral.integral_neg] at key
  linarith

theorem step_eq (ρ : ℝ → ℝ) (h : IsDick ρ) :
    ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ n → DelayConstruction.stepApprox (-1) n u = ρ u
  | 0, u, h0, hn => by
    have hu : u = 0 := le_antisymm (by simpa using hn) h0
    subst hu
    simp only [DelayConstruction.stepApprox]
    exact (h.2.1 0 le_rfl zero_le_one).symm
  | n + 1, u, h0, hn => by
    simp only [DelayConstruction.stepApprox]
    by_cases hu : u ≤ 1
    · rw [max_eq_left hu, intervalIntegral.integral_same, mul_zero, add_zero]
      exact (h.2.1 u h0 hu).symm
    · push_neg at hu
      rw [max_eq_right hu.le, ftc ρ h u hu.le]
      have hcongr : ∫ t in (1 : ℝ)..u, DelayConstruction.kernel (DelayConstruction.stepApprox (-1) n) t =
          ∫ t in (1 : ℝ)..u, ρ (t - 1) / t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hu.le] at ht
        simp only [DelayConstruction.kernel]
        rw [max_eq_right ht.1, step_eq ρ h n (t - 1) (by linarith [ht.1])
          (by push_cast at hn; linarith [ht.2])]
      rw [hcongr]
      ring

/-- Every function with the text's properties is the frozen ρ on `[0, ∞)`. -/
theorem rho_eq (ρ : ℝ → ℝ) (h : IsDick ρ) (u : ℝ) (hu : 0 ≤ u) : Dickman.rho u = ρ u :=
  step_eq ρ h ⌈u⌉₊ u hu (Nat.le_ceil u)

theorem isDick_of_exists (ρ : ℝ → ℝ) (hc : ContinuousOn ρ (Set.Ici 0)) (h1 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ρ u = 1)
    (hd : ∀ u : ℝ, 1 < u → ∃ d : ℝ, HasDerivAt ρ d u ∧ u * d = -ρ (u - 1)) : IsDick ρ := by
  refine ⟨hc, h1, fun u hu => ?_⟩
  obtain ⟨d, hd, hud⟩ := hd u hu
  have : d = -ρ (u - 1) / u := by
    rw [eq_div_iff (by linarith)]
    linarith
  rwa [← this]

/-! ## P⁺ -/

theorem greatest_eq {n m : ℕ} (hn : 1 < n) (hm : m ∈ n.primeFactors) (hle : ∀ p ∈ n.primeFactors, p ≤ m) :
    m = n.maxPrimeFac := by
  have hG : IsGreatest {p : ℕ | p.Prime ∧ p ∣ n} m := by
    refine ⟨?_, fun p hp => hle p ?_⟩
    · obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.1 hm
      exact ⟨hp, hd⟩
    · exact Nat.mem_primeFactors.2 ⟨hp.1, hp.2, by omega⟩
  exact hG.unique (Nat.isGreatest_maxPrimeFac hn)

theorem ppA (n : ℕ) (hn : 1 < n) : ReaderA.Pplus n = n.maxPrimeFac := by
  unfold ReaderA.Pplus
  rw [dif_pos hn]
  exact greatest_eq hn (Finset.max'_mem _ _) fun p hp => Finset.le_max' _ p hp

theorem ppSup (n : ℕ) (hn : 1 < n) : n.primeFactors.sup id = n.maxPrimeFac := by
  obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup _ (Nat.nonempty_primeFactors.2 hn) id
  rw [hmeq]
  exact greatest_eq hn hm fun p hp => by
    have := Finset.le_sup (f := id) hp
    rwa [hmeq] at this

theorem ppB (n : ℕ) (hn : 1 < n) : ReaderB.Pplus n = n.maxPrimeFac := by
  unfold ReaderB.Pplus
  rw [if_neg (by omega)]
  exact ppSup n hn

theorem ppC (n : ℕ) (hn : 1 < n) : ReaderC.Pplus n = n.maxPrimeFac := by
  unfold ReaderC.Pplus
  rw [if_neg (by omega)]
  exact ppSup n hn

/-! ## Counting -/

theorem density_eq (P Q : ℕ → Prop) [DecidablePred P] (hPQ : ∀ n, 2 ≤ n → (P n ↔ Q n)) (X : ℝ) :
    (1 / X) * (((Finset.Icc 2 ⌊X⌋₊).filter P).card : ℝ) = realDensity Q X := by
  classical
  unfold realDensity empiricalCount
  rw [one_div_mul_eq_div]
  congr 3
  exact Finset.filter_congr fun n hn => hPQ n (Finset.mem_Icc.1 hn).1

theorem ncard_eq (P : ℕ → Prop) [DecidablePred P] (X : ℝ) (hX : 0 ≤ X) :
    Set.ncard {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X ∧ P n} = ((Finset.Icc 2 ⌊X⌋₊).filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc, Nat.le_floor_iff hX]
  tauto

/-! ## Closures -/

theorem closure_A (hJ : type_of% @joint_law) (hI : type_of% @increasing_order) (hD : type_of% @decreasing_order) :
    (type_of% @ReaderA.reading_joint_dickman_law) ∧ (type_of% @ReaderA.reading_comparison_lt) ∧
      (type_of% @ReaderA.reading_comparison_gt) ∧ (type_of% @ReaderA.reading_dickmanRho_unique) := by
  refine ⟨fun ρ hρ a b ha hb => ?_, ?_, ?_, fun ρ₁ ρ₂ h₁ h₂ u hu => ?_⟩
  · have hρ' := isDick_of_exists ρ hρ.1 hρ.2.1 hρ.2.2
    rw [← rho_eq ρ hρ' _ (by have := ha.1; positivity), ← rho_eq ρ hρ' _ (by have := hb.1; positivity)]
    refine (hJ a b ha.1 ha.2 hb.1 hb.2).congr fun X => ?_
    exact (density_eq _ _ (fun n hn => by rw [ppA n (by omega), ppA (n + 1) (by omega)]) X).symm
  · refine hI.congr fun X => ?_
    exact (density_eq _ _ (fun n hn => by rw [ppA n (by omega), ppA (n + 1) (by omega)]) X).symm
  · refine hD.congr fun X => ?_
    exact (density_eq _ _ (fun n hn => by rw [ppA n (by omega), ppA (n + 1) (by omega)]) X).symm
  · rw [← rho_eq ρ₁ (isDick_of_exists ρ₁ h₁.1 h₁.2.1 h₁.2.2) u hu,
      ← rho_eq ρ₂ (isDick_of_exists ρ₂ h₂.1 h₂.2.1 h₂.2.2) u hu]

theorem closure_B (hJ : type_of% @joint_law) (hI : type_of% @increasing_order) (hD : type_of% @decreasing_order) :
    (type_of% @ReaderB.reading_joint_dickman) ∧ (type_of% @ReaderB.reading_comparison_lt) ∧
      (type_of% @ReaderB.reading_comparison_gt) := by
  refine ⟨fun ρ hρ a b ha hb => ?_, ?_, ?_⟩
  · have hρ' := isDick_of_exists ρ hρ.1 (fun u h0 h1 => hρ.2.1 u ⟨h0, h1⟩) hρ.2.2
    rw [← rho_eq ρ hρ' _ (by have := ha.1; positivity), ← rho_eq ρ hρ' _ (by have := hb.1; positivity)]
    refine (hJ a b ha.1 ha.2 hb.1 hb.2).congr fun X => ?_
    exact (density_eq _ _ (fun n hn => by rw [ppB n (by omega), ppB (n + 1) (by omega)]) X).symm
  · refine hI.congr fun X => ?_
    exact (density_eq _ _ (fun n hn => by rw [ppB n (by omega), ppB (n + 1) (by omega)]) X).symm
  · refine hD.congr fun X => ?_
    exact (density_eq _ _ (fun n hn => by rw [ppB n (by omega), ppB (n + 1) (by omega)]) X).symm

theorem closure_C (hJ : type_of% @joint_law) (hI : type_of% @increasing_order) (hD : type_of% @decreasing_order) :
    (type_of% @ReaderC.reading_dickman_thm_1_1) ∧ (type_of% @ReaderC.reading_dickman_cor_1_2_lt) ∧
      (type_of% @ReaderC.reading_dickman_cor_1_2_gt) := by
  classical
  refine ⟨fun ρ hρ a b ha0 ha1 hb0 hb1 => ?_, ?_, ?_⟩
  · have hρ' : IsDick ρ := ⟨hρ.1, fun u h0 h1 => hρ.2.1 u ⟨h0, h1⟩, hρ.2.2⟩
    rw [← rho_eq ρ hρ' _ (by positivity), ← rho_eq ρ hρ' _ (by positivity)]
    refine (hJ a b ha0 ha1 hb0 hb1).congr' ((eventually_ge_atTop 0).mono fun X hX => ?_)
    beta_reduce
    rw [ncard_eq _ X hX]
    exact (density_eq _ _ (fun n hn => by rw [ppC n (by omega), ppC (n + 1) (by omega)]) X).symm
  · refine hI.congr' ((eventually_ge_atTop 0).mono fun X hX => ?_)
    beta_reduce
    rw [ncard_eq _ X hX]
    exact (density_eq _ _ (fun n hn => by rw [ppC n (by omega), ppC (n + 1) (by omega)]) X).symm
  · refine hD.congr' ((eventually_ge_atTop 0).mono fun X hX => ?_)
    beta_reduce
    rw [ncard_eq _ X hX]
    exact (density_eq _ _ (fun n hn => by rw [ppC n (by omega), ppC (n + 1) (by omega)]) X).symm

/-! ## The frozen ρ has the text's properties (non-vacuity of the readings, and the frozen ρ is the Dickman function) -/

section Exists

open DelayConstruction

theorem stab : ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ n → stepApprox (-1) (n + 1) u = stepApprox (-1) n u
  | 0, u, h0, hn => by
    have hu : u = 0 := le_antisymm (by simpa using hn) h0
    subst hu
    simp only [stepApprox, max_eq_left zero_le_one, intervalIntegral.integral_same, mul_zero, add_zero]
  | n + 1, u, h0, hn => by
    show 1 + (-1) * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox (-1) (n + 1)) t =
      1 + (-1) * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox (-1) n) t
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (le_max_left 1 u)] at ht
    have hmax : max 1 u ≤ (n : ℝ) + 1 := max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by push_cast at hn; linarith)
    simp only [kernel]
    rw [stab n (t - 1) (by linarith [ht.1]) (by linarith [ht.2])]

theorem stab_add (n : ℕ) (u : ℝ) (h0 : 0 ≤ u) (hn : u ≤ n) :
    ∀ k : ℕ, stepApprox (-1) (n + k) u = stepApprox (-1) n u
  | 0 => rfl
  | k + 1 => by
    rw [← add_assoc, stab (n + k) u h0 (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
      stab_add n u h0 hn k]

theorem step_rho (n : ℕ) (u : ℝ) (h0 : 0 ≤ u) (hn : u ≤ n) : stepApprox (-1) n u = Dickman.rho u := by
  have hm : ⌈u⌉₊ ≤ n := Nat.ceil_le.2 hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact stab_add ⌈u⌉₊ u h0 (Nat.le_ceil u) k

/-- The integral equation of the frozen ρ. -/
theorem rho_int (u : ℝ) (h0 : 0 ≤ u) :
    Dickman.rho u = 1 - ∫ t in (1 : ℝ)..max 1 u, Dickman.rho (t - 1) / t := by
  rw [← step_rho (⌈u⌉₊ + 1) u h0 (by push_cast; linarith [Nat.le_ceil u])]
  show 1 + (-1) * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox (-1) ⌈u⌉₊) t = _
  rw [neg_one_mul, ← sub_eq_add_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (le_max_left 1 u)] at ht
  simp only [kernel]
  rw [max_eq_right ht.1, step_rho ⌈u⌉₊ (t - 1) (by linarith [ht.1])]
  have : max 1 u ≤ (⌈u⌉₊ : ℝ) + 1 := max_le (by linarith [(Nat.cast_nonneg ⌈u⌉₊ : (0 : ℝ) ≤ _)]) (by linarith [Nat.le_ceil u])
  linarith [ht.2]

theorem g_cont (S : Set ℝ) (hR : ContinuousOn Dickman.rho S) (T : Set ℝ) (hT : ∀ t ∈ T, t - 1 ∈ S ∧ t ≠ 0) :
    ContinuousOn (fun t : ℝ => Dickman.rho (t - 1) / t) T :=
  ContinuousOn.div (hR.comp (continuousOn_id.sub continuousOn_const) fun t ht => (hT t ht).1)
    continuousOn_id fun t ht => (hT t ht).2

theorem rho_cont_Icc : ∀ n : ℕ, ContinuousOn Dickman.rho (Set.Icc 0 (n : ℝ))
  | 0 => by simp only [Nat.cast_zero, Set.Icc_self]; exact continuousOn_singleton _ _
  | n + 1 => by
    have hg : ContinuousOn (fun t : ℝ => Dickman.rho (t - 1) / t) (Set.uIcc 1 ((n : ℝ) + 1)) := by
      rw [Set.uIcc_of_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
      exact g_cont _ (rho_cont_Icc n) _ fun t ht => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1]⟩
    have hF := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (hg.integrableOn_compact isCompact_uIcc)
    have hmax : ContinuousOn (fun u : ℝ => max 1 u) (Set.Icc 0 ((n + 1 : ℕ) : ℝ)) :=
      (continuous_const.max continuous_id).continuousOn
    have hcomp := (continuousOn_const (c := (1 : ℝ))).sub (hF.comp hmax fun u hu => by
      rw [Set.uIcc_of_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
      push_cast at hu
      exact ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hu.2⟩)
    exact hcomp.congr fun u hu => rho_int u hu.1

theorem rho_cont : ContinuousOn Dickman.rho (Set.Ici 0) := by
  intro x hx
  have hN : x < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil x]
  refine ((rho_cont_Icc (⌈x⌉₊ + 1)) x ⟨hx, hN.le⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Set.Iio _, isOpen_Iio, hN, fun y hy => ⟨hy.2, le_of_lt hy.1⟩⟩

theorem rho_isDick : IsDick Dickman.rho := by
  refine ⟨rho_cont, fun u h0 h1 => ?_, fun u hu => ?_⟩
  · rw [rho_int u h0, max_eq_left h1, intervalIntegral.integral_same, sub_zero]
  · have hg : ContinuousOn (fun t : ℝ => Dickman.rho (t - 1) / t) (Set.Ioi 1) :=
      g_cont _ rho_cont _ fun t ht => ⟨by show (0 : ℝ) ≤ t - 1; linarith [show (1 : ℝ) < t from ht],
        by linarith [show (1 : ℝ) < t from ht]⟩
    have hint : IntervalIntegrable (fun t : ℝ => Dickman.rho (t - 1) / t) MeasureTheory.volume 1 u := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hu.le]
      exact g_cont _ rho_cont _ fun t ht => ⟨by show (0 : ℝ) ≤ t - 1; linarith [ht.1], by linarith [ht.1]⟩
    have hd := (intervalIntegral.integral_hasDerivAt_right hint
      (hg.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hg.continuousAt (Ioi_mem_nhds hu))).const_sub 1
    rw [← neg_div] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [rho_int v (by linarith [show (1 : ℝ) < v from hv]), max_eq_right (le_of_lt hv)]

/-- Reader A's existence reading, from the frozen construction. -/
theorem existsA : type_of% @ReaderA.reading_dickmanRho_exists :=
  ⟨Dickman.rho, rho_isDick.1, rho_isDick.2.1, fun u hu => ⟨_, rho_isDick.2.2 u hu, by
    field_simp⟩⟩

end Exists

end TargetO.Dickman

#print axioms TargetO.Dickman.closure_A
#print axioms TargetO.Dickman.closure_B
#print axioms TargetO.Dickman.closure_C
#print axioms TargetO.Dickman.existsA
