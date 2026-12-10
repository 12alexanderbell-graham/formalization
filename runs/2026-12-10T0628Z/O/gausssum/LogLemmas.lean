import Closure.GaussSum

/-!
# Helpers for the log-weighted first moment (family O127, `gausssum`)

* `log_weighted_of_moment`: partial (Abel) summation, via Mathlib's `sum_mul_eq_sub_sub_integral_mul`
  from a fixed cut `A`, for an arbitrary `c : ℕ → ℂ`: if `∑_{k ≤ X} c k = K X^{5/6}/log X + o(X^{5/6}/log X)`
  then `∑_{k ≤ X} c k log k = K X^{5/6} + o(X^{5/6})`. The Abel integral is bounded by
  `(C/log A)(6/5) X^{5/6}` using only `S(t) = O(t^{5/6}/log t)`; no bound on `G` is needed.
* `cutoff_sum_eq`: the frozen `primeCutoffSum f X` is `∑_{k ≤ ⌊X⌋} coeff f k`, where `coeff f k` is the
  (finite) sum of `f` over primary primes of norm exactly `k` (norms are natural numbers).
* `log_moment_frozen`: `FirstMomentStatement → ∑_{Nπ ≤ X} G(π) log Nπ = (6/5) c_* X^{5/6} + o(X^{5/6})`,
  stated with the frozen `primeCutoffSum`, `gaussAtPrime`, `norm`, `cStar`.
-/

open Filter Asymptotics Finset

namespace GaussSumLogLemmas

/-- The complex-valued logarithm `t ↦ (log t : ℂ)` used as the Abel weight. -/
noncomputable def clog (t : ℝ) : ℂ := ((Real.log t : ℝ) : ℂ)

theorem hasDerivAt_clog (t : ℝ) (ht : t ≠ 0) : HasDerivAt clog ((t⁻¹ : ℝ) : ℂ) t :=
  (Real.hasDerivAt_log ht).ofReal_comp

theorem deriv_clog (t : ℝ) (ht : t ≠ 0) : deriv clog t = ((t⁻¹ : ℝ) : ℂ) :=
  (hasDerivAt_clog t ht).deriv

theorem sum_split (c : ℕ → ℂ) (m n : ℕ) (h : m ≤ n) :
    ∑ k ∈ Icc 0 n, clog k * c k = ∑ k ∈ Icc 0 m, clog k * c k + ∑ k ∈ Ioc m n, clog k * c k := by
  rw [← Finset.sum_union]
  · congr 1
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  · exact Finset.disjoint_left.2 (fun x hx hy => by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hy; omega)

/-- Abel summation with weight `log` from a fixed `A ≥ 1`. -/
theorem abel_log (c : ℕ → ℂ) {A X : ℝ} (hA : 1 ≤ A) (hAX : A ≤ X) :
    ∑ k ∈ Icc 0 ⌊X⌋₊, clog k * c k =
      ∑ k ∈ Icc 0 ⌊A⌋₊, clog k * c k + (clog X * (∑ k ∈ Icc 0 ⌊X⌋₊, c k)
        - clog A * (∑ k ∈ Icc 0 ⌊A⌋₊, c k)
        - ∫ t in Set.Ioc A X, deriv clog t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) := by
  rw [sum_split c ⌊A⌋₊ ⌊X⌋₊ (Nat.floor_le_floor hAX)]
  congr 1
  apply sum_mul_eq_sub_sub_integral_mul c (by linarith) hAX
  · intro t ht
    exact (hasDerivAt_clog t (by linarith [ht.1])).differentiableAt
  · have hc : ContinuousOn (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) (Set.Icc A X) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_inv₀.mono (fun t ht => Set.mem_compl_singleton_iff.2 (ne_of_gt (by linarith [ht.1]))))
    refine (hc.integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
    rw [deriv_clog t (by linarith [ht.1])]

/-- Bound on the Abel integral, from `‖S t‖ ≤ C t^{5/6}/log t` for `t ≥ A`. -/
theorem integral_bound (S : ℝ → ℂ) (C A X : ℝ) (hA : 2 ≤ A) (hAX : A ≤ X) (hC : 0 ≤ C)
    (hS : ∀ t, A ≤ t → ‖S t‖ ≤ C * (t ^ (5 / 6 : ℝ) / Real.log t)) :
    ‖∫ t in Set.Ioc A X, deriv clog t * S t‖ ≤ C / Real.log A * (6 / 5) * X ^ (5 / 6 : ℝ) := by
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => C / Real.log A * t ^ (-1 / 6 : ℝ))
      (Set.Ioc A X) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    refine continuousOn_const.mul ?_
    exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (show (0:ℝ) < x by linarith [hx.1])))
  calc ‖∫ t in Set.Ioc A X, deriv clog t * S t‖
      ≤ ∫ t in Set.Ioc A X, C / Real.log A * t ^ (-1 / 6 : ℝ) := by
        refine MeasureTheory.norm_integral_le_of_norm_le hint ?_
        refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
        have ht0 : 0 < t := by linarith [ht.1]
        have hlogt : Real.log A ≤ Real.log t := Real.log_le_log (by linarith) ht.1.le
        rw [deriv_clog t ht0.ne', norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 ht0)]
        have h1 := hS t ht.1.le
        have hrp : t ^ (-1 / 6 : ℝ) = t ^ (5 / 6 : ℝ) / t := by
          rw [show (-1 / 6 : ℝ) = 5 / 6 - 1 by norm_num, Real.rpow_sub_one ht0.ne']
        rw [hrp]
        have hpow : 0 ≤ t ^ (5 / 6 : ℝ) := Real.rpow_nonneg ht0.le _
        calc t⁻¹ * ‖S t‖ ≤ t⁻¹ * (C * (t ^ (5 / 6 : ℝ) / Real.log t)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht0.le)
          _ = C / Real.log t * (t ^ (5 / 6 : ℝ) / t) := by ring
          _ ≤ C / Real.log A * (t ^ (5 / 6 : ℝ) / t) := by
              apply mul_le_mul_of_nonneg_right _ (div_nonneg hpow ht0.le)
              exact div_le_div_of_nonneg_left hC hlogA hlogt
    _ = C / Real.log A * ∫ t in A..X, t ^ (-1 / 6 : ℝ) := by
        rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hAX]
    _ = C / Real.log A * ((X ^ (5 / 6 : ℝ) - A ^ (5 / 6 : ℝ)) / (5 / 6)) := by
        rw [integral_rpow (Or.inl (by norm_num))]
        norm_num
    _ ≤ C / Real.log A * (6 / 5) * X ^ (5 / 6 : ℝ) := by
        have hA' : 0 ≤ A ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
        have hCl : 0 ≤ C / Real.log A := div_nonneg hC hlogA.le
        nlinarith

/-- Partial summation: the first moment at scale `X^{5/6}/log X` gives the log-weighted moment at
scale `X^{5/6}`. -/
theorem log_weighted_of_moment (c : ℕ → ℂ) (K : ℝ)
    (h : (fun X : ℝ => (∑ k ∈ Icc 0 ⌊X⌋₊, c k) - ((K * (X ^ (5 / 6 : ℝ) / Real.log X) : ℝ) : ℂ))
      =o[atTop] (fun X : ℝ => X ^ (5 / 6 : ℝ) / Real.log X)) :
    (fun X : ℝ => (∑ k ∈ Icc 0 ⌊X⌋₊, clog k * c k) - ((K * X ^ (5 / 6 : ℝ) : ℝ) : ℂ))
      =o[atTop] (fun X : ℝ => X ^ (5 / 6 : ℝ)) := by
  set S : ℝ → ℂ := fun X => ∑ k ∈ Icc 0 ⌊X⌋₊, c k with hSdef
  set sc : ℝ → ℝ := fun X => X ^ (5 / 6 : ℝ) / Real.log X with hscdef
  have hO : S =O[atTop] sc := by
    have h2 : (fun X : ℝ => ((K * sc X : ℝ) : ℂ)) =O[atTop] sc := by
      refine Asymptotics.IsBigO.of_bound |K| (Eventually.of_forall fun X => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine (h.isBigO.add h2).congr_left (fun X => ?_)
    simp only [hSdef, hscdef, sub_add_cancel]
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 hC.bound
  have hpow_tend : Tendsto (fun X : ℝ => X ^ (5 / 6 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  -- main term: `log X * (S X - K sc X)`
  have hmain : (fun X : ℝ => clog X * S X - ((K * X ^ (5 / 6 : ℝ) : ℝ) : ℂ))
      =o[atTop] (fun X : ℝ => X ^ (5 / 6 : ℝ)) := by
    have hlog : (fun X : ℝ => clog X) =O[atTop] (fun X : ℝ => Real.log X) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun X => ?_)
      simp [clog]
    have := h.mul_isBigO hlog
    refine this.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have hl : Real.log X ≠ 0 := (Real.log_pos hX).ne'
      have : K * X ^ (5 / 6 : ℝ) = (K * (X ^ (5 / 6 : ℝ) / Real.log X)) * Real.log X := by
        field_simp
      simp only [clog]
      rw [this]; push_cast; ring
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have hl : Real.log X ≠ 0 := (Real.log_pos hX).ne'
      simp only [hscdef]
      field_simp
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set A : ℝ := max (max t0 2) (Real.exp (12 * C / (5 * ε))) with hAdef
  have hA2 : 2 ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAt0 : t0 ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogA' : 12 * C / (5 * ε) ≤ Real.log A := by
    rw [← Real.log_exp (12 * C / (5 * ε))]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hCA : C / Real.log A * (6 / 5) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlogA]
    rw [div_le_iff₀ (by positivity)] at hlogA'
    nlinarith
  have hSb : ∀ t, A ≤ t → ‖S t‖ ≤ C * (t ^ (5 / 6 : ℝ) / Real.log t) := by
    intro t ht
    have h1 := ht0 t (le_trans hAt0 ht)
    have hl : 0 < Real.log t := Real.log_pos (by linarith)
    rwa [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _) hl.le)] at h1
  have hconst : (fun _X : ℝ => ∑ k ∈ Icc 0 ⌊A⌋₊, clog k * c k - clog A * S A)
      =o[atTop] (fun X : ℝ => X ^ (5 / 6 : ℝ)) :=
    Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hpow_tend))
  have hR := (hmain.add hconst).def (show 0 < ε / 2 by linarith)
  filter_upwards [hR, eventually_ge_atTop A] with X hX hAX
  have hI := integral_bound S C A X hA2 hAX hCpos.le hSb
  have hXp : 0 ≤ X ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, abs_of_nonneg hXp] at hX ⊢
  rw [abel_log c (by linarith) hAX]
  set I := ∫ t in Set.Ioc A X, deriv clog t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k
  have heq : ∑ k ∈ Icc 0 ⌊A⌋₊, clog k * c k + (clog X * S X - clog A * S A - I)
      - ((K * X ^ (5 / 6 : ℝ) : ℝ) : ℂ)
      = (clog X * S X - ((K * X ^ (5 / 6 : ℝ) : ℝ) : ℂ) +
          (∑ k ∈ Icc 0 ⌊A⌋₊, clog k * c k - clog A * S A)) - I := by ring
  rw [heq]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ ε / 2 * X ^ (5 / 6 : ℝ) + C / Real.log A * (6 / 5) * X ^ (5 / 6 : ℝ) := add_le_add hX hI
    _ ≤ ε * X ^ (5 / 6 : ℝ) := by nlinarith

/-! ### The frozen prime sum, ordered by norm -/

open OAI.CubicFirstMoment (primaryPrime primeCutoffSum gaussAtPrime)

local notation "𝔼" => OAI.CubicFirstMoment.Eisenstein

attribute [local instance] Classical.propDecidable

/-- The sum of `f` over primary primes of norm exactly `k`. -/
noncomputable def coeff (f : 𝔼 → ℂ) (k : ℕ) : ℂ :=
  ∑' p : 𝔼, if primaryPrime p ∧ OAI.CubicFirstMoment.norm p = k then f p else 0

theorem norm_nat (p : 𝔼) : ∃ m : ℕ, OAI.CubicFirstMoment.norm p = m := by
  obtain ⟨n, hn, h0⟩ := GaussSumClosure.normSq_int p
  refine ⟨n.toNat, ?_⟩
  rw [OAI.CubicFirstMoment.norm, hn]
  exact_mod_cast (Int.toNat_of_nonneg h0).symm

theorem cutoff_sum_eq (f : 𝔼 → ℂ) (X : ℝ) (hX : 0 ≤ X) :
    primeCutoffSum f X = ∑ k ∈ Icc 0 ⌊X⌋₊, coeff f k := by
  have hs : {p : 𝔼 | primaryPrime p ∧ OAI.CubicFirstMoment.norm p ≤ X}.Finite :=
    (GaussSumClosure.finite_ball X).subset (fun p hp => hp.2)
  set T := hs.toFinset with hT
  have h1 : primeCutoffSum f X = ∑ p ∈ T, f p := by
    rw [GaussSumClosure.cutoff_eq, finsum_mem_eq_finite_toFinset_sum _ hs]
  have h2 : ∀ k ∈ Icc 0 ⌊X⌋₊,
      coeff f k = ∑ p ∈ T, if OAI.CubicFirstMoment.norm p = k then f p else 0 := by
    intro k hk
    unfold coeff
    rw [tsum_eq_sum (s := T)]
    · refine sum_congr rfl fun p hp => ?_
      rw [hT, Set.Finite.mem_toFinset] at hp
      by_cases h : OAI.CubicFirstMoment.norm p = k
      · rw [if_pos ⟨hp.1, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    · intro p hp
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hp
      rw [hT, Set.Finite.mem_toFinset]
      refine ⟨h1, ?_⟩
      rw [h2]
      exact (Nat.le_floor_iff hX).1 (Finset.mem_Icc.1 hk).2
  rw [h1, sum_congr rfl h2, Finset.sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [hT, Set.Finite.mem_toFinset] at hp
  obtain ⟨m, hm⟩ := norm_nat p
  have hmem : m ∈ Icc 0 ⌊X⌋₊ := by
    refine Finset.mem_Icc.2 ⟨Nat.zero_le _, Nat.le_floor ?_⟩
    rw [← hm]; exact hp.2
  rw [Finset.sum_eq_single_of_mem m hmem (fun b _ hb => if_neg (fun h => hb (by
    rw [hm] at h; exact_mod_cast h.symm))), if_pos hm]

theorem coeff_log (f : 𝔼 → ℂ) (k : ℕ) :
    coeff (fun p => f p * clog (OAI.CubicFirstMoment.norm p)) k = clog k * coeff f k := by
  unfold coeff
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  split_ifs with h
  · show f p * clog (OAI.CubicFirstMoment.norm p) = _
    rw [h.2]; ring
  · simp

/-- The log-weighted first moment, in the frozen vocabulary, from the frozen first moment. -/
theorem log_moment_frozen (hF : OAI.CubicFirstMoment.FirstMomentStatement) :
    (fun X : ℝ => primeCutoffSum (fun p => gaussAtPrime p * clog (OAI.CubicFirstMoment.norm p)) X
        - (((6 / 5 : ℝ) * OAI.CubicFirstMoment.cStar * X ^ (5 / 6 : ℝ) : ℝ) : ℂ))
      =o[atTop] (fun X : ℝ => X ^ (5 / 6 : ℝ)) := by
  unfold OAI.CubicFirstMoment.FirstMomentStatement OAI.CubicFirstMoment.firstMomentScale at hF
  have h := log_weighted_of_moment (coeff gaussAtPrime) ((6 / 5 : ℝ) * OAI.CubicFirstMoment.cStar)
    (hF.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
      rw [cutoff_sum_eq _ X hX]) EventuallyEq.rfl)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  rw [cutoff_sum_eq _ X hX]
  simp_rw [coeff_log]

end GaussSumLogLemmas
