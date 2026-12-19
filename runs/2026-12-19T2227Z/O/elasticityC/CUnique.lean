import Readings.elasticity
import Closure.ElasticityH10Assemble

/-!
# O140 (target O): reader C's `reading_unique_solution` closed outright (run 2026-12-19T2227Z)

Reader C's `HasWeakGrad` tests against every `φ ∈ C_c^∞(ℝ³)` (no `tsupport φ ⊆ Ω`), so every field of C's `H1`
vanishes on the boundary in the weak sense. On a smooth bounded domain this makes C's `H1` the closure of the test
fields (`densityC`, from the general `H10Density.density_smooth`), and then:

* existence: `u = 0` (gradient `0`) is a weak solution, and it has trace `f` for every `f ∈ TraceSpace Ω`: if smooth
  `w_n` witness `IsTrace u₀ G₀ f`, then `w_n - φ_n` witness `IsTrace 0 0 f`, where test fields `φ_n → u₀` in `H¹`
  vanish on `∂Ω` (`trace_zero`);
* uniqueness: every C-weak solution `v` (any trace) is `0` a.e. on `Ω`: passing to the limit in the weak equation
  gives `∫_Ω bil(G, G) = 0`, so the strain vanishes a.e. (`μ > 0`, `3λ + 2μ > 0`); mollifying the extension by zero
  gives smooth compactly supported fields with zero strain, whose gradients vanish by the integration-by-parts identity
  `∫ ∂ᵢa ∂ₖb = ∫ ∂ₖa ∂ᵢb` (`korn_pair`), so they are `0`, and so is their `L²` limit.

So `ReaderC.reading_unique_solution` holds as written (`closure_C_unique`, standard axioms). This says nothing about
the paper's well-posedness claim beyond C's (defective, zero-trace) model: there the solution is `0` whatever `f`.
-/

open MeasureTheory Filter Topology Metric ContinuousLinearMap Set
open scoped ENNReal Convolution

noncomputable section

set_option linter.unusedSectionVars false

namespace ElasticityCUnique

open ReaderC
open H10Density (WG wg_of_indicator density_smooth LocalDefining)

theorem partialD_eq (i : Fin 3) (φ : E3 → ℝ) (x : E3) :
    partialD i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := rfl

/-- The `mk` representatives of a C-`H1` field and its weak gradient, with C's identity. -/
theorem mk_data {Ω : Set E3} {v : VecField} {G : Fin 3 → Fin 3 → E3 → ℝ} (hv : HasWeakGrad Ω v G) :
    ∃ v' : VecField, ∃ G' : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ k, StronglyMeasurable (v' k)) ∧ (∀ k i, StronglyMeasurable (G' k i)) ∧
      (∀ k, v k =ᵐ[volume.restrict Ω] v' k) ∧ (∀ k i, G k i =ᵐ[volume.restrict Ω] G' k i) ∧
      HasWeakGrad Ω v' G' := by
  obtain ⟨hv2, hG2, hw⟩ := hv
  refine ⟨fun k => (hv2 k).aestronglyMeasurable.mk (v k),
    fun k i => (hG2 k i).aestronglyMeasurable.mk (G k i),
    fun k => (hv2 k).aestronglyMeasurable.stronglyMeasurable_mk,
    fun k i => (hG2 k i).aestronglyMeasurable.stronglyMeasurable_mk,
    fun k => (hv2 k).aestronglyMeasurable.ae_eq_mk, fun k i => (hG2 k i).aestronglyMeasurable.ae_eq_mk,
    fun k => (hv2 k).ae_eq (hv2 k).aestronglyMeasurable.ae_eq_mk,
    fun k i => (hG2 k i).ae_eq (hG2 k i).aestronglyMeasurable.ae_eq_mk, ?_⟩
  intro k i ψ h1 h2
  have e1 : ∫ x in Ω, (hv2 k).aestronglyMeasurable.mk (v k) x * partialD i ψ x =
      ∫ x in Ω, v k x * partialD i ψ x :=
    integral_congr_ae (by
      filter_upwards [(hv2 k).aestronglyMeasurable.ae_eq_mk] with x hx; rw [hx])
  have e2 : ∫ x in Ω, (hG2 k i).aestronglyMeasurable.mk (G k i) x * ψ x = ∫ x in Ω, G k i x * ψ x :=
    integral_congr_ae (by
      filter_upwards [(hG2 k i).aestronglyMeasurable.ae_eq_mk] with x hx; rw [hx])
  rw [e1, e2]
  exact hw k i ψ h1 h2

/-- The extension by zero of a C-`H1` field has a global weak gradient. -/
theorem wg_ext {Ω : Set E3} (hΩm : MeasurableSet Ω) {v : VecField} {G : Fin 3 → Fin 3 → E3 → ℝ}
    (hv : HasWeakGrad Ω v G) (k i : Fin 3) :
    WG (Ω.indicator (v k)) (EuclideanSpace.single i 1) (Ω.indicator (G k i)) :=
  wg_of_indicator hΩm (fun ψ h1 h2 => hv.2.2 k i ψ h1 h2)

/-- **C's `H1` is the closure of the test fields** on a smooth bounded domain. -/
theorem densityC {Ω : Set E3} (hΩ : SmoothBdd Ω) {v : VecField} {G : Fin 3 → Fin 3 → E3 → ℝ}
    (hv : HasWeakGrad Ω v G) :
    ∃ φ : ℕ → VecField, (∀ n, TestVec Ω (φ n)) ∧
      (∀ k, Tendsto (fun n => eLpNorm (fun x => φ n k x - v k x) 2 (volume.restrict Ω)) atTop (𝓝 0)) ∧
      ∀ k i, Tendsto (fun n => eLpNorm (fun x => partialD i (φ n k) x - G k i x) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
  obtain ⟨hΩo, hΩb, _, hbd⟩ := hΩ
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  obtain ⟨v', G', hvs, hGs, hve, hGe, hv'⟩ := mk_data hv
  have hd : ∀ k, ∃ ψ : ℕ → E3 → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧ HasCompactSupport (ψ n) ∧ tsupport (ψ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (ψ n - Ω.indicator (v' k)) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (ψ n) x (EuclideanSpace.single i 1) -
        Ω.indicator (G' k i) x) 2 volume) atTop (𝓝 0) := by
    intro k
    exact density_smooth hΩo hΩb hbd ((hvs k).indicator hΩm)
      ((memLp_indicator_iff_restrict hΩm).2 (hv'.1 k)) (fun i => (hGs k i).indicator hΩm)
      (fun i => (memLp_indicator_iff_restrict hΩm).2 (hv'.2.1 k i)) (fun i => wg_ext hΩm hv' k i)
      (fun x hx => Set.indicator_of_notMem hx _) (fun i x hx => Set.indicator_of_notMem hx _)
  choose ψ hψ hψ0 hψ1 using hd
  refine ⟨fun n k => ψ k n, fun n k => hψ k n, fun k => ?_, fun k i => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hψ0 k) (fun _ => bot_le)
      (fun n => ?_)
    have hae : (fun x => ψ k n x - v k x) =ᵐ[volume.restrict Ω] (ψ k n - Ω.indicator (v' k)) := by
      filter_upwards [hve k, ae_restrict_mem hΩm] with x hx hxΩ
      rw [Pi.sub_apply, Set.indicator_of_mem hxΩ, hx]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hψ1 k i) (fun _ => bot_le)
      (fun n => ?_)
    have hae : (fun x => partialD i (ψ k n) x - G k i x) =ᵐ[volume.restrict Ω]
        (fun x => fderiv ℝ (ψ k n) x (EuclideanSpace.single i 1) - Ω.indicator (G' k i) x) := by
      filter_upwards [hGe k i, ae_restrict_mem hΩm] with x hx hxΩ
      rw [Set.indicator_of_mem hxΩ, hx, partialD_eq]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-! ## Existence: `0` is a weak solution with any trace in C's trace space -/

theorem weakSol_zero (Ω : Set E3) (lam mu : E3 → ℝ) :
    IsWeakSol Ω lam mu (fun _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨⟨fun _ => MemLp.zero', fun _ _ => MemLp.zero', fun k i ψ _ _ => by simp⟩, fun φ _ => ?_⟩
  simp [bil, divG, strainG]

theorem lint_eq {μ : Measure E3} {g : E3 → ℝ} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = eLpNorm g 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_two (_ ^ (1 / (2 : ℝ))), ← ENNReal.rpow_mul]
  norm_num

theorem sq_le_two {a b c : ℝ≥0∞} (h : a ≤ b + c) : a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 := by
  have h1 : a ^ 2 ≤ (b + c) ^ 2 := by gcongr
  have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow b c (p := 2) (by norm_num)
  simp only [ENNReal.rpow_two] at h2
  have h3 : (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  rw [h3, mul_add] at h2
  exact h1.trans h2

theorem edist_sub_zero (a b c : ℝ) : edist (a - b) 0 ≤ ‖a - c‖ₑ + ‖b - c‖ₑ := by
  rw [edist_eq_enorm_sub, sub_zero]
  calc ‖a - b‖ₑ = ‖(a - c) - (b - c)‖ₑ := by ring_nf
    _ ≤ ‖a - c‖ₑ + ‖b - c‖ₑ := enorm_sub_le

theorem tendsto_sq {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => f n ^ 2) atTop (𝓝 0) := by
  have := ((ENNReal.continuous_pow 2).tendsto 0).comp hf
  rw [show (0 : ℝ≥0∞) ^ 2 = 0 by simp] at this
  exact this

/-- **Every datum of C's trace space is the trace of `0`.** -/
theorem trace_zero {Ω : Set E3} (hΩ : SmoothBdd Ω) {f : E3 → Fin 3 → ℝ} (hf : f ∈ TraceSpace Ω) :
    IsTrace Ω (fun _ _ => 0) (fun _ _ _ => 0) f := by
  obtain ⟨u0, G0, hu0, w, hwc, hH1, hbd⟩ := hf
  obtain ⟨φ, hφT, hφv, hφG⟩ := densityC hΩ hu0
  have hΩm : MeasurableSet Ω := hΩ.1.measurableSet
  set μ := volume.restrict Ω
  have hdw : ∀ n k x, DifferentiableAt ℝ (w n k) x := fun n k x =>
    ((hwc n k).differentiable (by first | exact le_top | simp)) x
  have hdφ : ∀ n k x, DifferentiableAt ℝ (φ n k) x := fun n k x =>
    (((hφT n k).1).differentiable (by first | exact le_top | simp)) x
  refine ⟨fun n k x => w n k x - φ n k x, fun n k => (hwc n k).sub (hφT n k).1, ?_, ?_⟩
  · -- `H¹` convergence to `0`
    have hpd : ∀ n k i x, partialD i (fun x => w n k x - φ n k x) x =
        partialD i (w n k) x - partialD i (φ n k) x := by
      intro n k i x
      simp only [partialD]
      rw [fderiv_fun_sub (hdw n k x) (hdφ n k x)]
      rfl
    -- measurability
    have hu0m : ∀ k, AEStronglyMeasurable (u0 k) μ := fun k => (hu0.1 k).aestronglyMeasurable
    have hG0m : ∀ k i, AEStronglyMeasurable (G0 k i) μ := fun k i => (hu0.2.1 k i).aestronglyMeasurable
    have hcφ : ∀ n k, Continuous (φ n k) := fun n k => (hφT n k).1.continuous
    have hcdφ : ∀ n k i, Continuous fun x => partialD i (φ n k) x := fun n k i =>
      ((hφT n k).1.continuous_fderiv (by first | exact le_top | simp)).clm_apply continuous_const
    set P : ℕ → E3 → ℝ≥0∞ := fun n x => ∑ k, (‖φ n k x - u0 k x‖ₑ ^ 2 +
      ∑ i, ‖partialD i (φ n k) x - G0 k i x‖ₑ ^ 2) with hP
    set A : ℕ → E3 → ℝ≥0∞ := fun n x => ∑ k, (edist (w n k x) (u0 k x) ^ 2 +
      ∑ i, edist (partialD i (w n k) x) (G0 k i x) ^ 2) with hA
    have hPm : ∀ n, AEMeasurable (P n) μ := by
      intro n
      refine Finset.aemeasurable_fun_sum _ (fun k _ => ?_)
      refine (((hcφ n k).aestronglyMeasurable.sub (hu0m k)).enorm.pow_const 2).add ?_
      exact Finset.aemeasurable_fun_sum _ (fun i _ =>
        (((hcdφ n k i).aestronglyMeasurable.sub (hG0m k i)).enorm.pow_const 2))
    have hPint : ∀ n, ∫⁻ x, P n x ∂μ = ∑ k, (eLpNorm (fun x => φ n k x - u0 k x) 2 μ ^ 2 +
        ∑ i, eLpNorm (fun x => partialD i (φ n k) x - G0 k i x) 2 μ ^ 2) := by
      intro n
      rw [hP, lintegral_finsetSum' _ (fun k _ => ?_)]
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        have m1 : AEMeasurable (fun x => ‖φ n k x - u0 k x‖ₑ ^ 2) μ :=
          ((hcφ n k).aestronglyMeasurable.sub (hu0m k)).enorm.pow_const 2
        have m2 : ∀ i, AEMeasurable (fun x => ‖partialD i (φ n k) x - G0 k i x‖ₑ ^ 2) μ := fun i =>
          ((hcdφ n k i).aestronglyMeasurable.sub (hG0m k i)).enorm.pow_const 2
        rw [lintegral_add_left' m1, lint_eq (g := fun x => φ n k x - u0 k x)
          ((hcφ n k).aestronglyMeasurable.sub (hu0m k)),
          lintegral_finsetSum' _ (fun i _ => m2 i)]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => lint_eq (g := fun x => partialD i (φ n k) x - G0 k i x)
          ((hcdφ n k i).aestronglyMeasurable.sub (hG0m k i)))
      · have m1 : AEMeasurable (fun x => ‖φ n k x - u0 k x‖ₑ ^ 2) μ :=
          ((hcφ n k).aestronglyMeasurable.sub (hu0m k)).enorm.pow_const 2
        refine m1.add ?_
        exact Finset.aemeasurable_fun_sum _ (fun i _ =>
          (((hcdφ n k i).aestronglyMeasurable.sub (hG0m k i)).enorm.pow_const 2))
    have hPlim : Tendsto (fun n => ∫⁻ x, P n x ∂μ) atTop (𝓝 0) := by
      simp_rw [hPint]
      have := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun k _ =>
        (tendsto_sq (hφv k)).add (tendsto_finsetSum (Finset.univ : Finset (Fin 3))
          (fun i _ => tendsto_sq (hφG k i))))
      simpa using this
    have hbound : ∀ n x, (∑ k, (edist (w n k x - φ n k x) ((fun _ _ => (0 : ℝ)) k x) ^ 2 +
        ∑ i, edist (partialD i (fun x => w n k x - φ n k x) x) ((fun _ _ _ => (0 : ℝ)) k i x) ^ 2)) ≤
        2 * A n x + 2 * P n x := by
      intro n x
      simp only [hA, hP, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      simp_rw [hpd n k]
      have e1 := sq_le_two (edist_sub_zero (w n k x) (φ n k x) (u0 k x))
      have e2 : ∀ i, edist (partialD i (w n k) x - partialD i (φ n k) x) 0 ^ 2 ≤
          2 * edist (partialD i (w n k) x) (G0 k i x) ^ 2 + 2 * ‖partialD i (φ n k) x - G0 k i x‖ₑ ^ 2 :=
        fun i => by
          have := sq_le_two (edist_sub_zero (partialD i (w n k) x) (partialD i (φ n k) x) (G0 k i x))
          rwa [← edist_eq_enorm_sub] at this
      rw [← edist_eq_enorm_sub] at e1
      calc edist (w n k x - φ n k x) 0 ^ 2 + ∑ i, edist (partialD i (w n k) x - partialD i (φ n k) x) 0 ^ 2
          ≤ (2 * edist (w n k x) (u0 k x) ^ 2 + 2 * ‖φ n k x - u0 k x‖ₑ ^ 2) +
            ∑ i, (2 * edist (partialD i (w n k) x) (G0 k i x) ^ 2 +
              2 * ‖partialD i (φ n k) x - G0 k i x‖ₑ ^ 2) := by
            gcongr with i
            exact e2 i
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      (fun n => lintegral_mono (hbound n))
    have hsum : Tendsto (fun n => 2 * ∫⁻ x, A n x ∂μ + 2 * ∫⁻ x, P n x ∂μ) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := 2) hH1 (Or.inr (by norm_num))
      have h2 := ENNReal.Tendsto.const_mul (a := 2) hPlim (Or.inr (by norm_num))
      simpa using h1.add h2
    refine hsum.congr (fun n => ?_)
    rw [lintegral_add_right' _ ((hPm n).const_mul 2), lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num)]
  · -- on the boundary the test fields vanish
    refine (hbd).congr (fun n => setLIntegral_congr_fun isClosed_frontier.measurableSet (fun x hx => ?_))
    have hxΩ : x ∉ Ω := fun h => (hΩ.1.frontier_eq ▸ hx).2 h
    have h0 : ∀ k, φ n k x = 0 := fun k =>
      image_eq_zero_of_notMem_tsupport (fun ht => hxΩ ((hφT n k).2.2 ht))
    simp [h0]

/-! ## Uniqueness: every C-weak solution is `0` -/

theorem coerc_core {l m : ℝ} (hm : 0 < m) (h3 : 0 < 3 * l + 2 * m) (a b c p q r : ℝ) :
    0 ≤ l * (a + b + c) * (a + b + c) + 2 * m * (a ^ 2 + b ^ 2 + c ^ 2 + (p ^ 2 + q ^ 2 + r ^ 2) / 2) ∧
      (l * (a + b + c) * (a + b + c) + 2 * m * (a ^ 2 + b ^ 2 + c ^ 2 + (p ^ 2 + q ^ 2 + r ^ 2) / 2) ≤ 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ p = 0 ∧ q = 0 ∧ r = 0) := by
  have hQ0 : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + (p ^ 2 + q ^ 2 + r ^ 2) / 2 := by positivity
  have ht : (a + b + c) * (a + b + c) ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2 + (p ^ 2 + q ^ 2 + r ^ 2) / 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), sq_nonneg p, sq_nonneg q,
      sq_nonneg r]
  generalize hQ : a ^ 2 + b ^ 2 + c ^ 2 + (p ^ 2 + q ^ 2 + r ^ 2) / 2 = Q at hQ0 ht ⊢
  have hkey : min (2 * m) (3 * l + 2 * m) * Q ≤ l * (a + b + c) * (a + b + c) + 2 * m * Q := by
    rcases le_or_gt 0 l with hl | hl
    · have : 0 ≤ l * (a + b + c) * (a + b + c) := by
        rw [mul_assoc]; exact mul_nonneg hl (mul_self_nonneg _)
      nlinarith [min_le_left (2 * m) (3 * l + 2 * m)]
    · have h1 : 3 * l * Q ≤ l * (a + b + c) * (a + b + c) := by
        rw [mul_assoc]; nlinarith
      nlinarith [min_le_right (2 * m) (3 * l + 2 * m)]
  have hmin : 0 < min (2 * m) (3 * l + 2 * m) := lt_min (by linarith) h3
  refine ⟨le_trans (mul_nonneg hmin.le hQ0) hkey, fun hle => ?_⟩
  have hQz : Q = 0 := le_antisymm (by nlinarith) hQ0
  subst hQz
  have sa := sq_nonneg a; have sb := sq_nonneg b; have sc := sq_nonneg c
  have sp := sq_nonneg p; have sq := sq_nonneg q; have sr := sq_nonneg r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply pow_eq_zero_iff (two_ne_zero) |>.1 <;> linarith

/-- Pointwise coercivity of the energy density (`μ > 0`, `3λ + 2μ > 0`). -/
theorem coerc {l m : ℝ} (hm : 0 < m) (h3 : 0 < 3 * l + 2 * m) (G : Fin 3 → Fin 3 → ℝ) :
    0 ≤ l * (∑ k, G k k) * (∑ k, G k k) +
        2 * m * ∑ i, ∑ j, ((G i j + G j i) / 2) * ((G i j + G j i) / 2) ∧
      (l * (∑ k, G k k) * (∑ k, G k k) +
        2 * m * ∑ i, ∑ j, ((G i j + G j i) / 2) * ((G i j + G j i) / 2) ≤ 0 →
        ∀ i j, G i j + G j i = 0) := by
  have hQ : ∑ i, ∑ j, ((G i j + G j i) / 2) * ((G i j + G j i) / 2) =
      G 0 0 ^ 2 + G 1 1 ^ 2 + G 2 2 ^ 2 +
        ((G 0 1 + G 1 0) ^ 2 + (G 0 2 + G 2 0) ^ 2 + (G 1 2 + G 2 1) ^ 2) / 2 := by
    simp only [Fin.sum_univ_three]; ring
  have ht : ∑ k, G k k = G 0 0 + G 1 1 + G 2 2 := by simp [Fin.sum_univ_three]
  rw [hQ, ht]
  obtain ⟨h1, h2⟩ := coerc_core hm h3 (G 0 0) (G 1 1) (G 2 2) (G 0 1 + G 1 0) (G 0 2 + G 2 0)
    (G 1 2 + G 2 1)
  refine ⟨h1, fun hle => ?_⟩
  obtain ⟨ha, hb, hc, hp, hq, hr⟩ := h2 hle
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The stress: `bil λ μ G H = Σ_{k,i} Sf2 λ μ G k i · H_{ki}`. -/
def Sf2 (lam mu : E3 → ℝ) (G : Fin 3 → Fin 3 → E3 → ℝ) (k i : Fin 3) (x : E3) : ℝ :=
  (if k = i then (1 : ℝ) else 0) * (lam x * divG G x) + mu x * (G k i x + G i k x)

theorem bil_eq2 (lam mu : E3 → ℝ) (G H : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) :
    bil lam mu G H x = ∑ k, ∑ i, Sf2 lam mu G k i x * H k i x := by
  simp [bil, divG, strainG, Sf2, Fin.sum_univ_three]
  ring

theorem memLp_bdd_mul {μ : Measure E3} {a d : E3 → ℝ} {C : ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : ∀ᵐ x ∂μ, |a x| ≤ C) (hd : MemLp d 2 μ) : MemLp (fun x => a x * d x) 2 μ := by
  refine hd.of_le_mul (c := C) (ha.mul hd.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem memLp_divG {μ : Measure E3} {G : Fin 3 → Fin 3 → E3 → ℝ} (hG : ∀ k i, MemLp (G k i) 2 μ) :
    MemLp (divG G) 2 μ := by
  have : divG G = fun x => G 0 0 x + G 1 1 x + G 2 2 x := by
    funext x; simp [divG, Fin.sum_univ_three]
  rw [this]
  exact ((hG 0 0).add (hG 1 1)).add (hG 2 2)

/-- `|∫ f g| ≤ ‖f‖₂ ‖g‖₂` (from `RefuteC.lean`). -/
theorem abs_integral_mul_le {μ : Measure E3} {f g : E3 → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := abs_real_inner_le_norm hf.toLp hg.toLp
  have e : inner ℝ hf.toLp hg.toLp = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
    simp [mul_comm]
  rw [e, Lp.norm_toLp, Lp.norm_toLp] at h
  exact h

theorem tendsto_integral_mul {μ : Measure E3} {S : E3 → ℝ} (hS : MemLp S 2 μ)
    {a : ℕ → E3 → ℝ} {b : E3 → ℝ} (ha : ∀ n, MemLp (a n) 2 μ) (hb : MemLp b 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => a n x - b x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, S x * a n x ∂μ) atTop (𝓝 (∫ x, S x * b x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd : ∀ n, MemLp (fun x => a n x - b x) 2 μ := fun n => (ha n).sub hb
  have e : ∀ n, ∫ x, S x * a n x ∂μ - ∫ x, S x * b x ∂μ = ∫ x, S x * (a n x - b x) ∂μ := by
    intro n
    have i1 : Integrable (fun x => S x * a n x) μ := hS.integrable_mul (ha n)
    have i2 : Integrable (fun x => S x * b x) μ := hS.integrable_mul hb
    rw [← integral_sub i1 i2]
    congr 1
    funext x
    ring
  apply squeeze_zero (g := fun n => (eLpNorm S 2 μ).toReal * (eLpNorm (fun x => a n x - b x) 2 μ).toReal)
  · exact fun n => norm_nonneg _
  · intro n
    rw [e n, Real.norm_eq_abs]
    exact abs_integral_mul_le hS (hd n)
  · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa using this.const_mul (eLpNorm S 2 μ).toReal

theorem memLp_partialD_test {Ω : Set E3} {φ : VecField} (hφ : TestVec Ω φ) (k i : Fin 3) :
    MemLp (fun x => partialD i (φ k) x) 2 (volume.restrict Ω) := by
  obtain ⟨h1, h2, _⟩ := hφ k
  have hcont : Continuous (fun x => partialD i (φ k) x) :=
    (h1.continuous_fderiv (by first | exact le_top | simp)).clm_apply continuous_const
  exact (hcont.memLp_of_hasCompactSupport (h2.fderiv_apply (𝕜 := ℝ) _)).restrict Ω

/-- Integration by parts twice and symmetry of second derivatives. -/
theorem korn_pair {a b : E3 → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b) (v w : E3) :
    ∫ x, fderiv ℝ a x v * fderiv ℝ b x w = ∫ x, fderiv ℝ a x w * fderiv ℝ b x v := by
  have hda : Differentiable ℝ a := ha.differentiable (by first | exact le_top | simp)
  have hdb : Differentiable ℝ b := hb.differentiable (by first | exact le_top | simp)
  have hfa : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ a) := ha.fderiv_right (by first | exact le_top | simp)
  have hdfa : Differentiable ℝ (fderiv ℝ a) := hfa.differentiable (by first | exact le_top | simp)
  have hsm : ∀ u : E3, ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ a x u) := fun u => hfa.clm_apply contDiff_const
  have hdd : ∀ u x, fderiv ℝ (fun x => fderiv ℝ a x u) x = fun z => fderiv ℝ (fderiv ℝ a) x z u := by
    intro u x
    ext z
    rw [fderiv_clm_apply (hdfa x) (differentiableAt_const u)]
    simp
  have hcs : ∀ u, HasCompactSupport (fun x => fderiv ℝ a x u) := fun u => hac.fderiv_apply (𝕜 := ℝ) u
  have hcb : ∀ u, Continuous fun x => fderiv ℝ b x u := fun u =>
    (hb.continuous_fderiv (by first | exact le_top | simp)).clm_apply continuous_const
  have ibp : ∀ u u', ∫ x, fderiv ℝ a x u * fderiv ℝ b x u' =
      -∫ x, fderiv ℝ (fderiv ℝ a) x u' u * b x := by
    intro u u'
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun x => fderiv ℝ a x u) (g := b) (v := u') ?_ ?_ ?_
      (fun x _ => ((hsm u).differentiable (by first | exact le_top | simp)) x) (fun x _ => hdb x)
    · rw [this]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hdd u x]
    · simp only [hdd]
      exact ((hfa.continuous_fderiv (by first | exact le_top | simp)).clm_apply continuous_const
        |>.clm_apply continuous_const |>.mul hb.continuous).integrable_of_hasCompactSupport
        ((hac.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ) |>.mono (fun x hx => by
          intro h0; apply hx; simp [h0]) |>.mul_right)
    · exact ((hsm u).continuous.mul (hcb u')).integrable_of_hasCompactSupport (hcs u).mul_right
    · exact ((hsm u).continuous.mul hb.continuous).integrable_of_hasCompactSupport (hcs u).mul_right
  rw [ibp v w, ibp w v]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [(ha.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v]

/-- Bounds and measurability of an admissible modulus on `Ω`. -/
theorem modulus_data {Ω : Set E3} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {f : E3 → ℝ}
    (hf : SmoothOnClosure Ω f) :
    AEStronglyMeasurable f (volume.restrict Ω) ∧ ∃ C, ∀ᵐ x ∂(volume.restrict Ω), |f x| ≤ C := by
  obtain ⟨F, hF, hFeq⟩ := hf
  have hK : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  refine ⟨hF.continuous.aestronglyMeasurable.congr ?_, C, ?_⟩
  · filter_upwards [ae_restrict_mem hΩm] with x hx using (hFeq x (subset_closure hx)).symm
  · filter_upwards [ae_restrict_mem hΩm] with x hx
    rw [hFeq x (subset_closure hx), ← Real.norm_eq_abs]
    exact hC x (subset_closure hx)

/-- **`∫_Ω bil(∇v, ∇v) = 0` for every C-weak solution** (pass to the limit in the weak equation). -/
theorem bil_self_zero {Ω : Set E3} (hΩ : SmoothBdd Ω) {lam mu : E3 → ℝ} (h : Admissible Ω lam mu)
    {v : VecField} {G : Fin 3 → Fin 3 → E3 → ℝ} (hv : IsWeakSol Ω lam mu v G) :
    ∫ x in Ω, bil lam mu G G x = 0 ∧ ∀ k i, MemLp (Sf2 lam mu G k i) 2 (volume.restrict Ω) := by
  have hΩm : MeasurableSet Ω := hΩ.1.measurableSet
  obtain ⟨hlm, Cl, hlb⟩ := modulus_data hΩm hΩ.2.1 h.1
  obtain ⟨hmm, Cm, hmb⟩ := modulus_data hΩm hΩ.2.1 h.2.1
  have hG2 := hv.1.2.1
  have hS : ∀ k i, MemLp (Sf2 lam mu G k i) 2 (volume.restrict Ω) := fun k i =>
    ((memLp_bdd_mul hlm hlb (memLp_divG hG2)).const_mul _).add
      (memLp_bdd_mul hmm hmb ((hG2 k i).add (hG2 i k)))
  have hint : ∀ {H : Fin 3 → Fin 3 → E3 → ℝ}, (∀ k i, MemLp (H k i) 2 (volume.restrict Ω)) →
      ∫ x in Ω, bil lam mu G H x = ∑ k, ∑ i, ∫ x in Ω, Sf2 lam mu G k i x * H k i x := by
    intro H hH
    simp_rw [bil_eq2]
    have hi : ∀ k i, Integrable (fun x => Sf2 lam mu G k i x * H k i x) (volume.restrict Ω) :=
      fun k i => (hS k i).integrable_mul (hH k i)
    calc ∫ x in Ω, ∑ k, ∑ i, Sf2 lam mu G k i x * H k i x
        = ∑ k, ∫ x in Ω, ∑ i, Sf2 lam mu G k i x * H k i x :=
          integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun i _ => hi k i))
      _ = _ := Finset.sum_congr rfl (fun k _ => integral_finset_sum _ (fun i _ => hi k i))
  refine ⟨?_, hS⟩
  obtain ⟨φ, hφT, -, hφG⟩ := densityC hΩ hv.1
  have hgrad : ∀ n k i, MemLp (fun x => partialD i (φ n k) x) 2 (volume.restrict Ω) :=
    fun n k i => memLp_partialD_test (hφT n) k i
  have h0 : ∀ n, ∫ x in Ω, bil lam mu G (gradOf (φ n)) x = 0 := fun n => hv.2 (φ n) (hφT n)
  have hlim : Tendsto (fun n => ∫ x in Ω, bil lam mu G (gradOf (φ n)) x) atTop
      (𝓝 (∫ x in Ω, bil lam mu G G x)) := by
    have e : (fun n => ∫ x in Ω, bil lam mu G (gradOf (φ n)) x) =
        fun n => ∑ k, ∑ i, ∫ x in Ω, Sf2 lam mu G k i x * partialD i (φ n k) x := by
      funext n
      exact hint (fun k i => hgrad n k i)
    rw [e, hint hG2]
    refine tendsto_finsetSum _ (fun k _ => tendsto_finsetSum _ (fun i _ => ?_))
    exact tendsto_integral_mul (hS k i) (fun n => hgrad n k i) (hG2 k i) (hφG k i)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n => (h0 n).symm))

/-- **The strain of a C-weak solution vanishes a.e. on `Ω`.** -/
theorem strain_zero {Ω : Set E3} (hΩ : SmoothBdd Ω) {lam mu : E3 → ℝ} (h : Admissible Ω lam mu)
    {v : VecField} {G : Fin 3 → Fin 3 → E3 → ℝ} (hv : IsWeakSol Ω lam mu v G) :
    ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, G i j x + G j i x = 0 := by
  have hΩm : MeasurableSet Ω := hΩ.1.measurableSet
  obtain ⟨hz, hS⟩ := bil_self_zero hΩ h hv
  have hpos : ∀ x ∈ Ω, 0 ≤ bil lam mu G G x ∧ (bil lam mu G G x ≤ 0 → ∀ i j, G i j x + G j i x = 0) := by
    intro x hx
    exact coerc (h.2.2.1 x (subset_closure hx)) (h.2.2.2 x (subset_closure hx)) (fun i j => G i j x)
  have hnn : 0 ≤ᵐ[volume.restrict Ω] fun x => bil lam mu G G x := by
    filter_upwards [ae_restrict_mem hΩm] with x hx using (hpos x hx).1
  have hI : Integrable (fun x => bil lam mu G G x) (volume.restrict Ω) := by
    simp_rw [bil_eq2]
    exact integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun i _ =>
      (hS k i).integrable_mul (hv.1.2.1 k i)))
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hI).1 hz
  filter_upwards [hae, ae_restrict_mem hΩm] with x hx hxΩ
  exact (hpos x hxΩ).2 (le_of_eq hx)

/-- A continuous linear map on `ℝ³` vanishing on the coordinate vectors is zero. -/
theorem clm_eq_zero {L : E3 →L[ℝ] ℝ} (h : ∀ i, L (EuclideanSpace.single i 1) = 0) : L = 0 := by
  have hb : (L : E3 →ₗ[ℝ] ℝ) = 0 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext (fun i => by
    simp [EuclideanSpace.basisFun_apply, h i])
  ext x
  exact congrArg (fun f : E3 →ₗ[ℝ] ℝ => f x) hb

/-- **Every C-weak solution vanishes a.e. on `Ω`.** -/
theorem weakSol_eq_zero {Ω : Set E3} (hΩ : SmoothBdd Ω) {lam mu : E3 → ℝ} (h : Admissible Ω lam mu)
    {v : VecField} {G : Fin 3 → Fin 3 → E3 → ℝ} (hv : IsWeakSol Ω lam mu v G) :
    ∀ k, v k =ᵐ[volume.restrict Ω] 0 := by
  have hΩm : MeasurableSet Ω := hΩ.1.measurableSet
  have hΩb := hΩ.2.1
  obtain ⟨v', G', hvs, hGs, hve, hGe, hv'⟩ := mk_data hv.1
  have hstr := strain_zero hΩ h hv
  -- the extensions by zero
  set vt : Fin 3 → E3 → ℝ := fun k => Ω.indicator (v' k) with hvt
  set Gt : Fin 3 → Fin 3 → E3 → ℝ := fun k i => Ω.indicator (G' k i) with hGt
  have hvt2 : ∀ k, MemLp (vt k) 2 volume := fun k => (memLp_indicator_iff_restrict hΩm).2 (hv'.1 k)
  have hGt2 : ∀ k i, MemLp (Gt k i) 2 volume := fun k i =>
    (memLp_indicator_iff_restrict hΩm).2 (hv'.2.1 k i)
  have hvtl : ∀ k, LocallyIntegrable (vt k) volume := fun k => (hvt2 k).locallyIntegrable (by norm_num)
  have hGtl : ∀ k i, LocallyIntegrable (Gt k i) volume := fun k i =>
    (hGt2 k i).locallyIntegrable (by norm_num)
  have hwg : ∀ k i, WG (vt k) (EuclideanSpace.single i 1) (Gt k i) := fun k i => wg_ext hΩm hv' k i
  have hsym : ∀ k i, (fun z => Gt k i z + Gt i k z) =ᵐ[volume] 0 := by
    intro k i
    have h1 : ∀ᵐ x ∂(volume.restrict Ω), G' k i x + G' i k x = 0 := by
      filter_upwards [hstr, hGe k i, hGe i k] with x hx e1 e2
      rw [← e1, ← e2]; exact hx k i
    have h2 := (ae_restrict_iff' hΩm).1 h1
    filter_upwards [h2] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [hGt, Set.indicator_of_mem hxΩ, Pi.zero_apply]; exact hx hxΩ
    · simp [hGt, Set.indicator_of_notMem hxΩ]
  have hvtc : ∀ k, HasCompactSupport (vt k) := fun k =>
    isCompact_of_isClosed_isBounded isClosed_closure
      (hΩb.closure.subset (closure_mono (Set.support_indicator_subset)))
  -- every mollification of the extension is zero
  have hmoll : ∀ (ψ : ContDiffBump (0 : E3)) k, (ψ.normed volume ⋆[lsmul ℝ ℝ, volume] vt k) = 0 := by
    intro ψ
    set u : Fin 3 → E3 → ℝ := fun k => ψ.normed volume ⋆[lsmul ℝ ℝ, volume] vt k with hu
    have hus : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k) := fun k => H10Density.contDiff_conv ψ (hvtl k)
    have huc : ∀ k, HasCompactSupport (u k) := fun k =>
      (ψ.hasCompactSupport_normed (μ := volume)).convolution _ (hvtc k)
    have hdu : ∀ k i y, fderiv ℝ (u k) y (EuclideanSpace.single i 1) =
        (ψ.normed volume ⋆[lsmul ℝ ℝ, volume] Gt k i) y := fun k i y =>
      H10Density.grad_conv ψ (hvtl k) (hwg k i) y
    -- the symmetric gradient of `u` vanishes everywhere
    have hA : ∀ k i y, fderiv ℝ (u k) y (EuclideanSpace.single i 1) +
        fderiv ℝ (u i) y (EuclideanSpace.single k 1) = 0 := by
      intro k i y
      rw [hdu, hdu, H10Density.conv_swap, H10Density.conv_swap]
      have i1 : Integrable (fun z => ψ.normed volume (y - z) * Gt k i z) volume :=
        ((hGtl k i).integrable_smul_right_of_hasCompactSupport
          (H10Density.shift_contDiff ψ y).continuous (H10Density.shift_compact ψ y)).congr
          (Eventually.of_forall fun z => by simp [smul_eq_mul, mul_comm])
      have i2 : Integrable (fun z => ψ.normed volume (y - z) * Gt i k z) volume :=
        ((hGtl i k).integrable_smul_right_of_hasCompactSupport
          (H10Density.shift_contDiff ψ y).continuous (H10Density.shift_compact ψ y)).congr
          (Eventually.of_forall fun z => by simp [smul_eq_mul, mul_comm])
      rw [← integral_add i1 i2]
      have : (fun z => ψ.normed volume (y - z) * Gt k i z + ψ.normed volume (y - z) * Gt i k z) =ᵐ[volume]
          fun _ => (0 : ℝ) := by
        filter_upwards [hsym k i] with z hz
        rw [← mul_add]; simp only [Pi.zero_apply] at hz; rw [hz, mul_zero]
      rw [integral_congr_ae this, integral_zero]
    have hcd : ∀ k i, Continuous fun y => fderiv ℝ (u k) y (EuclideanSpace.single i 1) := fun k i =>
      ((hus k).continuous_fderiv (by first | exact le_top | simp)).clm_apply continuous_const
    -- all first derivatives vanish (Korn)
    have hD : ∀ k i y, fderiv ℝ (u k) y (EuclideanSpace.single i 1) = 0 := by
      intro k i
      have hkk : ∀ y, fderiv ℝ (u k) y (EuclideanSpace.single k 1) = 0 := fun y => by
        have := hA k k y; linarith
      have hii : ∀ y, fderiv ℝ (u i) y (EuclideanSpace.single i 1) = 0 := fun y => by
        have := hA i i y; linarith
      have hkp := korn_pair (hus k) (hus i) (huc k) (huc i) (EuclideanSpace.single i 1)
        (EuclideanSpace.single k 1)
      simp only [hkk, hii, zero_mul, integral_zero] at hkp
      have hsq : ∫ y, fderiv ℝ (u k) y (EuclideanSpace.single i 1) *
          fderiv ℝ (u k) y (EuclideanSpace.single i 1) = 0 := by
        have e : (fun y => fderiv ℝ (u k) y (EuclideanSpace.single i 1) *
            fderiv ℝ (u k) y (EuclideanSpace.single i 1)) =
            fun y => -(fderiv ℝ (u k) y (EuclideanSpace.single i 1) *
              fderiv ℝ (u i) y (EuclideanSpace.single k 1)) := by
          funext y
          have := hA k i y
          rw [show fderiv ℝ (u i) y (EuclideanSpace.single k 1) =
            -fderiv ℝ (u k) y (EuclideanSpace.single i 1) by linarith]
          ring
        rw [e, integral_neg, hkp, neg_zero]
      have hint : Integrable (fun y => fderiv ℝ (u k) y (EuclideanSpace.single i 1) *
          fderiv ℝ (u k) y (EuclideanSpace.single i 1)) volume :=
        ((hcd k i).mul (hcd k i)).integrable_of_hasCompactSupport
          (((huc k).fderiv_apply (𝕜 := ℝ) _).mul_right)
      have hae := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg _) hint).1 hsq
      have hcont : (fun y => fderiv ℝ (u k) y (EuclideanSpace.single i 1) *
          fderiv ℝ (u k) y (EuclideanSpace.single i 1)) = 0 :=
        (((hcd k i).mul (hcd k i)).ae_eq_iff_eq volume continuous_const).1 hae
      intro y
      have := congrFun hcont y
      simpa using this
    intro k
    have hdiff : Differentiable ℝ (u k) := (hus k).differentiable (by first | exact le_top | simp)
    have hf0 : ∀ y, fderiv ℝ (u k) y = 0 := fun y => clm_eq_zero (fun i => hD k i y)
    obtain ⟨y0, hy0⟩ : ∃ y0, y0 ∉ tsupport (u k) := by
      by_contra hc
      push_neg at hc
      exact (huc k).ne_univ (Set.eq_univ_of_forall hc)
    funext y
    show u k y = 0
    rw [is_const_of_fderiv_eq_zero hdiff hf0 y y0, image_eq_zero_of_notMem_tsupport hy0]
  -- pass to the limit
  intro k
  set φ : ℕ → ContDiffBump (0 : E3) := fun n => H10Density.bumpR (1 / ((n : ℝ) + 1)) (by positivity)
  have hT := H10Density.tendsto_T φ (fun _ => 0) (tendsto_one_div_add_atTop_nhds_zero_nat)
    tendsto_const_nhds ((hvs k).indicator hΩm) (hvt2 k)
  have hT0 : ∀ n, H10Density.T (φ n) 0 (vt k) = 0 := by
    intro n; funext x
    simp only [H10Density.T, add_zero, hmoll (φ n) k, Pi.zero_apply]
  have hT' : Tendsto (fun _ : ℕ => eLpNorm (vt k) 2 volume) atTop (𝓝 0) :=
    hT.congr (fun n => by
      show eLpNorm (H10Density.T (φ n) 0 (vt k) - vt k) 2 volume = _
      rw [hT0 n, zero_sub, eLpNorm_neg])
  have hz : eLpNorm (vt k) 2 volume = 0 := tendsto_nhds_unique tendsto_const_nhds hT'
  have hvt0 : vt k =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num)).1 hz
  filter_upwards [hve k, ae_restrict_of_ae hvt0, ae_restrict_mem hΩm] with x h1 h2 hx
  rw [h1, ← Set.indicator_of_mem hx (v' k)]
  exact h2

/-- **Reader C's `reading_unique_solution` holds** (standard axioms). -/
theorem closure_C_unique : type_of% @ReaderC.reading_unique_solution := by
  intro Ω hΩ lam mu h f hf
  refine ⟨fun _ _ => 0, ⟨fun _ _ _ => 0, weakSol_zero Ω lam mu, trace_zero hΩ hf⟩, ?_⟩
  rintro v ⟨G, hv, -⟩ k
  exact weakSol_eq_zero hΩ h hv k

end ElasticityCUnique

#print axioms ElasticityCUnique.closure_C_unique


