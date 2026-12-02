import Readings.liphilbert
import ComparatorChallenges.LipschitzHilbert

/- Pin fix (run 2026-12-02T1228Z) of runs/2026-12-02T0828Z/O/liphilbert/closure/Closure.lean. The replay builds
closures with the outside project's lean options, and OpenAI's lakefile sets `autoImplicit := false`; the original
`pv_eq` used `a` as an auto-bound implicit ("Unknown identifier `a`" at 127:39), so `rw [pv_eq]` in
`trunc_tendsto` failed and closure_A/B/C fell to sorryAx. Only change: `pv_eq` binds `(a : ℝ)` explicitly, and
`set_option autoImplicit false` below makes local checks (compile_closure.sh) match the replay. Statements and all
other proofs are unchanged. -/
set_option autoImplicit false

/-! # Target O, family O102 (scope document 083): reader A's Theorem 1.1 (both displays) closed against the frozen
statement `OAI.LipschitzHilbert.main` (run 2026-12-02T0828Z).

Links.
* **Truncation.** Reader A's set integral over `{t | ε < |t| ∧ |t| < a}` of `f(x − t v(x))/t` is the frozen
  `twoSidedTruncation` (interval integrals over `[−a, −ε]` and `[ε, a]` of `t⁻¹ • f(x − t v(x))`) for `0 < ε < a`:
  the set is the disjoint union of two open intervals, the integrand is continuous on their closures, and an
  interval integral over `Ioc` equals the one over `Ioo`.
* **`MemLp`.** Reader A also asks the truncation to be in L²; the frozen statement's bounded L² extension `T` agrees
  a.e. with the truncation on Schwartz functions, so the truncation is a.e. equal to an L² class.
* **Constants.** The frozen `C : ℝ≥0` with `0 < C`; reader A's `ENNReal.ofReal C` is `(C : ℝ≥0∞)`.
* **Principal value.** For `0 < ε < a` the frozen two-sided truncation is `∫_ε^a h`, where `h` is the frozen
  principal value's integrand (the symmetric quotient `t⁻¹(f(x − t v) − f(x + t v))`, extended at 0 by the
  derivative); `h` is continuous (slope of a differentiable function vanishing at 0), so `∫_ε^a h → ∫_0^a h`, the
  frozen `smoothPrincipalValue`: reader A's pointwise limit exists and is the frozen principal value. Its `L²` bound,
  weak-(2,2) bound (`level = ofReal λ`) and `MemLp` (from the frozen extension) follow.
Reader C (the same displays; its set written in the other order, its principal value a `limUnder`, which the
proved convergence pins) is closed the same way. Reader B (real-valued Schwartz functions) is closed through the complex inclusion `postcompCLM ofRealCLM`: its
truncations are real parts, the frozen principal value of the inclusion is real, norms agree. The scaled form
(A, B, C) is not closed here. -/

open MeasureTheory Set OAI.LipschitzHilbert

namespace TargetO.LipHilbert

theorem set_split (ε a : ℝ) (hε : 0 < ε) :
    {t : ℝ | ε < |t| ∧ |t| < a} = Ioo (-a) (-ε) ∪ Ioo ε a := by
  ext t
  simp only [mem_setOf_eq, mem_union, mem_Ioo]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    constructor
    · intro h; right; exact h
    · rintro (h | h)
      · linarith [h.2]
      · exact h
  · rw [abs_of_neg ht]
    constructor
    · intro h; left; constructor <;> linarith [h.1, h.2]
    · rintro (h | h)
      · constructor <;> linarith [h.1, h.2]
      · linarith [h.1]

theorem kernel_cont (v : Plane → Plane) (hv : Continuous v) (f : SchwartzMap Plane ℂ) (x : Plane) (s : Set ℝ)
    (hs : ∀ t ∈ s, t ≠ 0) :
    ContinuousOn (fun t : ℝ => f (x - t • v x) / (t : ℂ)) s := by
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (f.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).continuousOn
  · exact Complex.continuous_ofReal.continuousOn
  · intro t ht; exact_mod_cast hs t ht

theorem trunc_eq (v : Plane → Plane) (hv : Continuous v) (f : SchwartzMap Plane ℂ) (ε a : ℝ) (hε : 0 < ε)
    (hεa : ε < a) (x : Plane) :
    ReaderA.truncHilbert v a ε (f : Plane → ℂ) x = twoSidedTruncation v ε a f x := by
  have hK : ∀ t : ℝ, directionalKernel v f x t = f (x - t • v x) / (t : ℂ) := by
    intro t
    simp only [directionalKernel, sample, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  have hint1 : IntegrableOn (fun t : ℝ => f (x - t • v x) / (t : ℂ)) (Ioo (-a) (-ε)) volume :=
    ((kernel_cont v hv f x (Icc (-a) (-ε)) fun t ht => by linarith [ht.2]).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ => f (x - t • v x) / (t : ℂ)) (Ioo ε a) volume :=
    ((kernel_cont v hv f x (Icc ε a) fun t ht => by linarith [ht.1]).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  unfold ReaderA.truncHilbert twoSidedTruncation
  rw [set_split ε a hε, setIntegral_union ?_ measurableSet_Ioo hint1 hint2]
  · simp only [hK]
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hεa.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  · rw [Set.disjoint_left]
    rintro t ht1 ht2
    linarith [ht1.2, ht2.1]

theorem closure_A_truncated (hF : type_of% @main) : type_of% @ReaderA.reading_liphilbert_thm_1_1_truncated := by
  obtain ⟨a, ⟨ha0, ha1⟩, C, hC, hS⟩ := hF
  refine ⟨a, C, ha0, ha1, C.2, fun v hvU hv1 => ?_⟩
  obtain ⟨h1, -, -, h4, -⟩ := hS v hv1 hvU.1
  intro f ε hε hεa
  have heq : ReaderA.truncHilbert v a ε (f : Plane → ℂ) = twoSidedTruncation v ε a f :=
    funext (trunc_eq v hv1.continuous f ε a hε hεa)
  rw [heq, ENNReal.ofReal_coe_nnreal]
  refine ⟨?_, h1 ε hε hεa f⟩
  obtain ⟨T, -, hT⟩ := h4 ε hε hεa
  exact (Lp.memLp (T (f.toLp 2 volume))).ae_eq (hT f)

/-! ## The principal value -/

section PV
open Filter Topology

variable (v : Plane → Plane) (f : SchwartzMap Plane ℂ) (x : Plane)

/-- The symmetric difference `g(t) = f(x − t v(x)) − f(x + t v(x))`. -/
def gsym : ℝ → ℂ := fun t => f (sample v t x) - f (sample v (-t) x)

theorem gsym_zero : gsym v f x 0 = 0 := by simp [gsym, sample]

theorem gsym_diff : Differentiable ℝ (gsym v f x) := by
  have h1 : Differentiable ℝ (fun t : ℝ => sample v t x) := by
    unfold sample; fun_prop
  have h2 : Differentiable ℝ (fun t : ℝ => sample v (-t) x) := by
    unfold sample; fun_prop
  exact (f.differentiable.comp h1).sub (f.differentiable.comp h2)

/-- The frozen principal value's integrand. -/
noncomputable def hpv : ℝ → ℂ := Function.update (fun t => t⁻¹ • gsym v f x t) 0 (deriv (gsym v f x) 0)

theorem hpv_cont : Continuous (hpv v f x) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    unfold hpv
    rw [continuousAt_update_same]
    have := ((gsym_diff v f x) 0).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at this
    refine this.congr' (Eventually.of_forall fun s => ?_)
    simp [slope_def_module, gsym_zero]
  · have hc : ContinuousAt (fun s : ℝ => s⁻¹ • gsym v f x s) t :=
      ((continuousAt_inv₀ ht).smul (gsym_diff v f x).continuous.continuousAt)
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    simp [hpv, Function.update_of_ne hs]

theorem pv_eq (a : ℝ) : smoothPrincipalValue v a f x = ∫ t in (0 : ℝ)..a, hpv v f x t := rfl

theorem two_sided_eq (ε a : ℝ) (hε : 0 < ε) (hεa : ε < a) :
    twoSidedTruncation v ε a f x = ∫ t in ε..a, hpv v f x t := by
  have hk : ContinuousOn (fun t : ℝ => directionalKernel v f x t) (Set.uIcc ε a) := by
    have hpos : ∀ t ∈ Set.uIcc ε a, t ≠ 0 := by
      intro t ht; rw [Set.uIcc_of_le hεa.le] at ht; exact ne_of_gt (lt_of_lt_of_le hε ht.1)
    unfold directionalKernel sample
    refine ContinuousOn.smul (continuousOn_inv₀.mono fun t ht => hpos t ht) ?_
    exact (f.continuous.comp (by fun_prop)).continuousOn
  have hk' : ContinuousOn (fun t : ℝ => directionalKernel v f x (-t)) (Set.uIcc ε a) := by
    have hpos : ∀ t ∈ Set.uIcc ε a, -t ≠ 0 := by
      intro t ht; rw [Set.uIcc_of_le hεa.le] at ht; have := lt_of_lt_of_le hε ht.1; linarith
    unfold directionalKernel sample
    refine ContinuousOn.smul ((continuousOn_inv₀.comp continuousOn_neg fun t ht => hpos t ht)) ?_
    exact (f.continuous.comp (by fun_prop)).continuousOn
  unfold twoSidedTruncation
  have hneg : (∫ t in -a..-ε, directionalKernel v f x t) = ∫ t in ε..a, directionalKernel v f x (-t) := by
    rw [intervalIntegral.integral_comp_neg]
  rw [hneg, ← intervalIntegral.integral_add hk'.intervalIntegrable hk.intervalIntegrable]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hεa.le] at ht
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hε ht.1)
  simp only [hpv, Function.update_of_ne ht0, gsym, directionalKernel, inv_neg, neg_smul, smul_sub]
  abel

theorem trunc_tendsto (a : ℝ) (ha : 0 < a) (hv : Continuous v) :
    Tendsto (fun ε : ℝ => ReaderA.truncHilbert v a ε (f : Plane → ℂ) x) (𝓝[>] 0)
      (𝓝 (smoothPrincipalValue v a f x)) := by
  have hint : ∀ b c : ℝ, IntervalIntegrable (hpv v f x) volume b c :=
    fun b c => (hpv_cont v f x).intervalIntegrable b c
  have hprim : Continuous (fun ε : ℝ => ∫ t in (0 : ℝ)..ε, hpv v f x t) :=
    intervalIntegral.continuous_primitive hint 0
  have hlim : Tendsto (fun ε : ℝ => (∫ t in (0 : ℝ)..a, hpv v f x t) - ∫ t in (0 : ℝ)..ε, hpv v f x t)
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..a, hpv v f x t)) := by
    have := ((continuous_const : Continuous fun _ : ℝ => ∫ t in (0 : ℝ)..a, hpv v f x t).sub hprim).tendsto (0 : ℝ)
    have h0 : ((fun _ : ℝ => ∫ t in (0 : ℝ)..a, hpv v f x t) - fun ε => ∫ t in (0 : ℝ)..ε, hpv v f x t) 0 =
        ∫ t in (0 : ℝ)..a, hpv v f x t := by simp
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [pv_eq]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
  rw [trunc_eq v hv f ε a hε.1 hε.2 x, two_sided_eq v f x ε a hε.1 hε.2,
    intervalIntegral.integral_interval_sub_left (hint 0 a) (hint 0 ε)]

end PV

theorem weak_bound (g : Plane → ℂ) (C : NNReal) (F : ENNReal) (lam : ℝ) (hlam : 0 < lam)
    (h : volume {x | ENNReal.ofReal lam < ‖g x‖ₑ} ≤ (ENNReal.ofReal lam)⁻¹ ^ 2 * ((C : ENNReal) * F) ^ 2) :
    volume {x : Plane | lam < ‖g x‖} ≤ ENNReal.ofReal ((C : ℝ) ^ 2 * (lam ^ 2)⁻¹) * F ^ 2 := by
  have hset : {x : Plane | lam < ‖g x‖} = {x | ENNReal.ofReal lam < ‖g x‖ₑ} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le]
  rw [hset]
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow hlam.le, ENNReal.ofReal_pow (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal, ENNReal.inv_pow]
  ring

theorem closure_A (hF : type_of% @main) : type_of% @ReaderA.reading_liphilbert_thm_1_1_principal_value := by
  obtain ⟨a, ⟨ha0, ha1⟩, C, hC, hS⟩ := hF
  refine ⟨a, C, ha0, ha1, C.2, fun v hvU hv1 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS v hv1 hvU.1
  refine ⟨fun f ε hε hεa => ?_, fun f => ?_⟩
  · have heq : ReaderA.truncHilbert v a ε (f : Plane → ℂ) = twoSidedTruncation v ε a f :=
      funext (trunc_eq v hv1.continuous f ε a hε hεa)
    rw [heq, ENNReal.ofReal_coe_nnreal]
    refine ⟨?_, h1 ε hε hεa f⟩
    obtain ⟨T, -, hT⟩ := h4 ε hε hεa
    exact (Lp.memLp (T (f.toLp 2 volume))).ae_eq (hT f)
  · refine ⟨smoothPrincipalValue v a f, fun x => trunc_tendsto v f x a ha0 hv1.continuous, ?_, ?_, ?_⟩
    · obtain ⟨T, -, hT⟩ := h5
      exact (Lp.memLp (T (f.toLp 2 volume))).ae_eq (hT f)
    · rw [ENNReal.ofReal_coe_nnreal]; exact h2 f
    · intro lam hlam
      exact weak_bound _ C _ lam hlam (h3 f (ENNReal.ofReal lam) (by simpa using hlam) ENNReal.ofReal_ne_top)

/-! ## Reader C -/

theorem C_trunc (v : Plane → Plane) (f : SchwartzMap Plane ℂ) (a ε : ℝ) (hε : 0 < ε) (x : Plane) :
    ReaderC.truncHilbert v a ε f x = ReaderA.truncHilbert v a ε (f : Plane → ℂ) x := by
  unfold ReaderC.truncHilbert ReaderA.truncHilbert
  rw [set_split ε a hε, Set.union_comm]

theorem C_lip (v : Plane → Plane) (h : ∀ x y, ‖v x - v y‖ ≤ ‖x - y‖) : LipschitzWith 1 v :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa [dist_eq_norm] using h x y

theorem closure_C (hF : type_of% @main) : type_of% @ReaderC.reading_O102_thm1_1 := by
  obtain ⟨a, ⟨ha0, ha1⟩, C, hC, hS⟩ := hF
  refine ⟨a, C, ha0, ha1, C.2, fun v hvU hv f ε hε hεa => ?_, fun v hvU hv f => ?_⟩
  · obtain ⟨h1, -⟩ := hS v (C_lip v hv) hvU
    have heq : ReaderC.truncHilbert v a ε f = twoSidedTruncation v ε a f := funext fun x => by
      rw [C_trunc v f a ε hε, trunc_eq v (C_lip v hv).continuous f ε a hε hεa]
    rw [heq, ENNReal.ofReal_coe_nnreal]
    exact h1 ε hε hεa f
  · obtain ⟨-, h2, h3, -, -⟩ := hS v (C_lip v hv) hvU
    have hT : ∀ x, Filter.Tendsto (fun ε : ℝ => ReaderC.truncHilbert v a ε f x) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (smoothPrincipalValue v a f x)) := by
      intro x
      refine (trunc_tendsto v f x a ha0 (C_lip v hv).continuous).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (C_trunc v f a ε hε x).symm
    have hpv : ReaderC.principalValue v a f = smoothPrincipalValue v a f :=
      funext fun x => (hT x).limUnder_eq
    refine ⟨fun x => ⟨_, hT x⟩, ?_, fun lam hlam => ?_⟩
    · rw [hpv, ENNReal.ofReal_coe_nnreal]; exact h2 f
    · rw [hpv]
      exact weak_bound _ C _ lam hlam (h3 f (ENNReal.ofReal lam) (by simpa using hlam) ENNReal.ofReal_ne_top)

/-! ## Reader B (real-valued Schwartz functions) -/

section B
open Filter Topology

/-- A real Schwartz function as a complex one. -/
noncomputable def toC (f : SchwartzMap Plane ℝ) : SchwartzMap Plane ℂ :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f

theorem toC_apply (f : SchwartzMap Plane ℝ) (x : Plane) : toC f x = (f x : ℂ) := rfl

theorem B_trunc (v : Plane → Plane) (f : SchwartzMap Plane ℝ) (a ε : ℝ) (x : Plane) :
    ((ReaderB.truncHilbert v a ε f x : ℝ) : ℂ) = ReaderA.truncHilbert v a ε (toC f : Plane → ℂ) x := by
  unfold ReaderB.truncHilbert ReaderA.truncHilbert
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [toC_apply]
  push_cast
  ring

theorem eLpNorm_toC (g : Plane → ℝ) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x => (g x : ℂ)) 2 volume = eLpNorm g 2 volume :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hg) hg
    (Eventually.of_forall fun x => by simp)

theorem re_meas (g : Plane → ℝ) (h : AEStronglyMeasurable (fun x => (g x : ℂ)) volume) :
    AEStronglyMeasurable g volume := by
  have := Complex.continuous_re.comp_aestronglyMeasurable h
  simpa using this

theorem closure_B (hF : type_of% @main) : type_of% @ReaderB.reading_liphilbert_thm1_1 := by
  obtain ⟨a, ⟨ha0, ha1⟩, C, hC, hS⟩ := hF
  have hfm : ∀ f : SchwartzMap Plane ℝ, AEStronglyMeasurable (f : Plane → ℝ) volume :=
    fun f => f.continuous.aestronglyMeasurable
  have hTr : ReaderB.TruncBound a C := by
    intro v hvU hv1 f ε hε hεa
    obtain ⟨h1, -, -, h4, -⟩ := hS v hv1 hvU
    have heq : (fun x => ((ReaderB.truncHilbert v a ε f x : ℝ) : ℂ)) = twoSidedTruncation v ε a (toC f) :=
      funext fun x => by rw [B_trunc, trunc_eq v hv1.continuous (toC f) ε a hε hεa]
    have hm : AEStronglyMeasurable (fun x => ((ReaderB.truncHilbert v a ε f x : ℝ) : ℂ)) volume := by
      obtain ⟨T, -, hT⟩ := h4 ε hε hεa
      rw [heq]; exact (Lp.aestronglyMeasurable (T ((toC f).toLp 2 volume))).congr (hT (toC f))
    rw [← eLpNorm_toC _ (re_meas _ hm), heq, ENNReal.ofReal_coe_nnreal]
    have := h1 ε hε hεa (toC f)
    rwa [show eLpNorm (toC f : Plane → ℂ) 2 volume = eLpNorm f 2 volume from eLpNorm_toC f (hfm f)] at this
  refine ⟨a, C, ha0, ha1, C.2, hTr, fun v hvU hv1 f => ?_⟩
  obtain ⟨-, h2, h3, -, h5⟩ := hS v hv1 hvU
  set P := smoothPrincipalValue v a (toC f)
  have hPm : AEStronglyMeasurable P volume := by
    obtain ⟨T, -, hT⟩ := h5
    exact (Lp.aestronglyMeasurable (T ((toC f).toLp 2 volume))).congr (hT (toC f))
  have hT : ∀ x, Tendsto (fun ε : ℝ => ((ReaderB.truncHilbert v a ε f x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (P x)) := by
    intro x
    refine (trunc_tendsto v (toC f) x a ha0 hv1.continuous).congr' (Eventually.of_forall fun ε => ?_)
    exact (B_trunc v f a ε x).symm
  have hTre : ∀ x, Tendsto (fun ε : ℝ => ReaderB.truncHilbert v a ε f x) (𝓝[>] 0) (𝓝 (P x).re) := by
    intro x
    exact ((Complex.continuous_re.tendsto (P x)).comp (hT x)).congr fun ε => by simp
  have hreal : ∀ x, P x = ((P x).re : ℂ) := by
    intro x
    exact tendsto_nhds_unique (hT x) ((Complex.continuous_ofReal.tendsto _).comp (hTre x))
  have hnorm : ∀ x, ‖P x‖ = |(P x).re| := by
    intro x; rw [hreal x, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  refine ⟨fun x => (P x).re, hTre, ?_, fun lam hlam => ?_⟩
  · have : eLpNorm (fun x => (P x).re) 2 volume = eLpNorm P 2 volume :=
      eLpNorm_congr_norm_ae (Complex.continuous_re.comp_aestronglyMeasurable hPm) hPm
        (Eventually.of_forall fun x => by rw [hnorm x, Real.norm_eq_abs])
    rw [this, ENNReal.ofReal_coe_nnreal, ← eLpNorm_toC f (hfm f)]
    exact h2 (toC f)
  · have hl0 : ENNReal.ofReal lam ≠ 0 := by simpa using hlam
    have hw := h3 (toC f) (ENNReal.ofReal lam) hl0 ENNReal.ofReal_ne_top
    have hset : {x : Plane | lam < |(P x).re|} = {x | ENNReal.ofReal lam < ‖P x‖ₑ} := by
      ext x
      simp only [Set.mem_setOf_eq]
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le, hnorm x]
    rw [hset, ENNReal.ofReal_coe_nnreal, ← eLpNorm_toC f (hfm f)]
    calc ENNReal.ofReal lam ^ 2 * volume {x | ENNReal.ofReal lam < ‖P x‖ₑ}
        ≤ ENNReal.ofReal lam ^ 2 * ((ENNReal.ofReal lam)⁻¹ ^ 2 * ((C : ENNReal) *
            eLpNorm (toC f : Plane → ℂ) 2 volume) ^ 2) := by gcongr
      _ = (C : ENNReal) ^ 2 * eLpNorm (toC f : Plane → ℂ) 2 volume ^ 2 := by
        rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hl0 ENNReal.ofReal_ne_top, one_pow, one_mul,
          mul_pow]

end B

end TargetO.LipHilbert

#print axioms TargetO.LipHilbert.closure_A_truncated
#print axioms TargetO.LipHilbert.closure_A
#print axioms TargetO.LipHilbert.closure_C
#print axioms TargetO.LipHilbert.closure_B
