import Readings.trihilbert

/-! # Target O, family O90: the joint principal value exists everywhere for nice inputs (run 2026-12-12T0228Z)

Step (b) of the plan in `runs/2026-12-12T0228Z/adjudication/O90.md` (Note 1), as a reusable module. For
`F, G : ℝ × ℝ → ℂ` of class `C¹` with compact support and every point `q = (x,y)`, reader A's hard truncation
`ReaderA.Btrunc ε R F G q = ∫_{ε<|t|<R} F(x+t,y) G(x,y+t) dt/t` converges along `𝓝[>] 0 ×ˢ atTop`
(`pv_dense`), and it is bounded uniformly in `ε > 0`, `R` and `q` (`btrunc_uniform_bound`). Readers B and C
(`ReaderB.Btrunc`, `ReaderC.B`, whose integrand is written with `t⁻¹`) are the same function
(`readerB_Btrunc_eq`, `readerC_B_eq`), so the statements transfer (`pv_dense_B`, `pv_dense_C`, and the bounds).

Proof (odd-kernel cancellation): with `φ(t) = F(x+t,y) G(x,y+t)`, the truncation region is symmetric, so for
`ε > 0`, `∫_{ε<|t|<R} φ(t)/t dt = ∫_{ε<|t|<R} k(t) dt` with `k(t) = (φ(t) − φ(−t))/(2t)` (`integral_annulus_eq`).
If `‖φ(t) − φ(−t)‖ ≤ M|t|` and `φ` vanishes off `[a,b]`, then `‖k‖ ≤ M/2` and `k` vanishes off
`[a,b] ∪ [−b,−a]`, so dominated convergence along the countably generated filter gives the limit `∫ k`
(`pv_core`), and `‖∫_{ε<|t|<R} φ(t)/t dt‖ ≤ M(b − a)` (`bound_core`). For `C¹` compactly supported `F, G`,
`M = 2(L_F‖G‖_∞ + ‖F‖_∞ L_G)` (Lipschitz constants) and `[a,b] = [−r−x, r−x]` with `supp F ⊆ B̄(0,r)`; both are
independent of `q`, and `b − a = 2r`. The one-variable statement for `C¹` compactly supported `φ` is
`pv_one_var`. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace TargetO.TriHilbertPVDense

/-- The odd quotient `k(t) = (φ(t) − φ(−t)) / (2t)` (equal to `0` at `t = 0`). -/
noncomputable def oddQuot (φ : ℝ → ℂ) (t : ℝ) : ℂ := (φ t - φ (-t)) / (2 * (t : ℂ))

lemma measurableSet_annulus (ε R : ℝ) : MeasurableSet (ReaderA.annulus ε R) := by
  have : IsOpen ({t : ℝ | ε < |t|} ∩ {t : ℝ | |t| < R}) :=
    (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
  exact this.measurableSet

lemma neg_mem_annulus (ε R t : ℝ) : -t ∈ ReaderA.annulus ε R ↔ t ∈ ReaderA.annulus ε R := by
  simp [ReaderA.annulus, abs_neg]

/-- Integrals over a symmetric set are invariant under `t ↦ -t`. -/
lemma setIntegral_comp_neg_annulus (f : ℝ → ℂ) (ε R : ℝ) :
    ∫ t in ReaderA.annulus ε R, f (-t) = ∫ t in ReaderA.annulus ε R, f t := by
  have hAm := measurableSet_annulus ε R
  rw [← integral_indicator hAm, ← integral_indicator hAm]
  have : ((ReaderA.annulus ε R).indicator fun t => f (-t)) =
      fun t => (ReaderA.annulus ε R).indicator f (-t) := by
    ext t
    by_cases h : t ∈ ReaderA.annulus ε R
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((neg_mem_annulus ε R t).mpr h)]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun h' => h ((neg_mem_annulus ε R t).mp h'))]
  rw [this, integral_neg_eq_self]

lemma integrableOn_div_annulus {φ : ℝ → ℂ} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    IntegrableOn (fun t : ℝ => φ t / (t : ℂ)) (ReaderA.annulus ε R) := by
  have hK : IsCompact {t : ℝ | ε ≤ |t| ∧ |t| ≤ R} := by
    apply (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
    · intro t ht
      exact abs_le.mp ht.2
  have hc : ContinuousOn (fun t : ℝ => φ t / (t : ℂ)) {t : ℝ | ε ≤ |t| ∧ |t| ≤ R} := by
    apply ContinuousOn.div hφ.continuousOn Complex.continuous_ofReal.continuousOn
    intro t ht h0
    have : t = 0 := by exact_mod_cast h0
    rw [this] at ht
    have h1 : ε ≤ |(0 : ℝ)| := ht.1
    rw [abs_zero] at h1
    linarith
  exact (hc.integrableOn_compact hK).mono_set (fun t ht => ⟨ht.1.le, ht.2.le⟩)

/-- Odd-kernel cancellation: on the symmetric annulus, `φ(t)/t` may be replaced by `(φ(t) − φ(−t))/(2t)`. -/
lemma integral_annulus_eq {φ : ℝ → ℂ} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∫ t in ReaderA.annulus ε R, φ t / (t : ℂ) =
      ∫ t, (ReaderA.annulus ε R).indicator (oddQuot φ) t := by
  rw [integral_indicator (measurableSet_annulus ε R)]
  have hint := integrableOn_div_annulus hφ hε R
  have hint' : IntegrableOn (fun t : ℝ => φ (-t) / (t : ℂ)) (ReaderA.annulus ε R) :=
    integrableOn_div_annulus (φ := fun t => φ (-t)) (hφ.comp continuous_neg) hε R
  have hneg : ∫ t in ReaderA.annulus ε R, φ t / (t : ℂ) =
      -∫ t in ReaderA.annulus ε R, φ (-t) / (t : ℂ) := by
    rw [← setIntegral_comp_neg_annulus (fun t => φ t / (t : ℂ)), ← integral_neg]
    congr 1
    ext t
    push_cast
    rw [div_neg]
  calc ∫ t in ReaderA.annulus ε R, φ t / (t : ℂ)
      = ((∫ t in ReaderA.annulus ε R, φ t / (t : ℂ)) -
          ∫ t in ReaderA.annulus ε R, φ (-t) / (t : ℂ)) / 2 := by
        rw [hneg]; ring
    _ = ∫ t in ReaderA.annulus ε R, (φ t / (t : ℂ) - φ (-t) / (t : ℂ)) / 2 := by
        rw [integral_div, integral_sub hint hint']
    _ = ∫ t in ReaderA.annulus ε R, oddQuot φ t := by
        congr 1
        ext t
        simp only [oddQuot]
        ring

lemma norm_oddQuot_le {φ : ℝ → ℂ} {M : ℝ} (hM : ∀ t, ‖φ t - φ (-t)‖ ≤ M * |t|) (t : ℝ) :
    ‖oddQuot φ t‖ ≤ M / 2 := by
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM 1)
    simpa using this
  rcases eq_or_ne t 0 with rfl | ht
  · simp [oddQuot]; linarith
  · have hpos : 0 < 2 * |t| := by positivity
    rw [oddQuot, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two, div_le_iff₀ hpos]
    calc ‖φ t - φ (-t)‖ ≤ M * |t| := hM t
      _ = M / 2 * (2 * |t|) := by ring

/-- The dominating function: `M/2` on `[a,b] ∪ [−b,−a]`. -/
noncomputable def domFn (M a b : ℝ) (t : ℝ) : ℝ :=
  (Icc a b).indicator (fun _ => M / 2) t + (Icc (-b) (-a)).indicator (fun _ => M / 2) t

lemma domFn_integrable (M a b : ℝ) : Integrable (domFn M a b) := by
  unfold domFn
  exact (continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc).add
    (continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc)

lemma integral_domFn {M a b : ℝ} (hab : a ≤ b) : ∫ t, domFn M a b t = M * (b - a) := by
  unfold domFn
  rw [integral_add (continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc)
    (continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le hab,
    Real.volume_real_Icc_of_le (by linarith)]
  simp only [smul_eq_mul]
  ring

lemma norm_indicator_oddQuot_le {φ : ℝ → ℂ} {M a b : ℝ} (hM : ∀ t, ‖φ t - φ (-t)‖ ≤ M * |t|)
    (hK : ∀ t, t ∉ Icc a b → φ t = 0) (A : Set ℝ) (t : ℝ) :
    ‖A.indicator (oddQuot φ) t‖ ≤ domFn M a b t := by
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM 1)
    simpa using this
  have h1 : ‖A.indicator (oddQuot φ) t‖ ≤ ‖oddQuot φ t‖ := norm_indicator_le_norm_self _ _
  have hnn1 : 0 ≤ (Icc a b).indicator (fun _ => M / 2) t :=
    Set.indicator_nonneg (fun _ _ => by linarith) t
  have hnn2 : 0 ≤ (Icc (-b) (-a)).indicator (fun _ => M / 2) t :=
    Set.indicator_nonneg (fun _ _ => by linarith) t
  unfold domFn
  by_cases ht1 : t ∈ Icc a b
  · rw [Set.indicator_of_mem ht1]
    linarith [norm_oddQuot_le hM t]
  by_cases ht2 : t ∈ Icc (-b) (-a)
  · rw [Set.indicator_of_mem ht2]
    linarith [norm_oddQuot_le hM t]
  have hnt : -t ∉ Icc a b := by
    intro h
    apply ht2
    simp only [Set.mem_Icc] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h0 : oddQuot φ t = 0 := by simp [oddQuot, hK t ht1, hK (-t) hnt]
  rw [h0, norm_zero] at h1
  linarith

/-- Core one-variable principal value: if `‖φ(t) − φ(−t)‖ ≤ M|t|` and `φ` vanishes off `[a,b]`, then
`∫_{ε<|t|<R} φ(t)/t dt` converges jointly as `ε ↓ 0`, `R ↑ ∞`. -/
theorem pv_core {φ : ℝ → ℂ} (hφ : Continuous φ) {M a b : ℝ}
    (hM : ∀ t, ‖φ t - φ (-t)‖ ≤ M * |t|) (hK : ∀ t, t ∉ Icc a b → φ t = 0) :
    Tendsto (fun e : ℝ × ℝ => ∫ t in ReaderA.annulus e.1 e.2, φ t / (t : ℂ))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (∫ t, oddQuot φ t)) := by
  have hpos : ∀ᶠ e : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, 0 < e.1 :=
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).prod_inl _
  have hmeas : Measurable (oddQuot φ) := by
    unfold oddQuot
    exact (hφ.measurable.sub (hφ.measurable.comp measurable_neg)).div
      (measurable_const.mul Complex.measurable_ofReal)
  have hlim : Tendsto (fun e : ℝ × ℝ => ∫ t, (ReaderA.annulus e.1 e.2).indicator (oddQuot φ) t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (∫ t, oddQuot φ t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (domFn M a b) ?_ ?_
      (domFn_integrable M a b) ?_
    · exact Eventually.of_forall fun e =>
        (hmeas.indicator (measurableSet_annulus e.1 e.2)).aestronglyMeasurable
    · exact Eventually.of_forall fun e =>
        Eventually.of_forall fun t => norm_indicator_oddQuot_le hM hK _ t
    · refine Eventually.of_forall fun t => ?_
      apply tendsto_const_nhds.congr'
      rcases eq_or_ne t 0 with rfl | ht
      · filter_upwards [hpos] with e he
        rw [Set.indicator_of_notMem]
        · simp [oddQuot]
        · intro h
          have h1 : e.1 < |(0 : ℝ)| := h.1
          rw [abs_zero] at h1
          linarith
      · have h1 : ∀ᶠ e : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, e.1 < |t| :=
          ((eventually_lt_nhds (abs_pos.mpr ht)).filter_mono nhdsWithin_le_nhds).prod_inl _
        have h2 : ∀ᶠ e : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, |t| < e.2 :=
          (eventually_gt_atTop |t|).prod_inr _
        filter_upwards [h1, h2] with e he1 he2
        rw [Set.indicator_of_mem (show t ∈ ReaderA.annulus e.1 e.2 from ⟨he1, he2⟩)]
  refine hlim.congr' ?_
  filter_upwards [hpos] with e he
  exact (integral_annulus_eq hφ he e.2).symm

/-- Core uniform bound: under the hypotheses of `pv_core` (with `a ≤ b`), every truncation with `ε > 0` is
bounded by `M (b − a)`. -/
theorem bound_core {φ : ℝ → ℂ} (hφ : Continuous φ) {M a b : ℝ} (hab : a ≤ b)
    (hM : ∀ t, ‖φ t - φ (-t)‖ ≤ M * |t|) (hK : ∀ t, t ∉ Icc a b → φ t = 0)
    {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ‖∫ t in ReaderA.annulus ε R, φ t / (t : ℂ)‖ ≤ M * (b - a) := by
  rw [integral_annulus_eq hφ hε R, ← integral_domFn (M := M) hab]
  exact norm_integral_le_of_norm_le (domFn_integrable M a b)
    (Eventually.of_forall fun t => norm_indicator_oddQuot_le hM hK _ t)

/-- The one-variable statement: for `φ : ℝ → ℂ` of class `C¹` with compact support,
`∫_{ε<|t|<R} φ(t)/t dt` converges jointly along `𝓝[>] 0 ×ˢ atTop`. -/
theorem pv_one_var (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∃ L : ℂ, Tendsto (fun e : ℝ × ℝ => ∫ t in ReaderA.annulus e.1 e.2, φ t / (t : ℂ))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 L) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ one_ne_zero
  obtain ⟨S, hS⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨_, pv_core (M := 2 * C) (a := -S) (b := S) hφ.continuous ?_ ?_⟩
  · intro t
    rw [← dist_eq_norm]
    calc dist (φ t) (φ (-t)) ≤ C * dist t (-t) := hC.dist_le_mul t (-t)
      _ = 2 * C * |t| := by
        rw [Real.dist_eq, sub_neg_eq_add, ← two_mul, abs_mul, abs_two]; ring
  · intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    apply ht
    have := hS hmem
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at this
    exact this

/-! ## Specialization to the readers' truncations -/

section Bilinear

variable {F G : ℝ × ℝ → ℂ}

lemma dist_shift_fst_le (x y t : ℝ) : dist ((x + t, y) : ℝ × ℝ) (x + -t, y) ≤ 2 * |t| := by
  rw [Prod.dist_eq]
  apply max_le
  · rw [Real.dist_eq]
    have : x + t - (x + -t) = 2 * t := by ring
    rw [this, abs_mul, abs_two]
  · simp only [dist_self]; positivity

lemma dist_shift_snd_le (x y t : ℝ) : dist ((x, y + t) : ℝ × ℝ) (x, y + -t) ≤ 2 * |t| := by
  rw [Prod.dist_eq]
  apply max_le
  · simp only [dist_self]; positivity
  · rw [Real.dist_eq]
    have : y + t - (y + -t) = 2 * t := by ring
    rw [this, abs_mul, abs_two]

/-- The data used for the bilinear integrand: Lipschitz constants, sup bounds, a support radius. -/
lemma bilin_data (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) :
    ∃ M r : ℝ, 0 ≤ r ∧ ∀ q : ℝ × ℝ,
      (∀ t, ‖F (q.1 + t, q.2) * G (q.1, q.2 + t) - F (q.1 + -t, q.2) * G (q.1, q.2 + -t)‖ ≤
        M * |t|) ∧
      (∀ t, t ∉ Icc (-r - q.1) (r - q.1) → F (q.1 + t, q.2) * G (q.1, q.2 + t) = 0) := by
  obtain ⟨LF, hLF⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hFc hF one_ne_zero
  obtain ⟨LG, hLG⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hGc hG one_ne_zero
  obtain ⟨BF, hBF⟩ := hF.continuous.bounded_above_of_compact_support hFc
  obtain ⟨BG, hBG⟩ := hG.continuous.bounded_above_of_compact_support hGc
  obtain ⟨r₀, hr₀⟩ := hFc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hBF0 : 0 ≤ BF := (norm_nonneg _).trans (hBF 0)
  have hBG0 : 0 ≤ BG := (norm_nonneg _).trans (hBG 0)
  refine ⟨2 * ((LF : ℝ) * BG + BF * LG), max r₀ 0, le_max_right _ _, fun q => ⟨?_, ?_⟩⟩
  · intro t
    set u : ℝ × ℝ := (q.1 + t, q.2)
    set u' : ℝ × ℝ := (q.1 + -t, q.2)
    set v : ℝ × ℝ := (q.1, q.2 + t)
    set v' : ℝ × ℝ := (q.1, q.2 + -t)
    have e : F u * G v - F u' * G v' = (F u - F u') * G v + F u' * (G v - G v') := by ring
    have hu : ‖F u - F u'‖ ≤ LF * (2 * |t|) := by
      rw [← dist_eq_norm]
      exact (hLF.dist_le_mul u u').trans
        (mul_le_mul_of_nonneg_left (dist_shift_fst_le q.1 q.2 t) LF.coe_nonneg)
    have hv : ‖G v - G v'‖ ≤ LG * (2 * |t|) := by
      rw [← dist_eq_norm]
      exact (hLG.dist_le_mul v v').trans
        (mul_le_mul_of_nonneg_left (dist_shift_snd_le q.1 q.2 t) LG.coe_nonneg)
    rw [e]
    calc ‖(F u - F u') * G v + F u' * (G v - G v')‖
        ≤ ‖F u - F u'‖ * ‖G v‖ + ‖F u'‖ * ‖G v - G v'‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (LF * (2 * |t|)) * BG + BF * (LG * (2 * |t|)) := by
          gcongr
          · exact hBG v
          · exact hBF u'
      _ = 2 * ((LF : ℝ) * BG + BF * LG) * |t| := by ring
  · intro t ht
    have hF0 : F (q.1 + t, q.2) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      apply ht
      have h1 := hr₀ hmem
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 : |q.1 + t| ≤ max r₀ 0 :=
        ((norm_fst_le ((q.1 + t, q.2) : ℝ × ℝ)).trans h1).trans (le_max_left _ _)
      have h3 := abs_le.mp h2
      simp only [Set.mem_Icc]
      constructor <;> linarith [h3.1, h3.2]
    rw [hF0, zero_mul]

/-- **Step (b), reader A**: for `C¹` compactly supported `F, G`, the joint principal value of the truncations
exists at every point. -/
theorem pv_dense (F G : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (q : ℝ × ℝ) :
    ∃ L : ℂ, Tendsto (fun e : ℝ × ℝ => ReaderA.Btrunc e.1 e.2 F G q)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 L) := by
  obtain ⟨M, r, -, h⟩ := bilin_data hF hFc hG hGc
  have hφ : Continuous fun t : ℝ => F (q.1 + t, q.2) * G (q.1, q.2 + t) := by
    have hF' := hF.continuous
    have hG' := hG.continuous
    fun_prop
  exact ⟨_, pv_core hφ (h q).1 (h q).2⟩

/-- **Uniform bound, reader A**: for `C¹` compactly supported `F, G`, `|B_{ε,R}(F,G)(q)| ≤ K` for all
`ε > 0`, all `R` and all `q`. -/
theorem btrunc_uniform_bound (F G : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    ∃ K : ℝ, ∀ ε R : ℝ, 0 < ε → ∀ q : ℝ × ℝ, ‖ReaderA.Btrunc ε R F G q‖ ≤ K := by
  obtain ⟨M, r, hr, h⟩ := bilin_data hF hFc hG hGc
  refine ⟨M * (2 * r), fun ε R hε q => ?_⟩
  have hφ : Continuous fun t : ℝ => F (q.1 + t, q.2) * G (q.1, q.2 + t) := by
    have hF' := hF.continuous
    have hG' := hG.continuous
    fun_prop
  have := bound_core hφ (by linarith) (h q).1 (h q).2 hε R
  have e : r - q.1 - (-r - q.1) = 2 * r := by ring
  rw [e] at this
  exact this

/-- Reader B's truncation is reader A's. -/
theorem readerB_Btrunc_eq (ε R : ℝ) (F G : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    ReaderB.Btrunc ε R F G z = ReaderA.Btrunc ε R F G z := rfl

/-- Reader C's truncation (integrand written with `t⁻¹`) is reader A's. -/
theorem readerC_B_eq (ε R : ℝ) (F G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ReaderC.B ε R F G p = ReaderA.Btrunc ε R F G p := by
  unfold ReaderC.B ReaderA.Btrunc ReaderA.bilinIntegrand
  congr 1
  ext t
  simp [div_eq_mul_inv]

theorem pv_dense_B (F G : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (z : ℝ × ℝ) :
    ∃ L : ℂ, Tendsto (fun e : ℝ × ℝ => ReaderB.Btrunc e.1 e.2 F G z)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 L) :=
  pv_dense F G hF hFc hG hGc z

theorem pv_dense_C (F G : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (p : ℝ × ℝ) :
    ∃ L : ℂ, Tendsto (fun e : ℝ × ℝ => ReaderC.B e.1 e.2 F G p)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 L) := by
  simp only [readerC_B_eq]
  exact pv_dense F G hF hFc hG hGc p

theorem btrunc_uniform_bound_B (F G : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    ∃ K : ℝ, ∀ ε R : ℝ, 0 < ε → ∀ z : ℝ × ℝ, ‖ReaderB.Btrunc ε R F G z‖ ≤ K :=
  btrunc_uniform_bound F G hF hFc hG hGc

theorem btrunc_uniform_bound_C (F G : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    ∃ K : ℝ, ∀ ε R : ℝ, 0 < ε → ∀ p : ℝ × ℝ, ‖ReaderC.B ε R F G p‖ ≤ K := by
  simp only [readerC_B_eq]
  exact btrunc_uniform_bound F G hF hFc hG hGc

end Bilinear

end TargetO.TriHilbertPVDense

#print axioms TargetO.TriHilbertPVDense.pv_one_var
#print axioms TargetO.TriHilbertPVDense.pv_dense
#print axioms TargetO.TriHilbertPVDense.btrunc_uniform_bound
#print axioms TargetO.TriHilbertPVDense.pv_dense_B
#print axioms TargetO.TriHilbertPVDense.pv_dense_C
#print axioms TargetO.TriHilbertPVDense.btrunc_uniform_bound_B
#print axioms TargetO.TriHilbertPVDense.btrunc_uniform_bound_C
