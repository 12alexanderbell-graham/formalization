import Closure.LipHilbert
set_option autoImplicit false

/-! # Target O, family O102: helper lemmas for the scaled form of Theorem 1.1 (run 2026-12-10T1028Z)

The manuscript's scaling argument. For a unit field `v` with Lipschitz constant `L > 0` put `w X = v (L⁻¹ • X)`
(1-Lipschitz) and `g X = f (L⁻¹ • X)` (a Schwartz function, `scaleS`). Substituting `t = s / L` gives
`H^ε_{v,a/L} f (x) = H^{Lε}_{w,a} g (L • x)` (`A_trunc_scale`, reader B's real version `B_trunc_scale`), and in the
plane `‖h (r • ·)‖₂ = r⁻¹ ‖h‖₂` (`eLpNorm_comp_smul`, any `h`, through `Measure.map_addHaar_smul`), so
`‖g‖₂ = L ‖f‖₂` and both sides of the truncation bound scale by `L`: the constant is unchanged. The principal value
scales the same way (it is the limit of truncations, `ε ↦ L ε` maps `𝓝[>] 0` to itself) and level sets scale by
`L⁻²` (`volume_preimage_smul`). `A_scaled` packages reader A's two displays at outer length `a / L` from the
frozen conclusion `ShortHilbertConclusion a C` applied to `w` and `g`. Lemmas of `Closure.LipHilbert` reused:
`trunc_eq` (reader A's set integral = frozen two-sided truncation), `trunc_tendsto`, `weak_bound`, `B_trunc`,
`toC_apply`. -/

open MeasureTheory Set Filter Topology OAI.LipschitzHilbert
open scoped ENNReal NNReal

namespace TargetO.LipHilbertScale

theorem finrank_plane : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

theorem aesm_comp_smul {E : Type*} [NormedAddCommGroup E] {g : Plane → E} {r : ℝ} (hr : r ≠ 0)
    (hg : AEStronglyMeasurable g volume) : AEStronglyMeasurable (fun x => g (r • x)) volume :=
  hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hr)

theorem eLpNorm_comp_smul {E : Type*} [NormedAddCommGroup E] (g : Plane → E) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x => g (r • x)) 2 volume = ENNReal.ofReal r⁻¹ * eLpNorm g 2 volume := by
  by_cases hg : AEStronglyMeasurable g volume
  · have hmap := Measure.map_addHaar_smul (volume : Measure Plane) hr.ne'
    have hc : ENNReal.ofReal |(r ^ Module.finrank ℝ Plane)⁻¹| ≠ 0 := by
      rw [finrank_plane]; simp [hr.ne']
    have h1 : eLpNorm g 2 (Measure.map (r • ·) volume) = eLpNorm (fun x => g (r • x)) 2 volume :=
      eLpNorm_map_measure (by rw [hmap]; exact hg.smul_measure _) (measurable_const_smul r).aemeasurable
    rw [← h1, hmap, eLpNorm_smul_measure_of_ne_zero hc, finrank_plane, smul_eq_mul]
    congr 1
    rw [abs_of_pos (by positivity), show ((1 : ℝ≥0∞) / 2).toReal = (1 / 2 : ℝ) by simp, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq hr.le]
  · have hg' : ¬ AEStronglyMeasurable (fun x => g (r • x)) volume := by
      intro h
      apply hg
      have := aesm_comp_smul (r := r⁻¹) (inv_ne_zero hr.ne') h
      simpa [smul_smul, inv_mul_cancel₀ hr.ne', mul_inv_cancel₀ hr.ne'] using this
    rw [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable hg',
      ENNReal.mul_top (by simp [hr])]

theorem memLp_comp_smul {E : Type*} [NormedAddCommGroup E] {g : Plane → E} {r : ℝ} (hr : 0 < r)
    (hg : MemLp g 2 volume) : MemLp (fun x => g (r • x)) 2 volume := by
  rw [memLp_iff, eLpNorm_comp_smul g hr]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg

theorem volume_preimage_smul {r : ℝ} (hr : 0 < r) (s : Set Plane) :
    volume ((r • ·) ⁻¹' s) = ENNReal.ofReal ((r ^ 2)⁻¹) * volume s := by
  rw [Measure.addHaar_preimage_smul volume hr.ne', finrank_plane, abs_of_pos (by positivity)]

/-- Scaling of a Schwartz function: `X ↦ f (s • X)`. -/
noncomputable def scaleS {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : ℝ) (hs : s ≠ 0)
    (f : SchwartzMap Plane F) : SchwartzMap Plane F :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs)) f

theorem scaleS_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : ℝ) (hs : s ≠ 0)
    (f : SchwartzMap Plane F) (X : Plane) : scaleS s hs f X = f (s • X) := rfl


theorem scale_field_lip (v : Plane → Plane) {L : ℝ} (hL : 0 < L) (hLip : LipschitzWith (Real.toNNReal L) v) :
    LipschitzWith 1 (fun X => v (L⁻¹ • X)) := by
  have := hLip.comp (lipschitzWith_smul (L⁻¹ : ℝ) : LipschitzWith ‖L⁻¹‖₊ (fun X : Plane => L⁻¹ • X))
  convert this using 1
  ext
  simp [Real.coe_toNNReal _ hL.le, abs_of_pos hL, hL.ne']
  rfl

theorem mem_scale_iff {L : ℝ} (hL : 0 < L) (a ε t : ℝ) :
    (L * ε < |L * t| ∧ |L * t| < a) ↔ (ε < |t| ∧ |t| < a / L) := by
  rw [abs_mul, abs_of_pos hL, mul_lt_mul_iff_right₀ hL, lt_div_iff₀' hL]

theorem A_trunc_scale (v w : Plane → Plane) (f g : Plane → ℂ) {L : ℝ} (hL : 0 < L)
    (hw : ∀ X, w X = v (L⁻¹ • X)) (hg : ∀ X, g X = f (L⁻¹ • X)) (a ε : ℝ) (x : Plane) :
    ReaderA.truncHilbert v (a / L) ε f x = ReaderA.truncHilbert w a (L * ε) g (L • x) := by
  unfold ReaderA.truncHilbert
  set S := {t : ℝ | ε < |t| ∧ |t| < a / L}
  set S' := {s : ℝ | L * ε < |s| ∧ |s| < a}
  set φ : ℝ → ℂ := fun s => g (L • x - s • w (L • x)) / (s : ℂ)
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  have hS' : MeasurableSet S' :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  rw [← integral_indicator hS, ← integral_indicator hS']
  have hpt : ∀ t : ℝ, S.indicator (fun t => f (x - t • v x) / (t : ℂ)) t = L • S'.indicator φ (L * t) := by
    intro t
    by_cases ht : t ∈ S
    · have ht' : L * t ∈ S' := (mem_scale_iff hL a ε t).2 ht
      rw [indicator_of_mem ht, indicator_of_mem ht']
      simp only [φ, hg, hw]
      have harg : L⁻¹ • (L • x - (L * t) • v (L⁻¹ • L • x)) = x - t • v x := by
        rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul, smul_sub, smul_smul, smul_smul, ← mul_assoc,
          inv_mul_cancel₀ hL.ne', one_mul, one_smul]
      rw [harg, Complex.real_smul]
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      push_cast
      by_cases ht0 : (t : ℂ) = 0
      · simp [ht0]
      · field_simp
    · have ht' : L * t ∉ S' := fun h => ht ((mem_scale_iff hL a ε t).1 h)
      rw [indicator_of_notMem ht, indicator_of_notMem ht', smul_zero]
  rw [funext hpt, integral_smul, Measure.integral_comp_mul_left, smul_smul, abs_of_pos (inv_pos.2 hL),
    mul_inv_cancel₀ hL.ne', one_smul]


theorem eLpNorm_scaleS {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ} (hL : 0 < L)
    (f : SchwartzMap Plane F) :
    eLpNorm (scaleS L⁻¹ (inv_ne_zero hL.ne') f : Plane → F) 2 volume =
      ENNReal.ofReal L * eLpNorm (f : Plane → F) 2 volume := by
  have : (scaleS L⁻¹ (inv_ne_zero hL.ne') f : Plane → F) = fun X => f (L⁻¹ • X) :=
    funext (scaleS_apply _ _ f)
  rw [this, eLpNorm_comp_smul _ (inv_pos.2 hL), inv_inv]

theorem ofReal_inv_cancel {L : ℝ} (hL : 0 < L) : ENNReal.ofReal L⁻¹ * ENNReal.ofReal L = 1 := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hL.le), inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one]

theorem tendsto_mul_nhdsGT {L : ℝ} (hL : 0 < L) : Tendsto (fun ε : ℝ => L * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := (continuous_const_mul L).tendsto (0 : ℝ)
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε using mul_pos hL hε

/-- Reader B's truncation (real Schwartz functions) scales like reader A's (through the complex inclusion). -/
theorem B_trunc_scale (v w : Plane → Plane) (f g : SchwartzMap Plane ℝ) {L : ℝ} (hL : 0 < L)
    (hw : ∀ X, w X = v (L⁻¹ • X)) (hg : ∀ X, g X = f (L⁻¹ • X)) (a ε : ℝ) (x : Plane) :
    ReaderB.truncHilbert v (a / L) ε f x = ReaderB.truncHilbert w a (L * ε) g (L • x) := by
  apply Complex.ofReal_injective
  rw [TargetO.LipHilbert.B_trunc, TargetO.LipHilbert.B_trunc]
  exact A_trunc_scale v w _ _ hL hw (fun X => by simp only [TargetO.LipHilbert.toC_apply, hg]) a ε x

/-- `Lip(v) = L > 0` gives `Lip(v (L⁻¹ • ·)) = 1` (reader B's `IsLipConst`, least `NNReal` constant). -/
theorem B_isLipConst_scaled (v vt : Plane → Plane) (L : ℝ≥0) (hL : ReaderB.IsLipConst v L) (hpos : 0 < L)
    (hvt : ∀ X, vt X = v ((L : ℝ)⁻¹ • X)) : ReaderB.IsLipConst vt 1 := by
  have hL' : (0 : ℝ) < L := hpos
  have e : vt = fun X => v ((L : ℝ)⁻¹ • X) := funext hvt
  constructor
  · have h1 : LipschitzWith (Real.toNNReal (L : ℝ)) v := by rw [Real.toNNReal_coe]; exact hL.1
    rw [Set.mem_ofPred_eq, e]
    exact scale_field_lip v hL' h1
  · intro K hK
    have hv : LipschitzWith (K * ‖(L : ℝ)‖₊) v := by
      have := hK.comp (lipschitzWith_smul (L : ℝ) : LipschitzWith ‖(L : ℝ)‖₊ (fun X : Plane => (L : ℝ) • X))
      convert this using 1
      funext X
      simp [Function.comp, hvt, smul_smul, inv_mul_cancel₀ hL'.ne']
    have h1 : L ≤ K * ‖(L : ℝ)‖₊ := hL.2 hv
    have hn : ‖(L : ℝ)‖₊ = L := by ext; simp
    rw [hn] at h1
    exact le_of_mul_le_mul_right (by simpa using h1) hpos

/-- Reader A's two displays at outer length `a / L` for a unit field with Lipschitz constant `L > 0`, from the
frozen conclusion at outer length `a`. -/
theorem A_scaled (a : ℝ) (ha : 0 < a) (C : ℝ≥0) (hS : ShortHilbertConclusion a C) (v : Plane → Plane)
    (hvU : ∀ x, ‖v x‖ = 1) {L : ℝ} (hL : 0 < L) (hLip : LipschitzWith (Real.toNNReal L) v) :
    ReaderA.TruncBoundAt v (a / L) C ∧ ReaderA.PVBoundAt v (a / L) C := by
  set w : Plane → Plane := fun X => v (L⁻¹ • X) with hw
  have hw1 : LipschitzWith 1 w := scale_field_lip v hL hLip
  have hwU : ∀ x, ‖w x‖ = 1 := fun x => hvU _
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS w hw1 hwU
  have hLne : L⁻¹ ≠ 0 := inv_ne_zero hL.ne'
  have hcancel : ∀ N : ℝ≥0∞, ENNReal.ofReal L⁻¹ * ((C : ℝ≥0∞) * (ENNReal.ofReal L * N)) = (C : ℝ≥0∞) * N := by
    intro N
    calc ENNReal.ofReal L⁻¹ * ((C : ℝ≥0∞) * (ENNReal.ofReal L * N))
        = (C : ℝ≥0∞) * N * (ENNReal.ofReal L⁻¹ * ENNReal.ofReal L) := by ring
      _ = (C : ℝ≥0∞) * N := by rw [ofReal_inv_cancel hL, mul_one]
  refine ⟨fun f ε hε hεa => ?_, fun f => ?_⟩
  · set g := scaleS L⁻¹ hLne f
    have hLε : L * ε < a := by rwa [lt_div_iff₀' hL] at hεa
    have hLε0 : 0 < L * ε := mul_pos hL hε
    have heq : ReaderA.truncHilbert v (a / L) ε (f : Plane → ℂ) =
        fun x => twoSidedTruncation w (L * ε) a g (L • x) := by
      funext x
      rw [A_trunc_scale v w f g hL (fun X => rfl) (fun X => scaleS_apply _ _ f X) a ε x,
        TargetO.LipHilbert.trunc_eq w hw1.continuous g (L * ε) a hLε0 hLε]
    rw [heq, ENNReal.ofReal_coe_nnreal]
    obtain ⟨T, -, hT⟩ := h4 (L * ε) hLε0 hLε
    have hmem : MemLp (twoSidedTruncation w (L * ε) a g) 2 volume :=
      (Lp.memLp (T (g.toLp 2 volume))).ae_eq (hT g)
    refine ⟨memLp_comp_smul hL hmem, ?_⟩
    rw [eLpNorm_comp_smul _ hL]
    calc ENNReal.ofReal L⁻¹ * eLpNorm (twoSidedTruncation w (L * ε) a g) 2 volume
        ≤ ENNReal.ofReal L⁻¹ * ((C : ℝ≥0∞) * eLpNorm (g : Plane → ℂ) 2 volume) := by
          gcongr; exact h1 _ hLε0 hLε g
      _ = _ := by rw [eLpNorm_scaleS hL f, hcancel]
  · set g := scaleS L⁻¹ hLne f
    set P := smoothPrincipalValue w a g
    have hT : ∀ x, Tendsto (fun ε => ReaderA.truncHilbert v (a / L) ε (f : Plane → ℂ) x) (𝓝[>] 0)
        (𝓝 (P (L • x))) := by
      intro x
      have := (TargetO.LipHilbert.trunc_tendsto w g (L • x) a ha hw1.continuous).comp (tendsto_mul_nhdsGT hL)
      refine this.congr fun ε => ?_
      simp only [Function.comp]
      exact (A_trunc_scale v w f g hL (fun X => rfl) (fun X => scaleS_apply _ _ f X) a ε x).symm
    obtain ⟨T, -, hTe⟩ := h5
    have hPmem : MemLp P 2 volume := (Lp.memLp (T (g.toLp 2 volume))).ae_eq (hTe g)
    refine ⟨fun x => P (L • x), hT, memLp_comp_smul hL hPmem, ?_, fun lam hlam => ?_⟩
    · rw [eLpNorm_comp_smul _ hL, ENNReal.ofReal_coe_nnreal]
      calc ENNReal.ofReal L⁻¹ * eLpNorm P 2 volume
          ≤ ENNReal.ofReal L⁻¹ * ((C : ℝ≥0∞) * eLpNorm (g : Plane → ℂ) 2 volume) := by gcongr; exact h2 g
        _ = _ := by rw [eLpNorm_scaleS hL f, hcancel]
    · have hw' := TargetO.LipHilbert.weak_bound P C _ lam hlam
        (h3 g (ENNReal.ofReal lam) (by simpa using hlam) ENNReal.ofReal_ne_top)
      have hset : {x : Plane | lam < ‖P (L • x)‖} = (L • ·) ⁻¹' {y | lam < ‖P y‖} := rfl
      have hc2 : ENNReal.ofReal ((L ^ 2)⁻¹) * ENNReal.ofReal L ^ 2 = 1 := by
        rw [← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one]
      rw [hset, volume_preimage_smul hL]
      calc ENNReal.ofReal ((L ^ 2)⁻¹) * volume {y | lam < ‖P y‖}
          ≤ ENNReal.ofReal ((L ^ 2)⁻¹) * (ENNReal.ofReal ((C : ℝ) ^ 2 * (lam ^ 2)⁻¹) *
              eLpNorm (g : Plane → ℂ) 2 volume ^ 2) := by gcongr
        _ = ENNReal.ofReal ((C : ℝ) ^ 2 * (lam ^ 2)⁻¹) * eLpNorm (f : Plane → ℂ) 2 volume ^ 2 *
              (ENNReal.ofReal ((L ^ 2)⁻¹) * ENNReal.ofReal L ^ 2) := by rw [eLpNorm_scaleS hL f]; ring
        _ = _ := by rw [hc2, mul_one]

end TargetO.LipHilbertScale
