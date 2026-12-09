import Mathlib
import ComparatorChallenges.PerceptronFreeEnergy
import Readings.PerceptronB
import Closure.PJunk
import Closure.PIndep
import Closure.PTrialC
import Closure.PPressureC
import Closure.PClosureC

/-!
# Closure P (reader B ⇒ frozen): instantiation of reader B's `BMSetup`, control values, closure

REFEREE.md lemma L4 for reader B, by the route of `Closure.PClosureC` (reader C).

1. `WB P hB : ReaderPB.BMSetup`: the completed path space `Ωc P` with `PC P`, the filtration
   `F P t = rightAugSigma P t` (complete: it contains every `PC P`-null set; right-continuous), and the
   modification `B0 P t ω = ω t - ω 0` of the coordinate process (every path continuous, `B0 0 = 0`,
   increments equal to those of `brownianEval`).
2. Bridges: `U_eq` (reader B's `U` is reader C's `𝒰`), `S_eq` (reader B's entropy is reader C's),
   `J_ext` / `V_eq` (reader B's control value on `WB P hB` is the frozen `controlValue`; `B0 P 1 = B_1`
   `P`-a.s.), `calP_eq` (reader B's `calP` is the frozen `variationalValue`), `pB_eq`, `integral_pB_eq`,
   `patternLaw_le` (pressure and pattern laws).
3. `B_main_Stmt`, `FrozenPerc` (from `PClosureC`) and `frozen_of_B`.
-/

noncomputable section

namespace ClosureP

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open OAI.SphericalPerceptronFreeEnergy

/-! ## 1. Reader B's setup on the completed path space -/

theorem measurable_eval_rightAug (P : Measure BrownianPath) {r t : ℝ≥0} (h : r ≤ t) :
    @Measurable BrownianPath ℝ (rightAugSigma P t) _ (brownianEval r) := by
  intro s hs
  show MeasurableSet[⨅ u : {u : ℝ≥0 // (t : ℝ) < u}, natSigma u.val ⊔ nullSigma P]
    (brownianEval r ⁻¹' s)
  refine MeasurableSpace.measurableSet_iInf.2 fun u => ?_
  have h1 : MeasurableSet[MeasurableSpace.comap (brownianEval r) (borel ℝ)] (brownianEval r ⁻¹' s) :=
    ⟨s, by rwa [← BorelSpace.measurable_eq (α := ℝ)], rfl⟩
  have hu : r ≤ u.1 := h.trans (le_of_lt (by exact_mod_cast u.2))
  have h2 : MeasurableSpace.comap (brownianEval r) (borel ℝ) ≤ natSigma u.1 :=
    le_iSup (fun r' : {r' : ℝ≥0 // r' ≤ u.1} => MeasurableSpace.comap (brownianEval r'.val) (borel ℝ))
      ⟨r, hu⟩
  exact (le_sup_left : natSigma u.1 ≤ natSigma u.1 ⊔ nullSigma P) _ (h2 _ h1)

/-- The modification `B0 t ω = ω t - ω 0` of the coordinate process: continuous, starts at `0`. -/
def B0 (P : Measure BrownianPath) : ℝ≥0 → Ωc P → ℝ := fun t ω => brownianEval t ω - brownianEval 0 ω

theorem B0_sub (P : Measure BrownianPath) (s t : ℝ≥0) :
    (fun ω : Ωc P => B0 P t ω - B0 P s ω) = fun ω => brownianEval t ω - brownianEval s ω := by
  funext ω; simp only [B0]; ring

theorem hasLaw_ι (P : Measure BrownianPath) : HasLaw (ι P) P (PC P) :=
  ⟨(measurable_ι P).aemeasurable, map_ι P⟩

theorem ae_PC (P : Measure BrownianPath) {q : BrownianPath → Prop} (h : ∀ᵐ ω ∂P, q ω) :
    ∀ᵐ ω ∂(PC P), q ω :=
  ae_iff.2 (ae_iff.1 h)

/-- Reader B's Brownian setup built from the frozen `P`. -/
def WB (P : Measure BrownianPath) [IsProbabilityMeasure P] (hB : IsBrownianReal brownianEval P) :
    ReaderPB.BMSetup where
  Ω := Ωc P
  mΩ := inferInstance
  P := PC P
  prob := inferInstance
  F := F P
  complete := fun s hs t => by
    have hs' : P s = 0 := hs
    show MeasurableSet[⨅ u : {u : ℝ≥0 // (t : ℝ) < u}, natSigma u.val ⊔ nullSigma P] s
    refine MeasurableSpace.measurableSet_iInf.2 fun u => ?_
    exact (le_sup_right : nullSigma P ≤ natSigma u.1 ⊔ nullSigma P) _
      (MeasurableSpace.measurableSet_generateFrom hs')
  rightCts := fun t => by
    apply le_antisymm
    · exact le_iInf fun s => rightAugSigma_mono P (le_of_lt s.2)
    · show (⨅ s : Ioi t, F P s) ≤ ⨅ u : {u : ℝ≥0 // (t : ℝ) < u}, natSigma u.val ⊔ nullSigma P
      refine le_iInf fun u => ?_
      have htu : t < u.1 := by exact_mod_cast u.2
      obtain ⟨s, hts, hsu⟩ := exists_between htu
      exact iInf_le_of_le ⟨s, hts⟩
        (iInf_le (fun u' : {u' : ℝ≥0 // (s : ℝ) < u'} => natSigma u'.val ⊔ nullSigma P)
          ⟨u.1, by exact_mod_cast hsu⟩)
  B := B0 P
  adapted := fun t =>
    (measurable_eval_rightAug P (le_refl t)).sub (measurable_eval_rightAug P (r := 0) (t := t) zero_le)
  start := fun ω => sub_self _
  cts := fun ω => by
    let ω' : BrownianPath := ω
    exact (ContinuousMap.continuous ω').sub continuous_const
  indep := fun s t hst => by
    rw [B0_sub]
    have h := indep_increment_rightAugSigma P hB hst
    rw [Indep_iff] at h ⊢
    intro A1 A2 h1 h2
    exact h A1 A2 h1 h2
  gauss := fun s t hst => by
    rw [B0_sub]
    have h := ((hB.toIsPreBrownianReal.hasLaw_sub t s).comp (hasLaw_ι P)).map_eq
    have hd : nndist (t : ℝ) (s : ℝ) = t - s := by
      ext
      rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hst,
        abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
    exact h.trans (congrArg (gaussianReal 0) hd)

/-! ## 2. Bridges -/

/-! ### Trial class and entropy -/

theorem U_eq : ReaderPB.U = ReaderPC.𝒰 := rfl

theorem memC {m : ℝ → ℝ} (h : m ∈ ReaderPB.U) : m ∈ ReaderPC.𝒰 := h

theorem S_eq (m : ℝ → ℝ) : ReaderPB.S m = ReaderPC.entropy m := by
  simp only [ReaderPB.S, ReaderPC.entropy, one_div]
  congr 1
  exact setLIntegral_congr Ioo_ae_eq_Ico.symm

/-! ### Control values -/

theorem integral_Icc_timeLaw (g : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, g t = ∫ t : Time, g t ∂timeLaw := by
  rw [timeLaw, integral_subtype_comap measurableSet_Icc]

theorem J_ext (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (hB : IsBrownianReal brownianEval P) (m : ℝ → ℝ) (hm : m ∈ ReaderPC.𝒰) (f : ℝ →ᵇ ℝ)
    (v : Time → BrownianPath → ℝ) (hv : Progressive P v)
    (hc : controlCost P (toTrial m hm) v < ∞) :
    ReaderPB.J (WB P hB) f m (extC P v) = controlPayoff P f (toTrial m hm) v := by
  have hJ := measurable_joint P v hv
  have hsec : ∀ ω : Ωc P, Measurable (fun t : Time => v t ω) := fun ω =>
    hJ.comp (measurable_id.prodMk measurable_const)
  have hD : Measurable (fun ω : Ωc P => ∫ t, toTrial m hm t * v t ω ∂timeLaw) :=
    measurable_timeIntegral_of_Iic_one (Ω := Ωc P) (toTrial m hm) v (measurable_Iic_one P v hv)
  have hC := measurable_cost P (toTrial m hm) v hv
  have e1 : ∀ ω : Ωc P, ∫ t in Icc (0 : ℝ) 1, m t * extC P v t.toNNReal ω =
      ∫ t, toTrial m hm t * v t ω ∂timeLaw := by
    intro ω
    simp only [extC, clamp_toNNReal]
    rw [integral_Icc_timeLaw (fun t => m t * v (clamp t) ω)]
    simp only [clamp_val, toTrial_apply]
  have e2 : ∀ ω : Ωc P, ∫ t in Icc (0 : ℝ) 1, m t * (extC P v t.toNNReal ω) ^ 2 =
      (∫⁻ t, ENNReal.ofReal (toTrial m hm t * v t ω ^ 2) ∂timeLaw).toReal := by
    intro ω
    have h1 : ∫ t in Icc (0 : ℝ) 1, m t * (extC P v t.toNNReal ω) ^ 2 =
        ∫ t, toTrial m hm t * v t ω ^ 2 ∂timeLaw := by
      simp only [extC, clamp_toNNReal]
      rw [integral_Icc_timeLaw (fun t => m t * v (clamp t) ω ^ 2)]
      simp only [clamp_val, toTrial_apply]
    rw [h1, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t => mul_nonneg ((toTrial m hm).nonneg t) (sq_nonneg _))
      (((toTrial m hm).measurable.mul ((hsec ω).pow_const 2))).aestronglyMeasurable]
  have h0 : ∀ᵐ ω ∂(PC P), brownianEval 0 ω = 0 :=
    ae_PC P hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  unfold ReaderPB.J
  show ∫ ω, (f (B0 P 1 ω + ∫ t in Icc (0 : ℝ) 1, m t * extC P v t.toNNReal ω)
      - (1 / 2) * ∫ t in Icc (0 : ℝ) 1, m t * (extC P v t.toNNReal ω) ^ 2) ∂(PC P) = _
  simp only [e1, e2]
  have hae : (fun ω : Ωc P => f (B0 P 1 ω + ∫ t, toTrial m hm t * v t ω ∂timeLaw) -
      1 / 2 * (∫⁻ t, ENNReal.ofReal (toTrial m hm t * v t ω ^ 2) ∂timeLaw).toReal) =ᵐ[PC P]
      (fun ω : Ωc P => f (brownianEval 1 ω + ∫ t, toTrial m hm t * v t ω ∂timeLaw) -
      1 / 2 * (∫⁻ t, ENNReal.ofReal (toTrial m hm t * v t ω ^ 2) ∂timeLaw).toReal) := by
    filter_upwards [h0] with ω hω
    have h' : brownianEval 0 ω = 0 := hω
    simp only [B0, h', sub_zero]
  rw [integral_congr_ae hae]
  have hmeas : @Measurable (Ωc P) ℝ _ _ (fun ω => f (brownianEval 1 ω +
      ∫ t, toTrial m hm t * v t ω ∂timeLaw) -
      1 / 2 * (∫⁻ t, ENNReal.ofReal (toTrial m hm t * v t ω ^ 2) ∂timeLaw).toReal) :=
    (f.continuous.measurable.comp (((measurable_brownianEval 1).comp (measurable_ι P)).add hD)).sub
      (measurable_const.mul hC.ennreal_toReal)
  rw [integral_PC P _ (aesm_of P hmeas)]
  have hCae := aem_of P hC
  have hfin : ∫⁻ ω, (∫⁻ t, ENNReal.ofReal (toTrial m hm t * v t ω ^ 2) ∂timeLaw) ∂P ≠ ∞ := hc.ne
  rw [integral_sub (payoff_integrand_integrable P f (toTrial m hm) v hv)
      ((integrable_toReal_of_lintegral_ne_top hCae hfin).const_mul _),
    integral_const_mul, integral_toReal hCae (ae_lt_top' hCae hfin)]
  unfold controlPayoff controlCost
  ring

theorem J_congr (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (hB : IsBrownianReal brownianEval P) (f : ℝ → ℝ) (m : ℝ → ℝ) {w w' : ℝ≥0 → Ωc P → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, w t.toNNReal ω = w' t.toNNReal ω) :
    ReaderPB.J (WB P hB) f m w = ReaderPB.J (WB P hB) f m w' := by
  unfold ReaderPB.J
  congr 1
  funext ω
  have hI1 : ∫ t in Icc (0 : ℝ) 1, m t * w t.toNNReal ω = ∫ t in Icc (0 : ℝ) 1, m t * w' t.toNNReal ω :=
    setIntegral_congr_fun measurableSet_Icc (fun t ht => by simp only [h t ht ω])
  have hI2 : ∫ t in Icc (0 : ℝ) 1, m t * (w t.toNNReal ω) ^ 2 =
      ∫ t in Icc (0 : ℝ) 1, m t * (w' t.toNNReal ω) ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc (fun t ht => by simp only [h t ht ω])
  rw [hI1, hI2]

theorem ereal_coe_ciSup {ι : Sort*} [Nonempty ι] (g : ι → ℝ) (hb : BddAbove (range g)) :
    ((⨆ i, g i : ℝ) : EReal) = ⨆ i, (g i : EReal) :=
  Monotone.map_ciSup_of_continuousAt (EReal.continuous_coe_iff.2 continuous_id).continuousAt
    EReal.coe_strictMono.monotone hb

/-- Reader B's `V` on `WB P hB` is the frozen `controlValue`. -/
theorem V_eq (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (hB : IsBrownianReal brownianEval P) (m : ℝ → ℝ) (hm : m ∈ ReaderPC.𝒰) (f : ℝ →ᵇ ℝ) :
    ReaderPB.V (WB P hB) f m = (controlValue P f (toTrial m hm) : EReal) := by
  have hset : {a | ∃ v : Time → BrownianPath → ℝ, Progressive P v ∧
      controlCost P (toTrial m hm) v < ∞ ∧ a = controlPayoff P f (toTrial m hm) v} =
      range (fun v : {v : ℝ≥0 → (WB P hB).Ω → ℝ // ReaderPB.Admissible (WB P hB) m v} =>
        ReaderPB.J (WB P hB) f m v.1) := by
    ext r
    constructor
    · rintro ⟨v, hv, hc, rfl⟩
      refine ⟨⟨extC P v, progressive_ext P v hv, ?_⟩, J_ext P hB m hm f v hv hc⟩
      exact lt_of_eq_of_lt (readerCost_ext P m hm v hv) hc
    · rintro ⟨⟨w, hw, hc⟩, rfl⟩
      have hv := progressive_res P w hw
      have hagree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, extC P (resC P w) t.toNNReal ω = w t.toNNReal ω :=
        fun t ht ω => extC_resC P w ht ω
      have hc' : controlCost P (toTrial m hm) (resC P w) < ∞ := by
        rw [← readerCost_ext P m hm _ hv, readerCost_congr P m hagree]
        exact hc
      refine ⟨resC P w, hv, hc', ?_⟩
      show ReaderPB.J (WB P hB) f m w = _
      rw [← J_congr P hB f m hagree, J_ext P hB m hm f _ hv hc']
  obtain ⟨hne, hbdd⟩ := controlValue_set_nonempty_bddAbove P f (toTrial m hm)
  rw [hset] at hne hbdd
  have := Set.range_nonempty_iff_nonempty.1 hne
  unfold ReaderPB.V controlValue
  rw [hset]
  exact (ereal_coe_ciSup _ hbdd).symm

/-- Reader B's `calP` on `WB P hB` is the frozen `variationalValue`. -/
theorem calP_eq (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (hB : IsBrownianReal brownianEval P) (α β : ℝ) (φ : ℝ →ᵇ ℝ) :
    ReaderPB.calP (WB P hB) α β φ = variationalValue P α β φ := by
  unfold ReaderPB.calP variationalValue
  have hf : (fun x => β * φ x) = ⇑(β • φ) := by
    funext x; simp [BoundedContinuousFunction.coe_smul, smul_eq_mul]
  rw [hf]
  have key : ∀ m : ReaderPB.U, (α : EReal) * ReaderPB.V (WB P hB) ⇑(β • φ) m.1 +
      (ReaderPB.S m.1).toEReal = ((α * controlValue P (β • φ) (toTrial m.1 (memC m.2)) : ℝ) : EReal) +
      (entropy (toTrial m.1 (memC m.2))).toEReal := by
    intro m
    rw [V_eq P hB m.1 (memC m.2), S_eq, entropy_toTrial, EReal.coe_mul]
  rw [iInf_congr key]
  apply le_antisymm
  · refine le_iInf fun m => iInf_le_of_le ⟨ofTrial m, ofTrial_mem m⟩ (le_of_eq ?_)
    simp only [toTrial_ofTrial]
  · exact le_iInf fun m => iInf_le_of_le (toTrial m.1 (memC m.2)) le_rfl

/-! ### Pressure and pattern laws -/

theorem sigmaUnit_eq (N : ℕ) : ReaderPB.sigmaUnit N = unitSphereLaw N := by
  simp only [ReaderPB.sigmaUnit, unitSphereLaw, ProbabilityTheory.cond, Measure.restrict_univ]

/-- Rows of a frozen pattern array, as vectors of `EuclideanSpace`. -/
def rows {α : ℝ} {N : ℕ} (x : Patterns α N) : Fin ⌊α * (N : ℝ)⌋₊ → ReaderPB.E N :=
  fun a => WithLp.toLp 2 (x a)

theorem measurable_rows (α : ℝ) (N : ℕ) : Measurable (rows (α := α) (N := N)) := by
  unfold rows; fun_prop

theorem pB_eq (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) (x : Patterns α N) :
    ReaderPB.p α β φ N (rows x) = pressure α β φ N x := by
  have hcont : Continuous fun z : Spin N => Real.exp (β * hamiltonian α φ N x z) := by
    unfold hamiltonian patternField; fun_prop
  rw [ReaderPB.p, pressure, sigmaUnit_eq, sphereLaw,
    integral_map (by fun_prop) hcont.aestronglyMeasurable, one_div, div_eq_inv_mul]
  congr 3
  funext y
  congr 2
  exact hamiltonian_eq α φ N (rows x) _

theorem pB_eq' (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) (g : Fin ⌊α * (N : ℝ)⌋₊ → ReaderPB.E N) :
    ReaderPB.p α β φ N g = pressure α β φ N (fun a i => g a i) :=
  pB_eq α β φ N (fun a i => g a i)

theorem measurable_pB (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) :
    Measurable (ReaderPB.p α β φ N) := by
  have h : Measurable (fun (g : Fin ⌊α * (N : ℝ)⌋₊ → ReaderPB.E N) (a : Fin (patternCount α N))
      (i : Fin N) => g a i) := by fun_prop
  have e : ReaderPB.p α β φ N = pressure α β φ N ∘ (fun g a i => g a i) := by
    funext g; exact pB_eq' α β φ N g
  rw [e]
  exact (measurable_pressure α β φ N).comp h

theorem patternLawB_eq (α : ℝ) (N : ℕ) :
    ReaderPB.patternLaw N ⌊α * (N : ℝ)⌋₊ = (patternLaw α N).map rows :=
  (map_rows_patternLaw α N).symm

theorem integral_pB_eq (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) :
    ∫ g, ReaderPB.p α β φ N g ∂(ReaderPB.patternLaw N ⌊α * (N : ℝ)⌋₊) = expectedPressure α β φ N := by
  rw [patternLawB_eq, integral_map (measurable_rows α N).aemeasurable
    (measurable_pB α β φ N).aestronglyMeasurable]
  simp_rw [pB_eq]
  rfl

theorem patternLaw_le (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) (L ε : ℝ) :
    patternLaw α N {g | ε < |pressure α β φ N g - L|} ≤
      ReaderPB.patternLaw N ⌊α * (N : ℝ)⌋₊ {g | ε ≤ |ReaderPB.p α β φ N g - L|} := by
  rw [patternLawB_eq]
  refine le_trans (measure_mono fun x hx => ?_) (Measure.le_map_apply (measurable_rows α N).aemeasurable _)
  simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
  rw [pB_eq]
  exact hx.le

/-! ## 3. The statement and the implication -/

/-- Copy of the type of `ReaderPB.reading_main`. -/
def B_main_Stmt : Prop :=
  ∀ (W : ReaderPB.BMSetup) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (φ : ℝ → ℝ) (hφc : Continuous φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C),
    ∃ P : ℝ, ReaderPB.calP W α β φ = (P : EReal) ∧
      Tendsto (fun N : ℕ => ∫ g, ReaderPB.p α β φ N g ∂(ReaderPB.patternLaw N ⌊α * N⌋₊)) atTop
        (𝓝 P) ∧
      ∀ ε > 0, Tendsto (fun N : ℕ => ReaderPB.patternLaw N ⌊α * N⌋₊
        {g | ε ≤ |ReaderPB.p α β φ N g - P|}) atTop (𝓝 0)

example : B_main_Stmt = type_of% @ReaderPB.reading_main := rfl

/-- Reader B's statement implies the frozen statement. -/
theorem frozen_of_B : B_main_Stmt → FrozenPerc := by
  intro hBs P _ hB α β hα hβ φ
  obtain ⟨L, h1, h2, h3⟩ := hBs (WB P hB) α β hα hβ φ φ.continuous
    ⟨‖φ‖, fun x => by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x⟩
  refine ⟨L, (calP_eq P hB α β φ) ▸ h1, ?_, ?_⟩
  · simp_rw [integral_pB_eq] at h2
    exact h2.comp (tendsto_add_atTop_nat 1)
  · intro ε hε
    have h := (h3 ε hε).comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun N => ?_)
    exact patternLaw_le α β φ (N + 1) L ε

end ClosureP

end

#print axioms ClosureP.WB
#print axioms ClosureP.V_eq
#print axioms ClosureP.calP_eq
#print axioms ClosureP.integral_pB_eq
#print axioms ClosureP.patternLaw_le
#print axioms ClosureP.frozen_of_B
