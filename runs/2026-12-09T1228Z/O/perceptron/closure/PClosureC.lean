import Mathlib
import ComparatorChallenges.PerceptronFreeEnergy
import Readings.Perceptron
import Closure.PJunk
import Closure.PIndep
import Closure.PTrialC
import Closure.PPressureC

/-!
# Closure P (reader C ⇒ frozen): instantiation of reader C's Brownian setup, control values, closure

REFEREE.md lemma L4 for reader C.

1. `PC P` (the `P`-completion on `Ωc P = NullMeasurableSpace BrownianPath P`), the filtration
   `F P t = rightAugSigma P t`, the process `Bc P t ω = brownianEval t ω`, and `isStdBM`.
2. `controlSup_eq`: reader C's `controlSup` equals the frozen `controlValue` along `toTrial`
   (the two sets of values are equal).
3. `C_main_Stmt`, `FrozenPerc` (copies of the two statements) and `frozen_of_C`.
-/

noncomputable section

namespace ClosureP

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open OAI.SphericalPerceptronFreeEnergy

/-! ## 1. The completed Brownian space -/

/-- The path space with the `P`-completed σ-algebra. -/
abbrev Ωc (P : Measure BrownianPath) : Type := NullMeasurableSpace BrownianPath P

/-- The completion of `P`. -/
def PC (P : Measure BrownianPath) : Measure (Ωc P) := P.completion

instance PC_isProbabilityMeasure (P : Measure BrownianPath) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (PC P) :=
  ⟨show P Set.univ = 1 from measure_univ⟩

/-- The identity from the completed space to the Borel space. -/
def ι (P : Measure BrownianPath) : Ωc P → BrownianPath := id

theorem measurable_ι (P : Measure BrownianPath) : Measurable (ι P) :=
  fun _ hs => hs.nullMeasurableSet

theorem map_ι (P : Measure BrownianPath) : (PC P).map (ι P) = P := by
  ext s hs
  rw [Measure.map_apply (measurable_ι P) hs]
  rfl

theorem aem_of (P : Measure BrownianPath) {X : BrownianPath → ℝ≥0∞}
    (h : @Measurable (Ωc P) ℝ≥0∞ _ _ X) : AEMeasurable X P :=
  NullMeasurable.aemeasurable h

theorem aesm_of (P : Measure BrownianPath) {X : BrownianPath → ℝ}
    (h : @Measurable (Ωc P) ℝ _ _ X) : AEStronglyMeasurable X P :=
  (NullMeasurable.aemeasurable h).aestronglyMeasurable

theorem lintegral_PC (P : Measure BrownianPath) (X : BrownianPath → ℝ≥0∞) (hX : AEMeasurable X P) :
    ∫⁻ ω, X ω ∂(PC P) = ∫⁻ ω, X ω ∂P := by
  have hX' : AEMeasurable X ((PC P).map (ι P)) := by rw [map_ι]; exact hX
  conv_rhs => rw [← map_ι P]
  rw [lintegral_map' hX' (measurable_ι P).aemeasurable]
  rfl

theorem integral_PC (P : Measure BrownianPath) (X : BrownianPath → ℝ) (hX : AEStronglyMeasurable X P) :
    ∫ ω, X ω ∂(PC P) = ∫ ω, X ω ∂P := by
  have hX' : AEStronglyMeasurable X ((PC P).map (ι P)) := by rw [map_ι]; exact hX
  conv_rhs => rw [← map_ι P]
  rw [integral_map (measurable_ι P).aemeasurable hX']
  rfl

theorem rightAugSigma_mono (P : Measure BrownianPath) {s s' : ℝ≥0} (h : s ≤ s') :
    rightAugSigma P s ≤ rightAugSigma P s' := by
  unfold rightAugSigma
  exact le_iInf fun u => iInf_le_of_le ⟨u.1, lt_of_le_of_lt (by exact_mod_cast h) u.2⟩ le_rfl

theorem rightAugSigma_le (P : Measure BrownianPath) (s : ℝ≥0) :
    @LE.le (MeasurableSpace BrownianPath) _ (rightAugSigma P s)
      (NullMeasurableSpace.instMeasurableSpace (μ := P)) := by
  unfold rightAugSigma
  refine le_trans (iInf_le _ ⟨s + 1, by push_cast; linarith⟩) (sup_le ?_ ?_)
  · exact fun A hA => (natSigma_le _ A hA).nullMeasurableSet
  · exact MeasurableSpace.generateFrom_le fun A hA => NullMeasurableSet.of_null hA

/-- The filtration `t ↦ rightAugSigma P t` on the completed space. -/
def F (P : Measure BrownianPath) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ωc P)) where
  seq := rightAugSigma P
  mono' := fun _ _ h => rightAugSigma_mono P h
  le' := rightAugSigma_le P

theorem F_apply (P : Measure BrownianPath) (t : ℝ≥0) : F P t = rightAugSigma P t := rfl

/-- The coordinate process on the completed space. -/
def Bc (P : Measure BrownianPath) : ℝ≥0 → Ωc P → ℝ := fun t ω => brownianEval t ω

@[simp] theorem Bc_apply (P : Measure BrownianPath) (t : ℝ≥0) (ω : Ωc P) :
    Bc P t ω = brownianEval t ω := rfl

theorem isStdBM (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (hB : IsBrownianReal brownianEval P) : ReaderPC.IsStdBM (PC P) (F P) (Bc P) where
  brownian :=
    { hasLaw := fun I => by
        have hι : HasLaw (ι P) P (PC P) := ⟨(measurable_ι P).aemeasurable, map_ι P⟩
        exact (hB.hasLaw I).comp hι
      cont := hB.cont }
  adapted := fun t s hs => by
    show MeasurableSet[rightAugSigma P t] (brownianEval t ⁻¹' s : Set BrownianPath)
    unfold rightAugSigma
    refine MeasurableSpace.measurableSet_iInf.2 fun u => ?_
    have h1 : MeasurableSet[MeasurableSpace.comap (brownianEval t) (borel ℝ)] (Bc P t ⁻¹' s) :=
      ⟨s, by rwa [← BorelSpace.measurable_eq (α := ℝ)], rfl⟩
    have h2 : MeasurableSpace.comap (brownianEval t) (borel ℝ) ≤ natSigma u.1 :=
      le_iSup (fun r : {r : ℝ≥0 // r ≤ u.1} => MeasurableSpace.comap (brownianEval r.val) (borel ℝ))
        ⟨t, le_of_lt (by exact_mod_cast u.2)⟩
    exact (le_sup_left : natSigma u.1 ≤ natSigma u.1 ⊔ nullSigma P) _ (h2 _ h1)
  indep_incr := fun s t hst => by
    have h := (indep_increment_rightAugSigma P hB hst).symm
    rw [Indep_iff] at h ⊢
    intro A1 A2 h1 h2
    exact h A1 A2 h1 h2

/-! ## 2. Control values -/

/-- Clamp a real time to `[0,1]`. -/
def clamp (t : ℝ) : Time := Set.projIcc (0 : ℝ) 1 zero_le_one t

theorem continuous_clamp : Continuous clamp := by
  unfold clamp; exact continuous_projIcc

theorem clamp_toNNReal (t : ℝ) : clamp (t.toNNReal : ℝ) = clamp t := by
  rw [Real.coe_toNNReal']
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, clamp, clamp, Set.projIcc_of_le_left _ h, Set.projIcc_of_le_left _ le_rfl]
  · rw [max_eq_left h]

@[simp] theorem clamp_val (s : Time) : clamp (s : ℝ) = s := Set.projIcc_val zero_le_one s

theorem clamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (clamp t : ℝ) = t := by
  rw [clamp, Set.projIcc_of_mem _ ht]

theorem clamp_mono {x y : ℝ} (h : x ≤ y) : clamp x ≤ clamp y := monotone_projIcc zero_le_one h

theorem clamp_le {x : ℝ} (hx : 0 ≤ x) : (clamp x : ℝ) ≤ x := by
  rcases le_total x 1 with h | h
  · rw [clamp_of_mem ⟨hx, h⟩]
  · rw [clamp, Set.projIcc_of_right_le _ h]; exact h

/-- Frozen control ↦ reader control. -/
def extC (P : Measure BrownianPath) (v : Time → BrownianPath → ℝ) : ℝ≥0 → Ωc P → ℝ :=
  fun t ω => v (clamp t) ω

/-- Reader control ↦ frozen control. -/
def resC (P : Measure BrownianPath) (w : ℝ≥0 → Ωc P → ℝ) : Time → BrownianPath → ℝ :=
  fun s ω => w (s : ℝ).toNNReal ω

theorem extC_resC (P : Measure BrownianPath) (w : ℝ≥0 → Ωc P → ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ω : Ωc P) : extC P (resC P w) t.toNNReal ω = w t.toNNReal ω := by
  simp only [extC, resC, clamp_toNNReal, clamp_of_mem ht]

/-! ### Measurability -/

theorem prod_mono_right {α β : Type*} (m1 : MeasurableSpace α) {m2 m2' : MeasurableSpace β}
    (h : m2 ≤ m2') : MeasurableSpace.prod m1 m2 ≤ MeasurableSpace.prod m1 m2' :=
  sup_le_sup_left (MeasurableSpace.comap_mono h) _

theorem measurable_Iic_one (P : Measure BrownianPath) (v : Time → BrownianPath → ℝ)
    (hv : Progressive P v) : Measurable (fun p : Set.Iic (1 : Time) × Ωc P => v p.1.val p.2) :=
  (hv 1).mono (prod_mono_right _ (usualBrownianSigma_le_nullMeasurableSpace P 1)) le_rfl

theorem measurable_joint (P : Measure BrownianPath) (v : Time → BrownianPath → ℝ)
    (hv : Progressive P v) : Measurable (fun p : Time × Ωc P => v p.1 p.2) := by
  have hemb : Measurable (fun p : Time × Ωc P =>
      ((⟨p.1, Set.mem_Iic.2 (unitInterval.le_one p.1)⟩ : Set.Iic (1 : Time)), p.2)) :=
    (measurable_fst.subtype_mk).prodMk measurable_snd
  exact (measurable_Iic_one P v hv).comp hemb

theorem measurable_ext_time {Ω : Type*} {m1 m2 : MeasurableSpace Ω} (hm : m2 ≤ m1)
    (v : Time → Ω → ℝ) (i : ℝ≥0)
    (h : @Measurable (Set.Iic (clamp i) × Ω) ℝ (MeasurableSpace.prod inferInstance m2) _
      (fun p => v p.1.val p.2)) :
    @Measurable (Set.Iic i × Ω) ℝ (MeasurableSpace.prod inferInstance m1) _
      (fun p => v (clamp p.1.val) p.2) := by
  have hg : Continuous (fun x : Set.Iic i =>
      (⟨clamp x.val, clamp_mono (NNReal.coe_le_coe.2 x.2)⟩ : Set.Iic (clamp i))) :=
    (continuous_clamp.comp (NNReal.continuous_coe.comp continuous_subtype_val)).subtype_mk _
  have he : @Measurable (Set.Iic i × Ω) (Set.Iic (clamp i) × Ω)
      (MeasurableSpace.prod inferInstance m1) (MeasurableSpace.prod inferInstance m2)
      (fun p => ((⟨clamp p.1.val, clamp_mono (NNReal.coe_le_coe.2 p.1.2)⟩ : Set.Iic (clamp i)),
        p.2)) := by
    have h1 : @Measurable (Set.Iic i × Ω) (Set.Iic (clamp i)) (MeasurableSpace.prod inferInstance m1) _
        (fun p => (⟨clamp p.1.val, clamp_mono (NNReal.coe_le_coe.2 p.1.2)⟩ : Set.Iic (clamp i))) :=
      hg.measurable.comp measurable_fst
    have h2 : @Measurable (Set.Iic i × Ω) Ω (MeasurableSpace.prod inferInstance m1) m2
        (fun p => p.2) := measurable_snd.mono le_rfl hm
    exact Measurable.prodMk h1 h2
  exact h.comp he

theorem measurable_res_time {Ω : Type*} [MeasurableSpace Ω] (w : ℝ≥0 → Ω → ℝ) (t : Time)
    (h : Measurable (fun p : Set.Iic (⟨t, t.2.1⟩ : ℝ≥0) × Ω => w p.1.val p.2)) :
    Measurable (fun p : Set.Iic t × Ω => w (p.1.val : ℝ).toNNReal p.2) := by
  have hg : Continuous (fun x : Set.Iic t =>
      (⟨(x.val : ℝ).toNNReal, Real.toNNReal_le_iff_le_coe.2 x.2⟩ : Set.Iic (⟨t, t.2.1⟩ : ℝ≥0))) :=
    (continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  exact h.comp (hg.measurable.comp measurable_fst |>.prodMk measurable_snd)

theorem progressive_ext (P : Measure BrownianPath) (v : Time → BrownianPath → ℝ)
    (hv : Progressive P v) : IsStronglyProgressive (F P) (extC P v) := by
  intro i
  have hle : usualBrownianSigma P (clamp i) ≤ rightAugSigma P i := by
    rw [usualBrownianSigma_eq]
    exact rightAugSigma_mono P (show ((clamp i : ℝ)) ≤ (i : ℝ) from clamp_le i.2)
  exact (measurable_ext_time (m1 := rightAugSigma P i) hle v i (hv (clamp i))).stronglyMeasurable

theorem progressive_res (P : Measure BrownianPath) (w : ℝ≥0 → Ωc P → ℝ)
    (hw : IsStronglyProgressive (F P) w) : Progressive P (resC P w) := by
  intro t
  have h := (hw ⟨t, t.2.1⟩).measurable
  exact @measurable_res_time BrownianPath (usualBrownianSigma P t) w t h

/-! ### Time integrals -/

theorem integral_timeLaw (g : ℝ → ℝ) : ∫ t : Time, g t ∂timeLaw = ∫ t in (0 : ℝ)..1, g t := by
  rw [timeLaw, integral_subtype_comap measurableSet_Icc, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

theorem lintegral_timeLaw_Icc (g : ℝ → ℝ≥0∞) :
    ∫⁻ t : Time, g t ∂timeLaw = ∫⁻ t in Icc (0 : ℝ) 1, g t := by
  rw [timeLaw, lintegral_subtype_comap measurableSet_Icc]

/-! ### Cost and value of `extC P v` -/

theorem measurable_cost (P : Measure BrownianPath) (m : Trial) (v : Time → BrownianPath → ℝ)
    (hv : Progressive P v) :
    Measurable (fun ω : Ωc P => ∫⁻ t, ENNReal.ofReal (m t * v t ω ^ 2) ∂timeLaw) := by
  have hJ := measurable_joint P v hv
  have hf : Measurable (fun p : Time × Ωc P => ENNReal.ofReal (m p.1 * v p.1 p.2 ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((m.measurable.comp measurable_fst).mul (hJ.pow_const 2))
  exact hf.lintegral_prod_left'

theorem readerCost_ext (P : Measure BrownianPath) (m : ℝ → ℝ) (hm : m ∈ ReaderPC.𝒰)
    (v : Time → BrownianPath → ℝ) (hv : Progressive P v) :
    (∫⁻ ω, (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (m t * (extC P v t.toNNReal ω) ^ 2)) ∂(PC P)) =
      controlCost P (toTrial m hm) v := by
  have e : ∀ ω : Ωc P,
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (m t * (extC P v t.toNNReal ω) ^ 2)) =
        ∫⁻ t, ENNReal.ofReal (toTrial m hm t * v t ω ^ 2) ∂timeLaw := by
    intro ω
    simp only [extC, clamp_toNNReal]
    rw [← lintegral_timeLaw_Icc (fun t => ENNReal.ofReal (m t * v (clamp t) ω ^ 2))]
    simp only [clamp_val, toTrial_apply]
  simp only [e]
  rw [lintegral_PC P _ (aem_of P (measurable_cost P (toTrial m hm) v hv))]
  rfl

theorem readerValue_ext (P : Measure BrownianPath) [IsProbabilityMeasure P] (m : ℝ → ℝ)
    (hm : m ∈ ReaderPC.𝒰) (f : ℝ →ᵇ ℝ) (v : Time → BrownianPath → ℝ) (hv : Progressive P v)
    (hc : controlCost P (toTrial m hm) v < ∞) :
    ReaderPC.controlValue (PC P) (Bc P) f m (extC P v) = controlPayoff P f (toTrial m hm) v := by
  have hJ := measurable_joint P v hv
  have hsec : ∀ ω : Ωc P, Measurable (fun t : Time => v t ω) := fun ω =>
    hJ.comp (measurable_id.prodMk measurable_const)
  have hD : Measurable (fun ω : Ωc P => ∫ t, toTrial m hm t * v t ω ∂timeLaw) :=
    measurable_timeIntegral_of_Iic_one (Ω := Ωc P) (toTrial m hm) v (measurable_Iic_one P v hv)
  have hC := measurable_cost P (toTrial m hm) v hv
  have e1 : ∀ ω : Ωc P, ∫ t in (0 : ℝ)..1, m t * extC P v t.toNNReal ω =
      ∫ t, toTrial m hm t * v t ω ∂timeLaw := by
    intro ω
    simp only [extC, clamp_toNNReal]
    rw [← integral_timeLaw (fun t => m t * v (clamp t) ω)]
    simp only [clamp_val, toTrial_apply]
  have e2 : ∀ ω : Ωc P, ∫ t in (0 : ℝ)..1, m t * (extC P v t.toNNReal ω) ^ 2 =
      (∫⁻ t, ENNReal.ofReal (toTrial m hm t * v t ω ^ 2) ∂timeLaw).toReal := by
    intro ω
    have h1 : ∫ t in (0 : ℝ)..1, m t * (extC P v t.toNNReal ω) ^ 2 =
        ∫ t, toTrial m hm t * v t ω ^ 2 ∂timeLaw := by
      simp only [extC, clamp_toNNReal]
      rw [← integral_timeLaw (fun t => m t * v (clamp t) ω ^ 2)]
      simp only [clamp_val, toTrial_apply]
    rw [h1, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t => mul_nonneg ((toTrial m hm).nonneg t) (sq_nonneg _))
      (((toTrial m hm).measurable.mul ((hsec ω).pow_const 2))).aestronglyMeasurable]
  unfold ReaderPC.controlValue
  simp only [e1, e2, Bc_apply]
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

/-! ### Congruence: only times in `[0,1]` matter -/

theorem readerCost_congr (P : Measure BrownianPath) (m : ℝ → ℝ) {w w' : ℝ≥0 → Ωc P → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, w t.toNNReal ω = w' t.toNNReal ω) :
    (∫⁻ ω, (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (m t * (w t.toNNReal ω) ^ 2)) ∂(PC P)) =
      ∫⁻ ω, (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (m t * (w' t.toNNReal ω) ^ 2)) ∂(PC P) := by
  congr 1
  funext ω
  exact setLIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [h t ht ω])

theorem readerValue_congr (P : Measure BrownianPath) (f : ℝ →ᵇ ℝ) (m : ℝ → ℝ)
    {w w' : ℝ≥0 → Ωc P → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, w t.toNNReal ω = w' t.toNNReal ω) :
    ReaderPC.controlValue (PC P) (Bc P) f m w = ReaderPC.controlValue (PC P) (Bc P) f m w' := by
  unfold ReaderPC.controlValue
  congr 1
  funext ω
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hI1 : ∫ t in (0 : ℝ)..1, m t * w t.toNNReal ω = ∫ t in (0 : ℝ)..1, m t * w' t.toNNReal ω :=
    intervalIntegral.integral_congr (fun t ht => by rw [hu] at ht; simp only [h t ht ω])
  have hI2 : ∫ t in (0 : ℝ)..1, m t * (w t.toNNReal ω) ^ 2 =
      ∫ t in (0 : ℝ)..1, m t * (w' t.toNNReal ω) ^ 2 :=
    intervalIntegral.integral_congr (fun t ht => by rw [hu] at ht; simp only [h t ht ω])
  rw [hI1, hI2]

/-! ### The two control values agree -/

theorem controlSup_eq (P : Measure BrownianPath) [IsProbabilityMeasure P] (m : ℝ → ℝ)
    (hm : m ∈ ReaderPC.𝒰) (f : ℝ →ᵇ ℝ) :
    ReaderPC.controlSup (PC P) (F P) (Bc P) f m = controlValue P f (toTrial m hm) := by
  unfold ReaderPC.controlSup controlValue
  congr 1
  ext r
  constructor
  · rintro ⟨w, ⟨hw, hc⟩, rfl⟩
    have hv := progressive_res P w hw
    have hagree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, extC P (resC P w) t.toNNReal ω = w t.toNNReal ω :=
      fun t ht ω => extC_resC P w ht ω
    have hc' : controlCost P (toTrial m hm) (resC P w) < ∞ := by
      rw [← readerCost_ext P m hm _ hv, readerCost_congr P m hagree]
      exact hc
    refine ⟨resC P w, hv, hc', ?_⟩
    rw [← readerValue_congr P f m hagree, readerValue_ext P m hm f _ hv hc']
  · rintro ⟨v, hv, hc, rfl⟩
    refine ⟨extC P v, ⟨progressive_ext P v hv, ?_⟩, (readerValue_ext P m hm f v hv hc).symm⟩
    rw [readerCost_ext P m hm v hv]
    exact hc

/-! ## 3. The two statements and the implication -/

open ReaderPC in
/-- Copy of the type of `ReaderPC.reading_main`. -/
def C_main_Stmt : Prop :=
  ∀ (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (φ : BoundedContinuousFunction ℝ ℝ)
    {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
    (G : (N : ℕ) → Fin (numPatterns α N) → Ξ → Ambient N) (hG : IsPatternArray α Q G)
    {Ωb : Type*} {mΩ : MeasurableSpace Ωb} (P : Measure Ωb) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ωb → ℝ) (hB : IsStdBM P F B),
    ∃ L : ℝ,
      freeEnergy P F B α (β • φ) = (L : EReal) ∧
      Tendsto (fun N : ℕ => ∫ ω, pN α β φ G N ω ∂Q) atTop (𝓝 L) ∧
      TendstoInMeasure Q (fun (N : ℕ) (ω : Ξ) => pN α β φ G N ω) atTop (fun _ : Ξ => L)

universe u_1 u_2 in
example : C_main_Stmt.{u_1, u_2} = type_of% @ReaderPC.reading_main.{u_1, u_2} := rfl

/-- Copy of the type of `OAI.SphericalPerceptronFreeEnergy.main`. -/
def FrozenPerc : Prop :=
  ∀ (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (hB : IsBrownianReal brownianEval P)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (φ : ℝ →ᵇ ℝ),
    ∃ p : ℝ, variationalValue P α β φ = (p : EReal) ∧
      Tendsto (fun N : ℕ => expectedPressure α β φ (N + 1)) atTop (𝓝 p) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ => patternLaw α (N + 1)
          {g | ε < |pressure α β φ (N + 1) g - p|}) atTop (𝓝 0)

example : FrozenPerc = type_of% @OAI.SphericalPerceptronFreeEnergy.main := rfl

/-- Reader C's statement (at universe `0` for the pattern and Brownian spaces) implies the frozen
statement. -/
theorem frozen_of_C : C_main_Stmt.{0, 0} → FrozenPerc := by
  intro hC P _ hB α β hα hβ φ
  obtain ⟨L, hL1, hL2, hL3⟩ :=
    hC α β hα hβ φ (Q α) (G α) (isPatternArray α) (PC P) (F P) (Bc P) (isStdBM P hB)
  have hfe := freeEnergy_eq_variationalValue (PC P) (F P) (Bc P) P α β φ
    (fun m hm => controlSup_eq P m hm (β • φ))
  refine ⟨L, hfe ▸ hL1, (frozen_limits_of_reading α β φ hL2 hL3).1,
    (frozen_limits_of_reading α β φ hL2 hL3).2⟩

end ClosureP

end

#print axioms ClosureP.isStdBM
#print axioms ClosureP.controlSup_eq
#print axioms ClosureP.frozen_of_C
