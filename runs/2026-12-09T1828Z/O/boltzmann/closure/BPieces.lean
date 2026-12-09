import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC

/-!
# W2 `BPieces`: S7, S8, S13, S14 and phase-space identities (run 2026-12-09T1828Z, wave 1)

General lemmas about the frozen statement's Maxwellian, entropy production, `L¹` norm and
finite-entropy data, used by the frozen ⇒ reader C assembly.
-/

open MeasureTheory Set OAI.BoltzmannNonuniqueness
open scoped ENNReal Pointwise

namespace ClosureBz.Pieces

theorem Mx_eq (v : Velocity) : ReaderBzC.Mx v = maxwellian v := by
  unfold ReaderBzC.Mx maxwellian
  rw [neg_div]

theorem dlog_eq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ReaderBzC.dlog A B = extendedEntropyProduction A B := by
  unfold ReaderBzC.dlog extendedEntropyProduction
  by_cases h0 : A = 0 ∧ B = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : A = 0 ∨ B = 0
    · have : ¬ (0 < A ∧ 0 < B) := by
        rintro ⟨h2, h3⟩; rcases h1 with h | h <;> simp_all
      rw [if_pos h1, if_neg this]
    · push Not at h1
      rw [if_neg (by push Not; exact h1), if_pos ⟨lt_of_le_of_ne hA (Ne.symm h1.1),
        lt_of_le_of_ne hB (Ne.symm h1.2)⟩]

theorem eLpNorm_one_eq_of_aesm (f : Phase → ℝ) (hm : AEStronglyMeasurable f volume) :
    eLpNorm f 1 volume = ∫⁻ z, ENNReal.ofReal |f z| := by
  rw [eLpNorm_one_eq_lintegral_enorm hm]
  simp only [Real.enorm_eq_ofReal_abs]

/-- The target `eLpNorm_one_eq` (no measurability hypothesis) forces every function with finite
`∫⁻ |f|` to be a.e. strongly measurable, because `eLpNorm` is `∞` off `AEStronglyMeasurable`. -/
theorem eLpNorm_one_eq_iff :
    (∀ f : Phase → ℝ, eLpNorm f 1 volume = ∫⁻ z, ENNReal.ofReal |f z|) ↔
      ∀ f : Phase → ℝ, (∫⁻ z, ENNReal.ofReal |f z|) ≠ ⊤ → AEStronglyMeasurable f volume := by
  constructor
  · intro h f hf
    exact aestronglyMeasurable_of_eLpNorm_ne_top (p := 1) (by rw [h f]; exact hf)
  · intro h f
    by_cases hm : AEStronglyMeasurable f volume
    · exact eLpNorm_one_eq_of_aesm f hm
    · rw [eLpNorm_of_not_aestronglyMeasurable hm]
      by_contra hne
      exact hm (h f (Ne.symm hne))

/-! ### The target `eLpNorm_one_eq` is false as stated

`eLpNorm f 1 volume` is `∞` for a function that is not a.e. strongly measurable, while
`∫⁻ |f|` is always defined. A Vitali set (one point in each orbit of the rational translations
of the torus), cut to the slab `‖v‖ ≤ 1`, is not null-measurable; its indicator has
`∫⁻ |f| ≤ vol(slab) < ∞` but `eLpNorm = ∞`. -/

namespace Vitali

/-- Rational translations of the position, acting on phase space. -/
noncomputable def emb : ℚ →+ Phase where
  toFun q := (fun _ => ((q : ℝ) : AddCircle (1 : ℝ)), 0)
  map_zero' := by ext <;> simp
  map_add' a b := by
    refine Prod.ext (funext fun _ => ?_) (by simp)
    simp

/-- The countable translation group. -/
noncomputable def G : AddSubgroup Phase := emb.range

instance : Countable G := emb.rangeRestrict_surjective.countable

lemma emb_injOn {a b : ℚ} (ha : a ∈ Ico (0 : ℚ) 1) (hb : b ∈ Ico (0 : ℚ) 1) (h : emb a = emb b) :
    a = b := by
  have h0 := congrFun (congrArg Prod.fst h) 0
  simp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h0
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa using ⟨(Rat.cast_nonneg.2 ha.1), (by exact_mod_cast ha.2)⟩)
    (by simpa using ⟨(Rat.cast_nonneg.2 hb.1), (by exact_mod_cast hb.2)⟩)).1 h0
  exact_mod_cast this

instance : Infinite G := by
  refine Infinite.of_injective (fun n : ℕ => emb.rangeRestrict (1 / ((n : ℚ) + 2))) ?_
  intro m n hmn
  have h := congrArg Subtype.val hmn
  simp only [AddMonoidHom.coe_rangeRestrict] at h
  have hm : (1 / ((m : ℚ) + 2)) ∈ Ico (0 : ℚ) 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [(m.cast_nonneg : (0 : ℚ) ≤ m)]⟩
  have hn : (1 / ((n : ℚ) + 2)) ∈ Ico (0 : ℚ) 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]⟩
  have := emb_injOn hm hn h
  have h2 : ((m : ℚ) + 2) = (n : ℚ) + 2 := by
    have hm0 : ((m : ℚ) + 2) ≠ 0 := by positivity
    have hn0 : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp at this
    linarith
  exact_mod_cast (add_right_cancel h2)

lemma snd_of_mem (g : G) : (g : Phase).2 = 0 := by
  obtain ⟨q, hq⟩ := g.2
  rw [← hq]; rfl

/-- The slab `‖v‖ ≤ 1`, invariant under the group. -/
def B : Set Phase := {z | ‖z.2‖ ≤ 1}

lemma measurableSet_B : MeasurableSet B :=
  measurableSet_le (continuous_norm.comp continuous_snd).measurable measurable_const

lemma vadd_mem_B (g : G) (x : Phase) : g +ᵥ x ∈ B ↔ x ∈ B := by
  change ‖((g : Phase) + x).2‖ ≤ 1 ↔ ‖x.2‖ ≤ 1
  rw [Prod.snd_add, snd_of_mem, zero_add]

/-- A Vitali choice set: one point in each orbit. -/
noncomputable def V : Set Phase :=
  range (fun c : Quotient (AddAction.orbitRel G Phase) => c.out)

lemma cover (x : Phase) : ∃ g : G, g +ᵥ x ∈ V := by
  have h := Quotient.mk_out (s := AddAction.orbitRel G Phase) x
  rw [AddAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  change g +ᵥ x = _ at hg
  rw [hg]; exact mem_range_self _

lemma disj {g h : G} (hgh : g ≠ h) : Disjoint (g +ᵥ V) (h +ᵥ V) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, ⟨c1, rfl⟩, h1⟩ ⟨_, ⟨c2, rfl⟩, h2⟩
  have hc : c1 = c2 := by
    rw [← Quotient.out_equiv_out]
    change AddAction.orbitRel G Phase c1.out c2.out
    rw [AddAction.orbitRel_apply]
    refine ⟨-g + h, ?_⟩
    have : g +ᵥ c1.out = h +ᵥ c2.out := h1.trans h2.symm
    change ((-g + h : G) : Phase) + c2.out = c1.out
    change (g : Phase) + c1.out = (h : Phase) + c2.out at this
    push_cast
    rw [add_assoc, ← this]; abel
  subst hc
  have : g +ᵥ c1.out = h +ᵥ c1.out := h1.trans h2.symm
  exact hgh (Subtype.ext (add_right_cancel (this : (g : Phase) + c1.out = (h : Phase) + c1.out)))

noncomputable def ν : Measure Phase := (volume : Measure Phase).restrict B

instance : VAddInvariantMeasure G Phase ν := by
  have : ((volume : Measure Position).prod (volume : Measure Velocity)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant
  refine ⟨fun c s hs => ?_⟩
  rw [ν, Measure.restrict_apply ((measurable_const_vadd c) hs), Measure.restrict_apply hs]
  have : (fun x => c +ᵥ x) ⁻¹' s ∩ B = (fun x => (c : Phase) + x) ⁻¹' (s ∩ B) := by
    ext x; simp only [mem_inter_iff, mem_preimage]
    exact and_congr Iff.rfl (vadd_mem_B c x).symm
  rw [this]
  exact measure_preimage_add (volume : Measure Phase) (c : Phase) (s ∩ B)

lemma volume_B_pos : 0 < (volume : Measure Phase) B := by
  have : B = (univ : Set Position) ×ˢ Metric.closedBall (0 : Velocity) 1 := by
    ext z; simp [B]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_pos (isOpen_univ.measure_pos _ univ_nonempty).ne'
    (Metric.measure_closedBall_pos _ _ one_pos).ne'

lemma volume_B_lt_top : (volume : Measure Phase) B < ⊤ := by
  have : B = (univ : Set Position) ×ˢ Metric.closedBall (0 : Velocity) 1 := by
    ext z; simp [B]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) measure_closedBall_lt_top

theorem not_nullMeasurableSet : ¬ NullMeasurableSet (V ∩ B) (volume : Measure Phase) := by
  intro hW
  have hfd : IsAddFundamentalDomain G (V ∩ B) ν :=
    { nullMeasurableSet := hW.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      ae_covers := by
        filter_upwards [ae_restrict_mem measurableSet_B] with x hx
        obtain ⟨g, hg⟩ := cover x
        exact ⟨g, hg, (vadd_mem_B g x).2 hx⟩
      aedisjoint := fun g h hgh =>
        ((disj hgh).mono (vadd_set_mono inter_subset_left) (vadd_set_mono inter_subset_left)).aedisjoint }
  have h := hfd.measure_eq_tsum univ
  simp only [vadd_set_univ, univ_inter] at h
  have hu : ν univ = volume B := by rw [ν, Measure.restrict_apply_univ]
  rw [hu] at h
  by_cases hc : ν (V ∩ B) = 0
  · rw [hc, tsum_zero] at h
    exact volume_B_pos.ne' h
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hc] at h
    exact volume_B_lt_top.ne h

end Vitali

theorem not_eLpNorm_one_eq :
    ¬ ∀ f : Phase → ℝ, eLpNorm f 1 volume = ∫⁻ z, ENNReal.ofReal |f z| := by
  rw [eLpNorm_one_eq_iff]
  intro h
  set W := Vitali.V ∩ Vitali.B
  have hle : ∀ z, ENNReal.ofReal |W.indicator (fun _ => (1 : ℝ)) z| ≤ Vitali.B.indicator 1 z := by
    intro z
    by_cases hz : z ∈ W
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz.2]; simp
    · rw [Set.indicator_of_notMem hz]; simp
  have hfin : (∫⁻ z, ENNReal.ofReal |W.indicator (fun _ => (1 : ℝ)) z|) ≠ ⊤ := by
    refine ne_top_of_le_ne_top Vitali.volume_B_lt_top.ne ?_
    calc _ ≤ ∫⁻ z, Vitali.B.indicator 1 z := lintegral_mono hle
      _ = _ := lintegral_indicator_one Vitali.measurableSet_B
  have hm := (h _ hfin).aemeasurable
  exact Vitali.not_nullMeasurableSet ((aemeasurable_indicator_const_iff (1 : ℝ)).1 hm)

lemma maxwellian_pos (v : Velocity) : 0 < maxwellian v := by
  unfold maxwellian; positivity

theorem relEnt_integrand_nonneg {a : ℝ} (ha : 0 ≤ a) (v : Velocity) :
    0 ≤ a * Real.log (a / maxwellian v) - a + maxwellian v := by
  have hM := maxwellian_pos v
  rcases ha.eq_or_lt with h | h
  · subst h; simp [hM.le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hM h)
    have h2 : Real.log (a / maxwellian v) = - Real.log (maxwellian v / a) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : a * (maxwellian v / a - 1) = maxwellian v - a := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 h.le]

lemma log_maxwellian (v : Velocity) :
    Real.log (maxwellian v) = -(3 / 2) * Real.log (2 * Real.pi) - ‖v‖ ^ 2 / 2 := by
  unfold maxwellian
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_rpow (by positivity)]
  ring

lemma abs_log_maxwellian_le (v : Velocity) :
    |Real.log (maxwellian v)| ≤ 3 / 2 * |Real.log (2 * Real.pi)| + ‖v‖ ^ 2 / 2 := by
  rw [log_maxwellian]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖v‖ ^ 2 / 2)]
  norm_num

lemma measurable_maxwellian : Measurable maxwellian := by
  unfold maxwellian; fun_prop

lemma integrable_maxwellian : Integrable maxwellian := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Velocity)
    (b := (1 / 2 : ℂ)) (by norm_num) 0 0).norm
  have h2 := h.const_mul ((2 * Real.pi) ^ (-(3 / 2 : ℝ)))
  refine h2.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [maxwellian, inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero]
  rw [Complex.norm_exp]
  congr 2
  simp only [Complex.neg_re, Complex.mul_re]
  norm_cast
  simp
  ring

lemma integrable_maxwellian_phase : Integrable (fun z : Phase => maxwellian z.2) :=
  integrable_maxwellian.comp_snd (volume : Measure Position)

section Datum

variable {f : Density} (hf : FiniteEntropyDatum f)
include hf

lemma aemeasurable_of_datum : AEMeasurable f := hf.2.1.aemeasurable

lemma integrable_moment_of_datum : Integrable (entropyMoment f) := hf.2.2

/-- Pointwise domination by the entropy moment, a.e. -/
lemma le_moment_ae {E : Type*} [Norm E] {g : Phase → E}
    (hg : ∀ z, 0 ≤ f z → ‖g z‖ ≤ entropyMoment f z) : ∀ᵐ z, ‖g z‖ ≤ entropyMoment f z := by
  filter_upwards [hf.1] with z hz using hg z hz

theorem integrable_of_datum : Integrable f := by
  refine hf.2.2.mono' hf.2.1 (le_moment_ae hf fun z hz => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg hz, entropyMoment]
  have : 0 ≤ ‖z.2‖ ^ 2 + |Real.log (f z)| := by positivity
  nlinarith

theorem integrable_energy_of_datum : Integrable (fun z : Phase => ‖z.2‖ ^ 2 * f z) := by
  refine hf.2.2.mono' ?_ (le_moment_ae hf fun z hz => ?_)
  · exact ((continuous_norm.comp continuous_snd).pow 2).aestronglyMeasurable.mul hf.2.1
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), entropyMoment]
    have : 0 ≤ 1 + |Real.log (f z)| := by positivity
    nlinarith

theorem integrable_momentum_of_datum : Integrable (fun z : Phase => f z • z.2) := by
  refine hf.2.2.mono' ?_ (le_moment_ae hf (g := fun z : Phase => f z • z.2) fun z hz => ?_)
  · exact hf.2.1.smul continuous_snd.aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz, entropyMoment]
    have h1 : ‖z.2‖ ≤ 1 + ‖z.2‖ ^ 2 + |Real.log (f z)| := by
      nlinarith [abs_nonneg (Real.log (f z)), sq_nonneg (‖z.2‖ - 1)]
    exact mul_le_mul_of_nonneg_left h1 hz

theorem integrable_relEnt_of_datum :
    Integrable (fun z : Phase => f z * Real.log (f z / maxwellian z.2) - f z + maxwellian z.2) := by
  set c : ℝ := 3 / 2 * |Real.log (2 * Real.pi)| with hcdef
  have hc : 0 ≤ c := by positivity
  have hbound := ((hf.2.2.const_mul (1 + c)).add integrable_maxwellian_phase)
  refine hbound.mono' ?_ ?_
  · have hm : AEMeasurable f := hf.2.1.aemeasurable
    have hM : Measurable (fun z : Phase => maxwellian z.2) := measurable_maxwellian.comp measurable_snd
    exact ((hm.mul (Real.measurable_log.comp_aemeasurable (hm.div hM.aemeasurable))).sub hm
      |>.add hM.aemeasurable).aestronglyMeasurable
  · filter_upwards [hf.1] with z hz
    have hM := maxwellian_pos z.2
    have hlog : |f z * Real.log (f z / maxwellian z.2)| ≤
        f z * (|Real.log (f z)| + c + ‖z.2‖ ^ 2 / 2) := by
      rcases hz.eq_or_lt with h | h
      · rw [← h]; simp
      · rw [abs_mul, abs_of_nonneg hz, Real.log_div h.ne' hM.ne']
        refine mul_le_mul_of_nonneg_left ?_ hz
        have := abs_log_maxwellian_le z.2
        have := abs_sub (Real.log (f z)) (Real.log (maxwellian z.2))
        rw [hcdef]
        linarith
    have hrel := relEnt_integrand_nonneg hz z.2
    rw [Real.norm_eq_abs, abs_of_nonneg hrel]
    show _ ≤ (1 + c) * entropyMoment f z + maxwellian z.2
    unfold entropyMoment
    have h1 := le_abs_self (f z * Real.log (f z / maxwellian z.2))
    have h2 : 0 ≤ f z * ‖z.2‖ ^ 2 := by positivity
    have h3 : 0 ≤ f z * |Real.log (f z)| := by positivity
    have h4 : 0 ≤ c * (f z * ‖z.2‖ ^ 2) := by positivity
    have h5 : 0 ≤ c * (f z * |Real.log (f z)|) := by positivity
    nlinarith

theorem ofReal_energy : ENNReal.ofReal (energy f) =
    ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (‖z.2‖ ^ 2) := by
  unfold energy
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_energy_of_datum hf)
    (by filter_upwards [hf.1] with z hz; positivity)]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (by positivity), mul_comm]

theorem ofReal_moment : ENNReal.ofReal (∫ z, entropyMoment f z) =
    ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f z)|) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.2.2
    (by filter_upwards [hf.1] with z hz; unfold entropyMoment; positivity)]
  refine lintegral_congr fun z => ?_
  rw [entropyMoment, ENNReal.ofReal_mul' (by positivity)]

theorem lintegral_moment_lt_top :
    ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f z)|) < ⊤ := by
  rw [← ofReal_moment hf]; exact ENNReal.ofReal_lt_top

theorem datum_rep (hb : BoundedVelocitySupport f) :
    ∃ g : Density, Measurable g ∧ (∀ z, 0 ≤ g z) ∧ (∃ R : ℝ, ∀ z : Phase, R < ‖z.2‖ → g z = 0) ∧
      g =ᵐ[volume] f := by
  obtain ⟨R, -, hR⟩ := hb
  set h := hf.2.1.mk f
  have hh : Measurable h := hf.2.1.stronglyMeasurable_mk.measurable
  have hS : MeasurableSet {z : Phase | ‖z.2‖ ≤ R} :=
    measurableSet_le (continuous_norm.comp continuous_snd).measurable measurable_const
  refine ⟨{z : Phase | ‖z.2‖ ≤ R}.indicator (fun z => max (h z) 0), ?_, ?_, ⟨R, ?_⟩, ?_⟩
  · exact (hh.max measurable_const).indicator hS
  · intro z; exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) z
  · intro z hz
    exact Set.indicator_of_notMem (by simpa using hz) _
  · filter_upwards [hf.2.1.ae_eq_mk, hf.1, hR] with z h1 h2 h3
    by_cases hz : ‖z.2‖ ≤ R
    · rw [Set.indicator_of_mem (by simpa using hz)]
      show max (hf.2.1.mk f z) 0 = f z
      rw [← h1, max_eq_left h2]
    · rw [Set.indicator_of_notMem (by simpa using hz), h3 (lt_of_not_ge hz)]

end Datum

#print axioms Mx_eq
#print axioms dlog_eq
#print axioms eLpNorm_one_eq_of_aesm
#print axioms eLpNorm_one_eq_iff
#print axioms not_eLpNorm_one_eq
#print axioms relEnt_integrand_nonneg
#print axioms integrable_of_datum
#print axioms integrable_energy_of_datum
#print axioms integrable_momentum_of_datum
#print axioms integrable_relEnt_of_datum
#print axioms ofReal_energy
#print axioms ofReal_moment
#print axioms lintegral_moment_lt_top
#print axioms datum_rep

end ClosureBz.Pieces
