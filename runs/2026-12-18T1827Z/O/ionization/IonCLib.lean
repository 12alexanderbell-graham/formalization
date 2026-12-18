import Mathlib
import OAI.Analysis.CoulombIonization.Main
import Readings.ionization
import Closure.IonFormBridge

/-!
# O150 reader C `ionization_main`, closed outright from OpenAI's library (run 2026-12-18T1827Z)

Copied from `runs/2026-12-03T2228Z/O/ionization/closure/ClosureIon.lean` (generic lemmas, frozen consequences,
positive-part normalization, reader C's closure section) and `runs/2026-12-04T2228Z/O/ionization/TFSetC.lean`
(`c_tfSetBridge`), with the import line changed from the comparator challenge `ComparatorChallenges.CoulombIonization`
to OpenAI's library `OAI.Analysis.CoulombIonization.Main` (the challenge and the library declare the same names and
cannot be imported together; the replay checks that the challenge's declarations are the library's). The definitions
`frozenFormSet`, `FrozenFormBounded`, `C_FormBridge`, `frozenTFSet`, `TFBounded` are the verbatim restatements in
`Closure.IonFormBridge`, where the three open bridges are proved. Result: `closure_C_ionization_main_outright`, reader
C's `ionization_main` with no hypothesis.
-/

namespace ClosureIonLib

open ClosureIonFormBridge
open MeasureTheory Filter Topology
open scoped ENNReal

/-! ## Generic lemmas -/

lemma coe_mono : Monotone ((↑) : ℝ → EReal) := fun _ _ h => EReal.coe_le_coe_iff.2 h

lemma ereal_sInf_coe {S : Set ℝ} (hne : S.Nonempty) (hb : BddBelow S) :
    sInf (((↑) : ℝ → EReal) '' S) = ((sInf S : ℝ) : EReal) :=
  (coe_mono.map_csInf_of_continuousAt continuous_coe_real_ereal.continuousAt hne hb).symm

lemma ereal_limsup_coe {ι : Type*} {F : Filter ι} [F.NeBot] {u : ι → ℝ} (h : limsup u F ≠ 0) :
    limsup (fun n => (u n : EReal)) F = ((limsup u F : ℝ) : EReal) := by
  have hb : IsBoundedUnder (· ≤ ·) F u := by
    by_contra hb; exact h (Real.limsup_of_not_isBoundedUnder hb)
  have hc : IsCoboundedUnder (· ≤ ·) F u := by
    by_contra hc; exact h (Real.limsup_of_not_isCoboundedUnder hc)
  exact (coe_mono.map_limsup_of_continuousAt u continuous_coe_real_ereal.continuousAt hb hc).symm

lemma ereal_liminf_coe {ι : Type*} {F : Filter ι} [F.NeBot] {u : ι → ℝ} (h : liminf u F ≠ 0) :
    liminf (fun n => (u n : EReal)) F = ((liminf u F : ℝ) : EReal) := by
  have hb : IsBoundedUnder (· ≥ ·) F u := by
    by_contra hb; exact h (Real.liminf_of_not_isBoundedUnder hb)
  have hc : IsCoboundedUnder (· ≥ ·) F u := by
    by_contra hc; exact h (Real.liminf_of_not_isCoboundedUnder hc)
  exact (coe_mono.map_liminf_of_continuousAt u continuous_coe_real_ereal.continuousAt hc hb).symm

/-- A real iterated `limsup` limit with a positive limit (the frozen form) gives the `EReal` one:
for large `m` the real `limsup` is not the junk `0`, hence it is the true one. -/
lemma iter_upper_transfer {u : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun m => limsup (u m) atTop / c m) atTop (𝓝 a)) :
    Tendsto (fun m => limsup (fun Z => (u m Z : EReal)) atTop * (((c m)⁻¹ : ℝ) : EReal))
      atTop (𝓝 (a : EReal)) := by
  have hev : ∀ᶠ m in atTop, limsup (u m) atTop ≠ 0 := by
    filter_upwards [h.eventually (lt_mem_nhds (half_lt_self ha))] with m hm h0
    rw [h0, zero_div] at hm; linarith
  refine (EReal.tendsto_coe.2 h).congr' ?_
  filter_upwards [hev] with m hm
  rw [ereal_limsup_coe hm, div_eq_mul_inv, EReal.coe_mul]

lemma iter_lower_transfer {u : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun m => liminf (u m) atTop / c m) atTop (𝓝 a)) :
    Tendsto (fun m => liminf (fun Z => (u m Z : EReal)) atTop * (((c m)⁻¹ : ℝ) : EReal))
      atTop (𝓝 (a : EReal)) := by
  have hev : ∀ᶠ m in atTop, liminf (u m) atTop ≠ 0 := by
    filter_upwards [h.eventually (lt_mem_nhds (half_lt_self ha))] with m hm h0
    rw [h0, zero_div] at hm; linarith
  refine (EReal.tendsto_coe.2 h).congr' ?_
  filter_upwards [hev] with m hm
  rw [ereal_liminf_coe hm, div_eq_mul_inv, EReal.coe_mul]

lemma limsup_div_const {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    limsup (fun Z => ((u Z / c : ℝ) : EReal)) atTop
      = limsup (fun Z => (u Z : EReal)) atTop * ((c⁻¹ : ℝ) : EReal) := by
  have : (fun Z => ((u Z / c : ℝ) : EReal)) = fun Z => ((c⁻¹ : ℝ) : EReal) * (u Z : EReal) := by
    funext Z; rw [div_eq_inv_mul, EReal.coe_mul]
  rw [this, EReal.limsup_const_mul_of_nonneg_of_ne_top, mul_comm]
  · exact EReal.coe_nonneg.2 (inv_nonneg.2 hc.le)
  · exact EReal.coe_ne_top _

lemma liminf_div_const {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    liminf (fun Z => ((u Z / c : ℝ) : EReal)) atTop
      = liminf (fun Z => (u Z : EReal)) atTop * ((c⁻¹ : ℝ) : EReal) := by
  have : (fun Z => ((u Z / c : ℝ) : EReal)) = fun Z => ((c⁻¹ : ℝ) : EReal) * (u Z : EReal) := by
    funext Z; rw [div_eq_inv_mul, EReal.coe_mul]
  rw [this, EReal.liminf_const_mul_of_nonneg_of_ne_top, mul_comm]
  · exact EReal.coe_nonneg.2 (inv_nonneg.2 hc.le)
  · exact EReal.coe_ne_top _

lemma limsup_const_mul_coe {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    limsup (fun n => ((c * u n : ℝ) : EReal)) atTop
      = (c : EReal) * limsup (fun n => (u n : EReal)) atTop := by
  simp_rw [EReal.coe_mul]
  exact EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc) (EReal.coe_ne_top _)

lemma liminf_const_mul_coe {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    liminf (fun n => ((c * u n : ℝ) : EReal)) atTop
      = (c : EReal) * liminf (fun n => (u n : EReal)) atTop := by
  simp_rw [EReal.coe_mul]
  exact EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc) (EReal.coe_ne_top _)

lemma map_subtype_gt (m : ℕ) : map (Subtype.val : {Z : ℕ // m < Z} → ℕ) atTop = atTop :=
  map_val_Ioi_atTop m

lemma limsup_subtype_gt {α : Type*} [CompleteLattice α] (f : ℕ → α) (m : ℕ) :
    limsup (fun Z : {Z : ℕ // m < Z} => f Z.1) atTop = limsup f atTop := by
  show limsSup (map (fun Z : {Z : ℕ // m < Z} => f Z.1) atTop) = limsSup (map f atTop)
  rw [← map_subtype_gt m, map_map]; rfl

lemma liminf_subtype_gt {α : Type*} [CompleteLattice α] (f : ℕ → α) (m : ℕ) :
    liminf (fun Z : {Z : ℕ // m < Z} => f Z.1) atTop = liminf f atTop := by
  show limsInf (map (fun Z : {Z : ℕ // m < Z} => f Z.1) atTop) = limsInf (map f atTop)
  rw [← map_subtype_gt m, map_map]; rfl

/-! ## Frozen statements: consequences and audit -/

open OAI.CoulombAtom in
/-- The frozen sequential joint limit gives the threshold form (thresholds on `m` and on `Z/m`
chosen before the pair). -/
lemma joint_eps {a : ℝ} (h : JointLimit a) :
    ∀ ε > 0, ∃ M K : ℝ, ∀ m Z : ℕ, 1 ≤ m → m < Z → M ≤ (m : ℝ) → K ≤ (Z : ℝ) / (m : ℝ) →
      |ionization m Z / (m : ℝ) ^ (7 / 3 : ℝ) - a| < ε := by
  intro ε hε
  by_contra hne
  push_neg at hne
  choose m Z h1 h2 hM hK hbad using fun j : ℕ => hne (j : ℝ) (j : ℝ)
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => (by exact_mod_cast hM j : j ≤ m j)) tendsto_id
  have hZ : Tendsto (fun j => (Z j : ℝ) / (m j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => hK j) tendsto_natCast_atTop_atTop
  have hlim := h m Z (fun j => ⟨h1 j, h2 j⟩) hm hZ
  obtain ⟨j, hj⟩ := (hlim.eventually (Metric.ball_mem_nhds a hε)).exists
  have hj' : |ionization (m j) (Z j) / (m j : ℝ) ^ (7 / 3 : ℝ) - a| < ε := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hj
  exact absurd (hbad j) (not_le.2 hj')

open OAI.CoulombAtom in
/-- Audit: the Thomas-Fermi constant of the frozen statement is unique. -/
theorem audit_tf_unique {a b : ℝ} (ha : TFCharacterization a) (hb : TFCharacterization b) :
    a = b := by
  have h := tendsto_nhds_unique (ha 1 one_pos) (hb 1 one_pos)
  simpa [Real.one_rpow] using h

open OAI.CoulombAtom in
/-- Audit: the frozen `IteratedLimits` uses Mathlib's real `limsup`/`liminf`, which are the junk `0`
for sequences not bounded on the relevant side. With `a > 0` this junk is excluded for large `m`:
the inner sequences are then bounded and cobounded on both sides, so the real `limsup`/`liminf`
are the true ones and the frozen statement is not weakened by the junk value. -/
theorem audit_iterated_genuine {a : ℝ} (ha : 0 < a) (h : IteratedLimits a) :
    ∀ᶠ m : ℕ in atTop,
      IsBoundedUnder (· ≤ ·) atTop (ionization m) ∧ IsCoboundedUnder (· ≤ ·) atTop (ionization m) ∧
      IsBoundedUnder (· ≥ ·) atTop (ionization m) ∧ IsCoboundedUnder (· ≥ ·) atTop (ionization m) := by
  have h1 : ∀ᶠ m : ℕ in atTop, limsup (ionization m) atTop ≠ 0 := by
    filter_upwards [h.1.eventually (lt_mem_nhds (half_lt_self ha))] with m hm h0
    rw [h0, zero_div] at hm; linarith
  have h2 : ∀ᶠ m : ℕ in atTop, liminf (ionization m) atTop ≠ 0 := by
    filter_upwards [h.2.eventually (lt_mem_nhds (half_lt_self ha))] with m hm h0
    rw [h0, zero_div] at hm; linarith
  filter_upwards [h1, h2] with m hm1 hm2
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hb; exact hm1 (Real.limsup_of_not_isBoundedUnder hb)
  · by_contra hb; exact hm1 (Real.limsup_of_not_isCoboundedUnder hb)
  · by_contra hb; exact hm2 (Real.liminf_of_not_isBoundedUnder hb)
  · by_contra hb; exact hm2 (Real.liminf_of_not_isCoboundedUnder hb)

open OAI.CoulombAtom in
/-- Audit: `ionization m Z` uses truncated subtraction `Z - m`; for `Z ≤ m` it is the junk
`- energy Z Z`. The joint limit only sees `m < Z` and the iterated limits only `Z → ∞`. -/
theorem audit_ionization_junk {m Z : ℕ} (h : Z ≤ m) :
    ionization m Z = - energy (Z : ℝ) Z := by
  unfold ionization
  rw [Nat.sub_eq_zero_of_le h]
  simp [energy]

-- (`audit_tfEnergy_neg` of the source file is not copied: it is an audit lemma no closure uses.)

/-! ## Thomas-Fermi: positive-part normalization (shared by readers A and B) -/

lemma toReal_five_thirds : ((5 / 3 : ℝ≥0∞)).toReal = (5 / 3 : ℝ) := by
  rw [ENNReal.toReal_div]; norm_num

lemma memLp53_iff {ρ : ReaderA.E3 → ℝ} (hρ : AEStronglyMeasurable ρ volume) (hnn : ∀ x, 0 ≤ ρ x) :
    MemLp ρ (5 / 3 : ℝ≥0∞) volume ↔ Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) volume := by
  rw [← integrable_norm_rpow_iff hρ (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num)),
    toReal_five_thirds]
  simp_rw [Real.norm_of_nonneg (hnn _)]

open OAI.CoulombAtom in
/-- For a frozen-admissible density, its positive part is pointwise nonnegative, in `L¹ ∩ L^{5/3}`,
frozen-admissible with the same mass, and has the same Thomas-Fermi value. -/
lemma posPart_admissible {M : ℝ} {ρ : Space → ℝ} (h : TFAdmissible M ρ) (Z : ℝ) :
    let ρ' : Space → ℝ := fun x => max (ρ x) 0
    (∀ x, 0 ≤ ρ' x) ∧ MemLp ρ' 1 volume ∧ MemLp ρ' (5 / 3 : ℝ≥0∞) volume ∧ TFAdmissible M ρ' ∧
      tfFunctional Z ρ' = tfFunctional Z ρ := by
  intro ρ'
  obtain ⟨hnn, hint, hmass, hk, hn, hr⟩ := h
  have hae : ρ' =ᵐ[volume] ρ := hnn.mono fun x hx => max_eq_left hx
  have hnn' : ∀ x, 0 ≤ ρ' x := fun x => le_max_right _ _
  have hint' : Integrable ρ' volume := hint.congr hae.symm
  have ek : (fun x => ρ' x ^ (5 / 3 : ℝ)) =ᵐ[volume] (fun x => ρ x ^ (5 / 3 : ℝ)) :=
    hae.mono fun x hx => by simp only [hx]
  have en : (fun x => ρ' x / ‖x‖) =ᵐ[volume] (fun x => ρ x / ‖x‖) :=
    hae.mono fun x hx => by simp only [hx]
  have h1 : ∀ᵐ p : Space × Space ∂(volume.prod volume), ρ' p.1 = ρ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hae
  have h2 : ∀ᵐ p : Space × Space ∂(volume.prod volume), ρ' p.2 = ρ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hae
  have er : directIntegrand ρ' =ᵐ[volume] directIntegrand ρ := by
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [directIntegrand, hp1, hp2]
  have hk' : Integrable (fun x => ρ' x ^ (5 / 3 : ℝ)) volume := hk.congr ek.symm
  refine ⟨hnn', memLp_one_iff_integrable.2 hint', (memLp53_iff hint'.aestronglyMeasurable hnn').2 hk',
    ⟨ae_of_all _ hnn', hint', by rw [integral_congr_ae hae, hmass], hk', hn.congr en.symm,
      hr.congr er.symm⟩, ?_⟩
  unfold tfFunctional
  rw [integral_congr_ae ek, integral_congr_ae en, integral_congr_ae er]

section ReaderCClosure
open OAI.CoulombAtom

/-- Open bridge (c), measure-theoretic: reader C's Thomas-Fermi value set (`lintegral`s with
finiteness, mass as `ofReal`) equals the frozen one for `M ≥ 0`. Provable (`ofReal` of a Bochner
integral of a nonnegative integrable function is its `lintegral`; Tonelli for the double integral;
positive-part normalization as in `posPart_admissible`). -/
def C_TFSetBridge : Prop :=
  ∀ Z M : ℝ, 0 ≤ M → ReaderC.tfValues Z M = frozenTFSet Z M

lemma energyE_C (hB : C_FormBridge) (hF : FrozenFormBounded) (Z N : ℕ) (hN : 1 ≤ N) :
    ReaderC.energyE Z N = ((energy (Z : ℝ) N : ℝ) : EReal) := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨hne, hbdd⟩ := hF Z N hN
  unfold ReaderC.energyE energy
  rw [if_neg hN0, if_neg hN0, hB Z N hN]
  exact ereal_sInf_coe hne hbdd

lemma ionI_C (hB : C_FormBridge) (hF : FrozenFormBounded) {m Z : ℕ} (h1 : 1 ≤ m) (h2 : m < Z) :
    ReaderC.ionI m Z = ((ionization m Z : ℝ) : EReal) := by
  unfold ReaderC.ionI ionization
  rw [energyE_C hB hF Z (Z - m) (by omega), energyE_C hB hF Z Z (by omega), ← EReal.coe_sub]

lemma tfE_C (hT : C_TFSetBridge) (hb : TFBounded) (Z M : ℝ) (hM : 0 ≤ M) :
    ReaderC.tfE Z M = ((tfEnergy Z M : ℝ) : EReal) := by
  obtain ⟨hne, hbdd⟩ := hb Z M hM
  unfold ReaderC.tfE
  rw [hT Z M hM]
  exact ereal_sInf_coe hne hbdd

theorem closure_C_ionization_main (hB : C_FormBridge) (hF : FrozenFormBounded)
    (hT : C_TFSetBridge) (hb : TFBounded) :
    type_of% @ReaderC.ionization_main := by
  obtain ⟨a, ha, hTF, hJ, hI⟩ := generalized_ionization
  refine ⟨a, ha, ?_, ?_, ?_, ?_⟩
  · intro m hm
    refine (EReal.tendsto_coe.2 (hTF m hm)).congr' ?_
    filter_upwards [eventually_ge_atTop m] with Z hZ
    unfold ReaderC.tfI tfIonization
    rw [tfE_C hT hb Z (Z - m) (by linarith), tfE_C hT hb Z Z (by linarith), EReal.coe_sub]
  · intro U hU
    have hU' : ((↑) : ℝ → EReal) ⁻¹' U ∈ 𝓝 a :=
      continuous_coe_real_ereal.continuousAt.preimage_mem_nhds hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'
    obtain ⟨M, K, hMK⟩ := joint_eps hJ ε hε
    refine ⟨⌈M⌉₊, K, fun m Z h1 hM h2 hK => ?_⟩
    rw [ionI_C hB hF h1 h2, ← EReal.coe_mul, ← div_eq_mul_inv]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact hMK m Z h1 h2 ((Nat.le_ceil M).trans (by exact_mod_cast hM)) hK
  · refine (iter_upper_transfer ha hI.1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    unfold ReaderC.innerLimsup
    rw [limsup_subtype_gt (fun Z => ReaderC.ionI m Z) m]
    congr 1
    refine limsup_congr ?_
    filter_upwards [eventually_gt_atTop m] with Z hZ
    rw [ionI_C hB hF hm hZ]
  · refine (iter_lower_transfer ha hI.2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    unfold ReaderC.innerLiminf
    rw [liminf_subtype_gt (fun Z => ReaderC.ionI m Z) m]
    congr 1
    refine liminf_congr ?_
    filter_upwards [eventually_gt_atTop m] with Z hZ
    rw [ionI_C hB hF hm hZ]

end ReaderCClosure



/-! ## From `TFSetC.lean` (run 2026-12-04T2228Z), verbatim apart from the namespace prefix -/

section TFSet
open OAI.CoulombAtom
lemma fin_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hnn : ∀ x, 0 ≤ f x)
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ ↔ Integrable f μ := by
  rw [Integrable, hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
  simp [hf]

lemma int_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hnn : ∀ x, 0 ≤ f x)
    (hf : AEStronglyMeasurable f μ) :
    ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hf

/-- For an everywhere nonnegative, a.e. measurable density: the four integrands of the two functionals. -/
structure Facts (ρ : Space → ℝ) : Prop where
  kin_meas : AEStronglyMeasurable (fun x => ρ x ^ (5 / 3 : ℝ)) volume
  nuc_meas : AEStronglyMeasurable (fun x => ρ x / ‖x‖) volume
  dir_meas : AEStronglyMeasurable (directIntegrand ρ) volume
  nuc_eq : ∀ x, ENNReal.ofReal (ρ x / ‖x‖) = ENNReal.ofReal (ρ x) * ENNReal.ofReal (‖x‖⁻¹)
  dir_eq : (∫⁻ p, ENNReal.ofReal (directIntegrand ρ p)) =
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x * ρ y * ‖x - y‖⁻¹)

lemma facts {ρ : Space → ℝ} (hnn : ∀ x, 0 ≤ ρ x) (hm : AEStronglyMeasurable ρ volume) : Facts ρ := by
  have hma := hm.aemeasurable
  have hdm : AEMeasurable (directIntegrand ρ) (volume : Measure (Space × Space)) := by
    rw [Measure.volume_eq_prod]
    unfold directIntegrand
    exact ((hma.comp_fst).mul (hma.comp_snd)).div
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.aemeasurable
  refine ⟨(hma.pow_const _).aestronglyMeasurable,
    (hma.div continuous_norm.measurable.aemeasurable).aestronglyMeasurable, hdm.aestronglyMeasurable,
    fun x => by rw [div_eq_mul_inv, ENNReal.ofReal_mul (hnn x)], ?_⟩
  rw [Measure.volume_eq_prod, lintegral_prod _ hdm.ennreal_ofReal]
  rfl

lemma dir_nonneg {ρ : Space → ℝ} (hnn : ∀ x, 0 ≤ ρ x) (p : Space × Space) : 0 ≤ directIntegrand ρ p :=
  div_nonneg (mul_nonneg (hnn _) (hnn _)) (norm_nonneg _)

lemma nuc_nonneg {ρ : Space → ℝ} (hnn : ∀ x, 0 ≤ ρ x) (x : Space) : 0 ≤ ρ x / ‖x‖ :=
  div_nonneg (hnn x) (norm_nonneg _)

lemma kin_nonneg {ρ : Space → ℝ} (hnn : ∀ x, 0 ≤ ρ x) (x : Space) : 0 ≤ ρ x ^ (5 / 3 : ℝ) :=
  Real.rpow_nonneg (hnn x) _

lemma tcoef_eq : ReaderC.Tcoef = tfKinetic := rfl

/-- For an everywhere nonnegative density in `L¹`, reader C's value is the frozen functional. -/
lemma value_eq {ρ : Space → ℝ} (hnn : ∀ x, 0 ≤ ρ x) (hm : AEStronglyMeasurable ρ volume) (Z : ℝ) :
    ReaderC.tfValue Z ρ = tfFunctional Z ρ := by
  have F := facts hnn hm
  unfold ReaderC.tfValue tfFunctional
  rw [tcoef_eq, int_eq (kin_nonneg hnn) F.kin_meas, int_eq (nuc_nonneg hnn) F.nuc_meas,
    int_eq (dir_nonneg hnn) F.dir_meas]
  simp_rw [F.nuc_eq]
  rw [F.dir_eq]

/-- For an everywhere nonnegative density in `L¹ ∩ L^{5/3}`, reader C's admissibility is the frozen one. -/
lemma adm_iff {ρ : Space → ℝ} (hnn : ∀ x, 0 ≤ ρ x) (h1 : MemLp ρ 1 volume)
    (h53 : MemLp ρ (5 / 3 : ℝ≥0∞) volume) {M : ℝ} (hM : 0 ≤ M) :
    ReaderC.TFAdmissible M ρ ↔ TFAdmissible M ρ := by
  have hm := h1.aestronglyMeasurable
  have F := facts hnn hm
  have hint : Integrable ρ volume := memLp_one_iff_integrable.1 h1
  have hmass : (∫⁻ x, ENNReal.ofReal (ρ x)) = ENNReal.ofReal M ↔ ∫ x, ρ x = M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) hM
  have hk : (∫⁻ x, ENNReal.ofReal (ρ x ^ (5 / 3 : ℝ))) < ⊤ ↔ Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) :=
    fin_iff (kin_nonneg hnn) F.kin_meas
  have hn : (∫⁻ x, ENNReal.ofReal (ρ x) * ENNReal.ofReal (‖x‖⁻¹)) < ⊤ ↔ Integrable (fun x => ρ x / ‖x‖) := by
    rw [← fin_iff (nuc_nonneg hnn) F.nuc_meas]
    simp_rw [F.nuc_eq]
  have hr : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x * ρ y * ‖x - y‖⁻¹)) < ⊤ ↔ Integrable (directIntegrand ρ) := by
    rw [← fin_iff (dir_nonneg hnn) F.dir_meas, F.dir_eq]
  unfold ReaderC.TFAdmissible TFAdmissible
  rw [hmass, hk, hn, hr]
  constructor
  · rintro ⟨-, -, -, -, hM', hk', hn', hr'⟩
    exact ⟨ae_of_all _ hnn, hint, hM', hk', hn', hr'⟩
  · rintro ⟨-, -, hM', hk', hn', hr'⟩
    exact ⟨hM, hnn, h1, h53, hM', hk', hn', hr'⟩

theorem c_tfSetBridge : C_TFSetBridge := by
  intro Z M hM
  unfold ReaderC.tfValues frozenTFSet
  ext e
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hρ' := hρ
    obtain ⟨-, hnn, h1, h53, -⟩ := hρ'
    exact ⟨ρ, (adm_iff hnn h1 h53 hM).1 hρ, (value_eq hnn h1.aestronglyMeasurable Z).symm⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hnn', h1', h53', hadm', hval⟩ := posPart_admissible hρ Z
    refine ⟨_, (adm_iff hnn' h1' h53' hM).2 hadm', ?_⟩
    rw [value_eq hnn' h1'.aestronglyMeasurable Z, hval]
end TFSet

/-- Reader C's `ionization_main` (O150, Theorem thm:main with the constant), closed outright: OpenAI's frozen
`generalized_ionization` and the four bridges, all proved. -/
theorem closure_C_ionization_main_outright : type_of% @ReaderC.ionization_main :=
  closure_C_ionization_main c_formBridge frozenFormBounded c_tfSetBridge tfBounded

end ClosureIonLib

#print axioms ClosureIonLib.closure_C_ionization_main_outright
