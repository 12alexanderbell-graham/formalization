import Readings.ionization
import ComparatorChallenges.CoulombIonization
import ComparatorChallenges.CoulombRadii

/-!
# Closure of family `ionization` (target O, O150; run 2026-12-03T2228Z)

Frozen statements: `OAI.CoulombAtom.generalized_ionization` (CoulombIonization) and
`OAI.NeutralAtom.generalized_outer_radii` (CoulombRadii). Scope document 263.

## Main finding: a parse defect in readers A and B

`∫ x, body` parses `body` at precedence 60, so `T * ∫ x, f x - Z * ∫ x, g x + c` is
`T * ∫ x, (f x - Z * ∫ x, (g x + c))`. Checked by `rfl` (`TF_A_parse`, `calT_B_parse`,
`energy_A_parse`, `formValue_B_parse`): reader A's `TF` and `energy`, reader B's `calT` and
`Radii.formValue` have this shape. On a space of infinite measure the outer integrand is
"integrable function plus a constant", whose Bochner integral is the integral of the function or
the junk `0` (`integral_add_const_cases`). Consequences, proved:
* reader A's and reader B's Thomas-Fermi energies are identically `0` (`TFEnergy_A_zero`,
  `ETF_B_zero`: values are `≥ 0`, dilations `t³ ρ(t x)` keep the admissible class and the mass and
  give values `≤ T t² ∫ρ^{5/3}`); hence reader A's `IsTFConstant` is unsatisfiable
  (`A_not_TFConstant`) and reader B's holds exactly at `a = 0` (`B_TFConstant_iff`);
* reader A's ground energies are `≥ 0` (`groundEnergy_A_nonneg`), so the previous writer's
  bridge `A_CoreBridge` (reader A's `groundEnergy = ` frozen `energy`) was FALSE and is removed;
* reader B's closed form is `≥ 0` on every state with an `L²` weak gradient
  (`formValue_B_nonneg`), so reader B's ground-state class (form value `= E0 < 0`) is empty
  modulo `B_E0Neg` (`B_ground_vacuous`).
Reader C's definitions and the frozen definitions do not have the defect (checked by `rfl` against
fully parenthesized forms in a scratch file).

## Links (reading → status; frozen theorem; named Props)
* A `reading_joint_limit`, `reading_iterated_upper`, `reading_iterated_lower`: (b) refuted outright
  (`refute_A_*`; no Prop, no frozen theorem).
* A `reading_radii_limsup/liminf`: (c) via `generalized_outer_radii` modulo `A_GroundToFrozen`,
  `A_RadiusBridge` (`closure_A_radii_*`).
* B `readingTFConstantExists`, `readingJointLimit`: (b) refuted outright (`refute_B_*`).
* B `readingIteratedUpper/Lower`: (b) refuted modulo the true `B_CoreBridge`, using
  `generalized_ionization` (`refute_B_Iterated*`: the only admissible `a` is `0`, the frozen limit
  is `a_TF > 0`).
* B `readingRadiiLimsup/Liminf`: (c) modulo `B_E0Neg`, vacuously (`closure_B_Radii*`): the
  reading is degenerate, no reader-B ground state exists.
* C `ionization_main`: (c) via `generalized_ionization` modulo `C_FormBridge`, `FrozenFormBounded`,
  `C_TFSetBridge`, `TFBounded` (`closure_C_ionization_main`).
* C `radii_main`: (c) via `generalized_outer_radii` modulo `C_GroundToFrozen`, `C_RadiusBridge`
  (`closure_C_radii_main`).
The corrected reader-A Thomas-Fermi set (same class, parenthesized functional) is the frozen one
(`tfSet_A_corrected`).

## Auditor lemmas on the frozen statements
`audit_largeCharge` (the filter is `atTop`), `audit_iterated_genuine` (the real `limsup`/`liminf`
junk is excluded for large `m` by `a > 0`), `audit_ionization_junk` (truncated `Z - m` for `Z ≤ m`,
never seen), `audit_tfEnergy_neg` (`sInf ∅` junk at negative mass, never seen), `audit_tf_unique`
(the Thomas-Fermi constant is unique), `joint_eps` (the sequential joint limit gives the
threshold form).
-/

namespace ClosureIonization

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

open OAI.CoulombAtom in
/-- Audit: for negative mass the Thomas-Fermi admissible set is empty and `tfEnergy` is the junk
`0` (`sInf ∅`); never seen, since `Z - m → ∞`. -/
theorem audit_tfEnergy_neg (Z : ℝ) {M : ℝ} (hM : M < 0) : tfEnergy Z M = 0 := by
  unfold tfEnergy
  convert Real.sInf_empty
  ext e
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ρ, ⟨hnn, -, hmass, -⟩, -⟩
  have := integral_nonneg_of_ae hnn
  rw [hmass] at this
  linarith

/-- Audit: the filter `largeCharge m` of the frozen radii statement is just `atTop`. -/
theorem audit_largeCharge (m : ℕ) : OAI.NeutralAtom.largeCharge m = atTop := by
  unfold OAI.NeutralAtom.largeCharge
  refine inf_eq_left.2 (le_principal_iff.2 ?_)
  exact mem_atTop_sets.2 ⟨m, fun N hN => Nat.lt_succ_of_le hN⟩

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

/-! ## Parse audit: integral binders that swallow the rest of a definition

`∫ x, body` parses `body` at precedence 60, so `T * ∫ x, f x - Z * ∫ x, g x + c` is
`T * ∫ x, (f x - Z * ∫ x, (g x + c))`. Reader A's `TF` and `energy`, and reader B's `calT` and
`Radii.formValue`, are of this shape (checked by `rfl` below). On a space of infinite measure the
outer integrand is then "integrable function plus a constant", whose Bochner integral is the
integral of the function when the constant is `0` and the junk `0` otherwise. -/

lemma integral_add_const_cases {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ = ⊤) {F f : α → ℝ} {c : ℝ} (hf : Integrable f μ)
    (hF : ∀ x, F x = f x + c) :
    (∫ x, F x ∂μ) = ∫ x, f x ∂μ ∨ (∫ x, F x ∂μ) = 0 := by
  by_cases h : Integrable F μ
  · left
    have hc : Integrable (fun _ : α => c) μ :=
      (h.sub hf).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply, hF]; ring)
    rcases integrable_const_iff.1 hc with hc | hc
    · exact integral_congr_ae (ae_of_all _ fun x => by simp only [hF, hc, add_zero])
    · haveI := hc
      exact absurd hμ (measure_ne_top μ Set.univ)
  · right
    exact integral_undef h

lemma integral_add_const_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ = ⊤) {F f : α → ℝ} {c : ℝ} (hf : Integrable f μ)
    (hF : ∀ x, F x = f x + c) (h0 : 0 ≤ ∫ x, f x ∂μ) :
    0 ≤ (∫ x, F x ∂μ) ∧ (∫ x, F x ∂μ) ≤ ∫ x, f x ∂μ := by
  rcases integral_add_const_cases hμ hf hF with h | h
  · rw [h]; exact ⟨h0, le_rfl⟩
  · rw [h]; exact ⟨le_rfl, h0⟩

lemma volume_univ_E3 : (volume : Measure OAI.CoulombAtom.Space) Set.univ = ⊤ :=
  measure_univ_of_isAddLeftInvariant _

lemma volume_univ_conf (n : ℕ) :
    (volume : Measure (Fin (n + 1) → OAI.CoulombAtom.Space)) Set.univ = ⊤ :=
  measure_univ_of_isAddLeftInvariant _

/-- If every value is `≥ 0` and, once the set is nonempty, there are values `≤ C t²` for every
`t > 0`, the real infimum is `0` (also for the empty set, by the junk `sInf ∅ = 0`). -/
lemma sInf_eq_zero_of_scaling {S : Set ℝ} (hlow : ∀ e ∈ S, 0 ≤ e)
    (hsc : S.Nonempty → ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∃ e ∈ S, e ≤ C * t ^ 2) : sInf S = 0 := by
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, Real.sInf_empty]
  obtain ⟨C, hC⟩ := hsc hne
  refine le_antisymm ?_ (Real.sInf_nonneg hlow)
  have hT : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝 0) (𝓝 (C * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto (0 : ℝ)
    rw [show C * (0 : ℝ) ^ 2 = 0 by ring] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨e, he, hle⟩ := hC t ht
  exact (csInf_le ⟨0, hlow⟩ he).trans hle

section Dilation
open OAI.CoulombAtom

instance : Measure.IsAddHaarMeasure (volume : Measure (Space × Space)) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The mass-preserving dilation `ρ_t(x) = t³ ρ(t x)`. -/
def dil (t : ℝ) (ρ : Space → ℝ) : Space → ℝ := fun x => t ^ 3 * ρ (t • x)

lemma integral_comp_smul_E3 (f : Space → ℝ) (t : ℝ) :
    ∫ x, f (t • x) = |(t ^ 3)⁻¹| * ∫ x, f x := by
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul]

lemma rpow53_pow3 {t : ℝ} (ht : 0 < t) : (t ^ 3) ^ ((5 : ℝ) / 3) = t ^ 5 := by
  rw [show (t ^ 3 : ℝ) = t ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_mul ht.le,
    show ((3 : ℕ) : ℝ) * (5 / 3) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma dil_props {ρ : Space → ℝ} (hnn : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ)
    (hk : Integrable (fun x => ρ x ^ ((5 : ℝ) / 3))) {t : ℝ} (ht : 0 < t) :
    (∀ x, 0 ≤ dil t ρ x) ∧ Integrable (dil t ρ) ∧ (∫ x, dil t ρ x) = ∫ x, ρ x ∧
      Integrable (fun x => dil t ρ x ^ ((5 : ℝ) / 3)) ∧
      (∫ x, dil t ρ x ^ ((5 : ℝ) / 3)) = t ^ 2 * ∫ x, ρ x ^ ((5 : ℝ) / 3) := by
  have htne : t ≠ 0 := ht.ne'
  have ht3 : 0 < t ^ 3 := pow_pos ht 3
  have habs : |(t ^ 3)⁻¹| = (t ^ 3)⁻¹ := abs_of_pos (inv_pos.2 ht3)
  have hpt : ∀ x, dil t ρ x ^ ((5 : ℝ) / 3) = t ^ 5 * ρ (t • x) ^ ((5 : ℝ) / 3) := fun x => by
    unfold dil; rw [Real.mul_rpow ht3.le (hnn _), rpow53_pow3 ht]
  refine ⟨fun x => mul_nonneg ht3.le (hnn _), (h1.comp_smul htne).const_mul _, ?_, ?_, ?_⟩
  · unfold dil
    rw [integral_const_mul, integral_comp_smul_E3, habs, ← mul_assoc, mul_inv_cancel₀ ht3.ne',
      one_mul]
  · simp_rw [hpt]
    exact (hk.comp_smul htne).const_mul _
  · simp_rw [hpt]
    have hc := integral_comp_smul_E3 (fun y => ρ y ^ ((5 : ℝ) / 3)) t
    try simp only at hc
    have h52 : t ^ 5 * (t ^ 3)⁻¹ = t ^ 2 := by
      rw [show t ^ 5 = t ^ 2 * t ^ 3 by ring, mul_assoc, mul_inv_cancel₀ ht3.ne', mul_one]
    rw [integral_const_mul, hc, habs, ← mul_assoc, h52]

end Dilation

/-! ## Reader A -/

section ReaderAClosure
open OAI.CoulombAtom

/-- Reader A's middle constant (the binder of the nuclear integral swallows the repulsion). -/
noncomputable def J_A (ρ : ReaderA.E3 → ℝ) : ℝ :=
  ∫ x, (ρ x / ‖x‖ + (1 / 2) * ∫ p : ReaderA.E3 × ReaderA.E3, ρ p.1 * ρ p.2 / ‖p.1 - p.2‖)

/-- Parse audit of reader A's Thomas-Fermi functional (holds by `rfl`). -/
lemma TF_A_parse (Z : ℝ) (ρ : ReaderA.E3 → ℝ) : ReaderA.Ionization.TF Z ρ =
    ReaderA.Ionization.Tcoef * ∫ x, (ρ x ^ ((5 : ℝ) / 3) - Z * J_A ρ) := rfl

lemma Tcoef_A_pos : 0 < ReaderA.Ionization.Tcoef := by
  unfold ReaderA.Ionization.Tcoef; positivity

lemma TF_A_bounds (Z : ℝ) {ρ : ReaderA.E3 → ℝ} (hnn : ∀ x, 0 ≤ ρ x)
    (hk : Integrable (fun x => ρ x ^ ((5 : ℝ) / 3))) :
    0 ≤ ReaderA.Ionization.TF Z ρ ∧
      ReaderA.Ionization.TF Z ρ ≤ ReaderA.Ionization.Tcoef * ∫ x, ρ x ^ ((5 : ℝ) / 3) := by
  have h0 : 0 ≤ ∫ x, ρ x ^ ((5 : ℝ) / 3) := integral_nonneg fun x => Real.rpow_nonneg (hnn x) _
  obtain ⟨h1, h2⟩ := integral_add_const_bounds volume_univ_E3 hk (c := -(Z * J_A ρ))
    (F := fun x => ρ x ^ ((5 : ℝ) / 3) - Z * J_A ρ) (fun x => sub_eq_add_neg _ _) h0
  rw [TF_A_parse]
  exact ⟨mul_nonneg Tcoef_A_pos.le h1, mul_le_mul_of_nonneg_left h2 Tcoef_A_pos.le⟩

lemma dil_TFAdmissible_A {ρ : Space → ℝ} (h : ReaderA.Ionization.IsTFAdmissible ρ) {t : ℝ}
    (ht : 0 < t) : ReaderA.Ionization.IsTFAdmissible (dil t ρ) := by
  obtain ⟨hnn, h1, -, hk, hn, hr⟩ := h
  obtain ⟨hnn', h1', -, hk', -⟩ := dil_props hnn (memLp_one_iff_integrable.1 h1) hk ht
  have htne : t ≠ 0 := ht.ne'
  refine ⟨hnn', memLp_one_iff_integrable.2 h1',
    (memLp53_iff h1'.aestronglyMeasurable hnn').2 hk', hk', ?_, ?_⟩
  · refine ((hn.comp_smul htne).const_mul (t ^ 4)).congr (ae_of_all _ fun x => ?_)
    simp only [dil, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rcases eq_or_ne ‖x‖ 0 with hx | hx
    · simp [hx]
    · first | (field_simp; done) | (field_simp; ring)
  · refine ((hr.comp_smul htne).const_mul (t ^ 7)).congr (ae_of_all _ fun p => ?_)
    simp only [dil, Prod.smul_fst, Prod.smul_snd, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    rcases eq_or_ne ‖p.1 - p.2‖ 0 with hx | hx
    · simp [hx]
    · first | (field_simp; done) | (field_simp; ring)

/-- Reader A's Thomas-Fermi energy is identically `0` (values `≥ 0` by the parse; dilations of
any admissible density give values `≤ T t² ∫ρ^{5/3}`; the empty set gives the junk `0`). -/
theorem TFEnergy_A_zero (Z N : ℝ) : ReaderA.Ionization.TFEnergy Z N = 0 := by
  unfold ReaderA.Ionization.TFEnergy
  apply sInf_eq_zero_of_scaling
  · rintro e ⟨ρ, hρ, -, rfl⟩
    exact (TF_A_bounds Z hρ.nonneg hρ.int_kin).1
  · rintro ⟨-, ρ, hρ, hN, -⟩
    refine ⟨ReaderA.Ionization.Tcoef * ∫ x, ρ x ^ ((5 : ℝ) / 3), fun t ht => ?_⟩
    obtain ⟨-, -, hmass, -, hk⟩ :=
      dil_props hρ.nonneg (memLp_one_iff_integrable.1 hρ.memL1) hρ.int_kin ht
    have hadm := dil_TFAdmissible_A hρ ht
    refine ⟨_, ⟨dil t ρ, hadm, hmass.trans hN, rfl⟩, ?_⟩
    calc ReaderA.Ionization.TF Z (dil t ρ)
        ≤ ReaderA.Ionization.Tcoef * ∫ x, dil t ρ x ^ ((5 : ℝ) / 3) :=
          (TF_A_bounds Z hadm.nonneg hadm.int_kin).2
      _ = _ := by rw [hk]; ring

/-- Reader A's `IsTFConstant` is unsatisfiable: `TFIon ≡ 0`, so the limit `a · 1^{7/3}` is `0`,
against `0 < a`. -/
theorem A_not_TFConstant (a : ℝ) : ¬ ReaderA.Ionization.IsTFConstant a := by
  rintro ⟨ha, h⟩
  have h1 := h 1 one_pos
  simp only [ReaderA.Ionization.TFIon, TFEnergy_A_zero, sub_self, Real.one_rpow, mul_one] at h1
  have := tendsto_nhds_unique tendsto_const_nhds h1
  linarith

/-- (b) Reader A's `eq:joint-limit` is false as written. -/
theorem refute_A_joint_limit : ¬ type_of% @ReaderA.Ionization.reading_joint_limit := by
  rintro ⟨a, ha, -⟩
  exact A_not_TFConstant a ha

/-- (b) Reader A's `eq:iterated-upper` is false as written. -/
theorem refute_A_iterated_upper : ¬ type_of% @ReaderA.Ionization.reading_iterated_upper := by
  rintro ⟨a, ha, -⟩
  exact A_not_TFConstant a ha

/-- (b) Reader A's `eq:iterated-lower` is false as written. -/
theorem refute_A_iterated_lower : ¬ type_of% @ReaderA.Ionization.reading_iterated_lower := by
  rintro ⟨a, ha, -⟩
  exact A_not_TFConstant a ha

/-- Reader A's energy form has the same parse defect: the binder of the kinetic integral swallows
the Coulomb terms. Its middle constant: -/
noncomputable def C_A {N : ℕ} (Z : ℕ) (ψ : ReaderA.WaveFn N) : ℝ :=
  ∑ σ, ∑ i, ∫ x, ((Z : ℝ) * ‖x i‖⁻¹ * ‖ψ x σ‖ ^ 2
    + ∑ σ, ∑ p ∈ ReaderA.pairs N, ∫ x, ‖x p.1 - x p.2‖⁻¹ * ‖ψ x σ‖ ^ 2)

lemma energy_A_parse {N : ℕ} (Z : ℕ) (ψ : ReaderA.WaveFn N) :
    ReaderA.Ionization.energy Z ψ =
      (1 / 2) * ∑ σ, ∑ i, ∫ x, (ReaderA.gradSq ψ σ i x - C_A Z ψ) := rfl

/-- Reader A's ground energies are `≥ 0` (so `A_CoreBridge` of the previous writer,
`groundEnergy Z N = energy Z N`, is false: the frozen `E_Z(N)` is negative for `Z, N ≥ 1`). -/
theorem groundEnergy_A_nonneg (Z N : ℕ) : 0 ≤ ReaderA.Ionization.groundEnergy Z N := by
  unfold ReaderA.Ionization.groundEnergy
  split_ifs with hN
  · exact le_rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  refine Real.sInf_nonneg ?_
  rintro e ⟨ψ, hψ, rfl⟩
  rw [energy_A_parse]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ => ?_)
  have hg0 : ∀ x, 0 ≤ ReaderA.gradSq ψ σ i x := fun x =>
    Finset.sum_nonneg fun a _ => by positivity
  exact (integral_add_const_bounds (volume_univ_conf n) (hψ.int_kin σ i) (c := -C_A Z ψ)
    (F := fun x => ReaderA.gradSq ψ σ i x - C_A Z ψ) (fun x => sub_eq_add_neg _ _)
    (integral_nonneg hg0)).1

/-- The corrected reading (same admissible class, functional parenthesized as the text means)
has the frozen value set. -/
lemma tfSet_A_corrected (Z N : ℝ) :
    {e : ℝ | ∃ ρ : ReaderA.E3 → ℝ, ReaderA.Ionization.IsTFAdmissible ρ ∧ ∫ x, ρ x = N ∧
        tfFunctional Z ρ = e}
      = {e | ∃ ρ : Space → ℝ, TFAdmissible N ρ ∧ tfFunctional Z ρ = e} := by
  ext e
  constructor
  · rintro ⟨ρ, ⟨hnn, h1, _, hk, hn, hr⟩, hN, rfl⟩
    exact ⟨ρ, ⟨ae_of_all _ hnn, memLp_one_iff_integrable.1 h1, hN, hk, hn, hr⟩, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hnn', h1', h53', ⟨-, -, hmass', hk', hn', hr'⟩, hval⟩ := posPart_admissible hρ Z
    exact ⟨_, ⟨hnn', h1', h53', hk', hn', hr'⟩, hmass', hval⟩

end ReaderAClosure

section ReaderARadii
open OAI.NeutralAtom

/-- Open bridge (c): a reader-A ground state (normalized, pointwise antisymmetric `L²` function
satisfying `H_Z Ψ = E Ψ` against all `C_c^∞` test functions, with `E` below the form on the
antisymmetric core) is a frozen normalized ground state (it has a weak gradient in `L²`, finite
Coulomb terms, and minimizes the frozen form). True: `H_Z` is essentially self-adjoint on `C_c^∞`
(Kato), so `Ψ ∈ D(H_Z) ⊂ H¹`, `⟨Ψ, H_Z Ψ⟩ = E ≤` the form on the core, hence on the form domain
(density). Reader A's radii definitions (`H`, `inner`, `potential`, `IsGroundState`) do not have the
parse defect of its energy section (checked). Refutation attempts: `Z = 1` (no pairs; hydrogen
ground state is an eigenfunction, `E = -1/2`), non-antisymmetric tests in the eigen-equation
(harmless: `H` commutes with permutations), the `‖0‖⁻¹ = 0` convention (null sets),
integrability of `conj Ψ · H φ` (`|y|⁻¹ ∈ L²_loc(ℝ³)`, so `H φ ∈ L²`). Missing in Mathlib: Kato's
theorem, Hardy's inequality, the density. -/
def A_GroundToFrozen : Prop :=
  ∀ (n : ℕ) (Ψ : ReaderA.WaveFn (n + 1)), ReaderA.Radii.IsGroundState (n + 1) Ψ →
    IsNormalizedGroundState (n + 1) (fun s x => Ψ x s)

/-- Open bridge (c), measure-theoretic: for a reader-A ground state, reader A's radius (density as a
`lintegral` over the index set `{i // i.val ≠ 0}`, exterior mass compared in `ℝ≥0∞`) equals the
frozen radius (Bochner integrals over `Fin n`, `Fin.cons`). Provable: `Fin n ≃ {i // i.val ≠ 0}`
is measure preserving for the product Lebesgue measures, the slices are integrable for almost
every `x` (Fubini), and both exterior masses are finite (total mass `n + 1`) and nonnegative, so
the two sets `{r ≥ 0 : … ≤ m}` coincide. Refutation attempts: `n = 0` (empty index set, Dirac
mass on both sides), `m ≥ n + 1` (both radii `0`), non-integrable slices (null set of `x`). -/
def A_RadiusBridge : Prop :=
  ∀ (n m : ℕ) (h1 : 1 ≤ m) (h2 : m < n + 1) (Ψ : ReaderA.WaveFn (n + 1)),
    ReaderA.Radii.IsGroundState (n + 1) Ψ →
      ReaderA.Radii.radius m (n + 1) h1 h2 Ψ = radius (fun s x => Ψ x s) m

lemma radiusSeq_A (hR : A_RadiusBridge) (Ψ : (Z : ℕ) → ReaderA.WaveFn Z)
    (hΨ : ∀ Z : ℕ, 1 ≤ Z → ReaderA.Radii.IsGroundState Z (Ψ Z)) {m : ℕ} (hm : 1 ≤ m) :
    (fun N : ℕ => ((ReaderA.Radii.radiusSeq Ψ m (N + 1) : ℝ) : EReal)) =ᶠ[atTop]
      (fun N : ℕ => ((radius (fun s x => Ψ (N + 1) x s) m : ℝ) : EReal)) := by
  filter_upwards [eventually_ge_atTop m] with N hN
  unfold ReaderA.Radii.radiusSeq
  rw [dif_pos ⟨hm, by omega⟩, hR N m hm (by omega) (Ψ (N + 1)) (hΨ (N + 1) (by omega))]

theorem closure_A_radii_limsup (hG : A_GroundToFrozen) (hR : A_RadiusBridge) :
    type_of% @ReaderA.Radii.reading_radii_limsup := by
  intro Ψ hΨ
  have hF := (generalized_outer_radii (fun N s x => Ψ (N + 1) x s)
    (fun N => hG N (Ψ (N + 1)) (hΨ (N + 1) (by omega)))).1
  refine hF.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  unfold upperRadius
  rw [audit_largeCharge]
  congr 1
  rw [← limsup_nat_add (fun Z : ℕ => ((ReaderA.Radii.radiusSeq Ψ m Z : ℝ) : EReal)) 1]
  exact (limsup_congr (radiusSeq_A hR Ψ hΨ hm)).symm

theorem closure_A_radii_liminf (hG : A_GroundToFrozen) (hR : A_RadiusBridge) :
    type_of% @ReaderA.Radii.reading_radii_liminf := by
  intro Ψ hΨ
  have hF := (generalized_outer_radii (fun N s x => Ψ (N + 1) x s)
    (fun N => hG N (Ψ (N + 1)) (hΨ (N + 1) (by omega)))).2
  refine hF.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  unfold lowerRadius
  rw [audit_largeCharge]
  congr 1
  rw [← liminf_nat_add (fun Z : ℕ => ((ReaderA.Radii.radiusSeq Ψ m Z : ℝ) : EReal)) 1]
  exact (liminf_congr (radiusSeq_A hR Ψ hΨ hm)).symm

end ReaderARadii

/-! ## Reader B -/

section ReaderBClosure
open OAI.CoulombAtom

/-- Reader B's middle constant in `calT` (same parse defect as reader A's `TF`). -/
noncomputable def J_B (ρ : ReaderB.E3 → ℝ) : ℝ :=
  ∫ x, (ρ x / ‖x‖ + (1 / 2) * ∫ p : ReaderB.E3 × ReaderB.E3, ρ p.1 * ρ p.2 / ‖p.1 - p.2‖
    ∂(volume.prod volume))

lemma calT_B_parse (Z : ℝ) (ρ : ReaderB.E3 → ℝ) : ReaderB.Ionization.calT Z ρ =
    ReaderB.Ionization.TT * ∫ x, (ρ x ^ (5 / 3 : ℝ) - Z * J_B ρ) := rfl

lemma TT_B_pos : 0 < ReaderB.Ionization.TT := by
  unfold ReaderB.Ionization.TT; positivity

lemma calT_B_bounds (Z : ℝ) {ρ : ReaderB.E3 → ℝ} (hnn : ∀ x, 0 ≤ ρ x)
    (hk : Integrable (fun x => ρ x ^ (5 / 3 : ℝ))) :
    0 ≤ ReaderB.Ionization.calT Z ρ ∧
      ReaderB.Ionization.calT Z ρ ≤ ReaderB.Ionization.TT * ∫ x, ρ x ^ (5 / 3 : ℝ) := by
  have h0 : 0 ≤ ∫ x, ρ x ^ (5 / 3 : ℝ) := integral_nonneg fun x => Real.rpow_nonneg (hnn x) _
  obtain ⟨h1, h2⟩ := integral_add_const_bounds volume_univ_E3 hk (c := -(Z * J_B ρ))
    (F := fun x => ρ x ^ (5 / 3 : ℝ) - Z * J_B ρ) (fun x => sub_eq_add_neg _ _) h0
  rw [calT_B_parse]
  exact ⟨mul_nonneg TT_B_pos.le h1, mul_le_mul_of_nonneg_left h2 TT_B_pos.le⟩

lemma Xcls_kin {ρ : ReaderB.E3 → ℝ} (hρ : ρ ∈ ReaderB.Ionization.Xcls) :
    Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) :=
  (memLp53_iff hρ.2.1.aestronglyMeasurable hρ.1).1 hρ.2.2

lemma dil_Xcls {ρ : ReaderB.E3 → ℝ} (hρ : ρ ∈ ReaderB.Ionization.Xcls) {t : ℝ} (ht : 0 < t) :
    dil t ρ ∈ ReaderB.Ionization.Xcls := by
  obtain ⟨hnn', h1', -, hk', -⟩ :=
    dil_props hρ.1 (memLp_one_iff_integrable.1 hρ.2.1) (Xcls_kin hρ) ht
  exact ⟨hnn', memLp_one_iff_integrable.2 h1', (memLp53_iff h1'.aestronglyMeasurable hnn').2 hk'⟩

/-- Reader B's Thomas-Fermi energy is identically `0`. -/
theorem ETF_B_zero (Z N : ℝ) : ReaderB.Ionization.ETF Z N = 0 := by
  unfold ReaderB.Ionization.ETF
  apply sInf_eq_zero_of_scaling
  · rintro e ⟨ρ, hρ, -, rfl⟩
    exact (calT_B_bounds Z hρ.1 (Xcls_kin hρ)).1
  · rintro ⟨-, ρ, hρ, hN, -⟩
    refine ⟨ReaderB.Ionization.TT * ∫ x, ρ x ^ (5 / 3 : ℝ), fun t ht => ?_⟩
    obtain ⟨-, -, hmass, -, hk⟩ :=
      dil_props hρ.1 (memLp_one_iff_integrable.1 hρ.2.1) (Xcls_kin hρ) ht
    have hX := dil_Xcls hρ ht
    refine ⟨_, ⟨dil t ρ, hX, hmass.trans hN, rfl⟩, ?_⟩
    calc ReaderB.Ionization.calT Z (dil t ρ)
        ≤ ReaderB.Ionization.TT * ∫ x, dil t ρ x ^ (5 / 3 : ℝ) :=
          (calT_B_bounds Z hX.1 (Xcls_kin hX)).2
      _ = _ := by rw [hk]; ring

/-- Reader B's `IsTFConstant a` holds exactly for `a = 0`. -/
theorem B_TFConstant_iff (a : ℝ) : ReaderB.Ionization.IsTFConstant a ↔ a = 0 := by
  constructor
  · intro h
    have h1 := h 1 one_pos
    simp only [ReaderB.Ionization.ITF, ETF_B_zero, sub_self, Real.one_rpow, mul_one] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  · rintro rfl m _
    simp only [ReaderB.Ionization.ITF, ETF_B_zero, sub_self, zero_mul]
    exact tendsto_const_nhds

/-- (b) Reader B's `readingTFConstantExists` is false as written. -/
theorem refute_B_TFConstantExists : ¬ type_of% @ReaderB.Ionization.readingTFConstantExists := by
  rintro ⟨a, ha, h⟩
  rw [B_TFConstant_iff] at h
  linarith

/-- (b) Reader B's `readingJointLimit` is false as written (at `a = 0` it asserts `0 < 0`). -/
theorem refute_B_JointLimit : ¬ type_of% @ReaderB.Ionization.readingJointLimit := by
  intro h
  exact lt_irrefl _ (h 0 ((B_TFConstant_iff 0).2 rfl)).1

/-- Open bridge (c): as `A_CoreBridge` was meant, for reader B's core infimum (Coulomb terms as
`lintegral` then `toReal`, finite on `C_c^∞` since `|x|⁻¹` is locally integrable in `ℝ³`; reader
B's `kin`, `attr`, `repul` and `EZ` have no parse defect, checked). True: density of the
antisymmetric `C_c^∞` core in the antisymmetric `H¹` form domain, continuity of the form (Hardy).
Refutation attempts: `Z = 0` (both `0`, not attained), `N > Z + 1` (still the bottom of the
spectrum), nonemptiness and boundedness (Slater determinant; `≥ -N Z²/2`), the frozen pointwise
versus a.e. antisymmetry (immaterial for infima). -/
def B_CoreBridge : Prop :=
  ∀ Z N : ℕ, 1 ≤ N → ReaderB.Ionization.EZ Z N = energy (Z : ℝ) N

lemma I_B (hB : B_CoreBridge) {m Z : ℕ} (h1 : 1 ≤ m) (h2 : m < Z) :
    ReaderB.Ionization.I m Z = ionization m Z := by
  unfold ReaderB.Ionization.I ionization
  rw [hB Z (Z - m) (by omega), hB Z Z (by omega)]

lemma B_iter_upper (hB : B_CoreBridge) {a₀ : ℝ} (ha₀ : 0 < a₀) (hI : IteratedLimits a₀) :
    Tendsto (fun m : ℕ => limsup (fun Z : ℕ =>
      ((ReaderB.Ionization.I m Z / (m : ℝ) ^ (7 / 3 : ℝ) : ℝ) : EReal)) atTop)
      atTop (𝓝 (a₀ : EReal)) := by
  refine (iter_upper_transfer ha₀ hI.1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hc : (0 : ℝ) < (m : ℝ) ^ (7 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  rw [limsup_div_const hc]
  congr 1
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop m] with Z hZ
  rw [I_B hB hm hZ]

lemma B_iter_lower (hB : B_CoreBridge) {a₀ : ℝ} (ha₀ : 0 < a₀) (hI : IteratedLimits a₀) :
    Tendsto (fun m : ℕ => liminf (fun Z : ℕ =>
      ((ReaderB.Ionization.I m Z / (m : ℝ) ^ (7 / 3 : ℝ) : ℝ) : EReal)) atTop)
      atTop (𝓝 (a₀ : EReal)) := by
  refine (iter_lower_transfer ha₀ hI.2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hc : (0 : ℝ) < (m : ℝ) ^ (7 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  rw [liminf_div_const hc]
  congr 1
  refine liminf_congr ?_
  filter_upwards [eventually_gt_atTop m] with Z hZ
  rw [I_B hB hm hZ]

/-- (b) modulo the true `B_CoreBridge`: reader B's `readingIteratedUpper` is false (its only
admissible `a` is `0`, the frozen limit is `a_TF > 0`). -/
theorem refute_B_IteratedUpper (hB : B_CoreBridge) :
    ¬ type_of% @ReaderB.Ionization.readingIteratedUpper := by
  intro h
  have h0 := h 0 ((B_TFConstant_iff 0).2 rfl)
  obtain ⟨a₀, ha₀, -, -, hI⟩ := generalized_ionization
  have h1 := tendsto_nhds_unique (B_iter_upper hB ha₀ hI) h0
  have : a₀ = 0 := by exact_mod_cast h1
  linarith

/-- (b) modulo the true `B_CoreBridge`: reader B's `readingIteratedLower` is false. -/
theorem refute_B_IteratedLower (hB : B_CoreBridge) :
    ¬ type_of% @ReaderB.Ionization.readingIteratedLower := by
  intro h
  have h0 := h 0 ((B_TFConstant_iff 0).2 rfl)
  obtain ⟨a₀, ha₀, -, -, hI⟩ := generalized_ionization
  have h1 := tendsto_nhds_unique (B_iter_lower hB ha₀ hI) h0
  have : a₀ = 0 := by exact_mod_cast h1
  linarith

end ReaderBClosure

section ReaderBRadii
open OAI.NeutralAtom

/-- Parse audit of reader B's closed form (holds by `rfl`): the kinetic binder swallows
`- attr ψ + repul ψ`. -/
lemma formValue_B_parse {N : ℕ} (ψ : ReaderB.Radii.Wave N)
    (g : ReaderB.Radii.Spins N → Fin N → Fin 3 → ReaderB.Radii.Conf N → ℂ) :
    ReaderB.Radii.formValue ψ g = (1 / 2) * ∑ σ, ∑ i, ∑ k,
      ∫ x, (‖g σ i k x‖ ^ 2 - ReaderB.Radii.attr ψ + ReaderB.Radii.repul ψ) := rfl

/-- Reader B's form value is `≥ 0` at every state with an `L²` weak gradient. -/
lemma formValue_B_nonneg (n : ℕ) (ψ : ReaderB.Radii.Wave (n + 1))
    (g : ReaderB.Radii.Spins (n + 1) → Fin (n + 1) → Fin 3 → ReaderB.Radii.Conf (n + 1) → ℂ)
    (hW : ReaderB.Radii.WeakGrad ψ g) : 0 ≤ ReaderB.Radii.formValue ψ g := by
  rw [formValue_B_parse]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => ?_)
  have hm : MemLp (g σ i k) ((2 : ℕ) : ℝ≥0∞) volume := by exact_mod_cast ((hW σ).2 i k).1
  have hf := hm.integrable_norm_pow two_ne_zero
  exact (integral_add_const_bounds (volume_univ_conf n) hf
    (c := -ReaderB.Radii.attr ψ + ReaderB.Radii.repul ψ)
    (F := fun x => ‖g σ i k x‖ ^ 2 - ReaderB.Radii.attr ψ + ReaderB.Radii.repul ψ)
    (fun x => by ring) (integral_nonneg fun x => by positivity)).1

/-- Open bridge (c), physics: the neutral bottom of the spectrum is negative, `E0 (n+1) < 0`
(reader B's `E0` has no parse defect). True: a normalized antisymmetric `C_c^∞` state with one
electron near a hydrogenic orbital of charge `n + 1` and the others spread far out has energy
`≈ -(n+1)²/2 < 0`. Refutation attempts: `n = 0` (hydrogen, `-1/2`), empty core set (nonempty:
Slater determinant), unbounded below (no: `≥ -(n+1)³/2`). -/
def B_E0Neg : Prop := ∀ n : ℕ, ReaderB.Radii.E0 (n + 1) < 0

/-- Reader B's ground-state class is empty (modulo `B_E0Neg`): a ground state needs
`formValue = E0 < 0`, while `formValue ≥ 0`. -/
theorem B_ground_vacuous (hE : B_E0Neg) (n : ℕ) (ψ : ReaderB.Radii.Wave (n + 1)) :
    ¬ ReaderB.Radii.IsGroundState (n + 1) ψ := by
  rintro ⟨-, -, g, hW, hv⟩
  have := formValue_B_nonneg n ψ g hW
  rw [hv] at this
  linarith [hE n]

/-- (c) modulo `B_E0Neg`, vacuously: reader B's `intro:limsup` holds because no reader-B ground
state exists. -/
theorem closure_B_RadiiLimsup (hE : B_E0Neg) : type_of% @ReaderB.Radii.readingRadiiLimsup := by
  intro Ψ hΨ
  exact absurd (hΨ 0) (B_ground_vacuous hE 0 (Ψ 0))

theorem closure_B_RadiiLiminf (hE : B_E0Neg) : type_of% @ReaderB.Radii.readingRadiiLiminf := by
  intro Ψ hΨ
  exact absurd (hΨ 0) (B_ground_vacuous hE 0 (Ψ 0))

end ReaderBRadii

/-! ## Reader C -/

section ReaderCClosure
open OAI.CoulombAtom

/-- The frozen value set of the energy form. -/
def frozenFormSet (Z : ℝ) (N : ℕ) : Set ℝ :=
  {e | ∃ ψ : FormVector N, FormAdmissible ψ ∧ formEnergy Z ψ = e}

/-- Open bridge (c), physics: for `N ≥ 1` the frozen form set is nonempty (a Slater determinant of
`N` smooth compactly supported spin-orbitals) and bounded below (Hardy: `-½Δ - Z/|x| ≥ -Z²/2`,
repulsion `≥ 0`, so `≥ -N Z²/2`). Needed only because reader C takes the infimum in `EReal`, where
the frozen real `sInf` junk would differ. -/
def FrozenFormBounded : Prop :=
  ∀ Z N : ℕ, 1 ≤ N → (frozenFormSet Z N).Nonempty ∧ BddBelow (frozenFormSet Z N)

/-- Open bridge (c), measure-theoretic: reader C's value set (states on positions × spins with
Lebesgue × counting measure, complex test functions, Coulomb integrability for all `i, l`) equals
the frozen value set (sum over spins, real test functions, `i ≠ j`). Provable: the product with the
counting measure on a finite type is the sum over spins of the slices; a complex test function
splits into real and imaginary parts; `i = l` gives the zero integrand. -/
def C_FormBridge : Prop :=
  ∀ Z N : ℕ, 1 ≤ N → ReaderC.formValues Z N = frozenFormSet Z N

def frozenTFSet (Z M : ℝ) : Set ℝ := {e | ∃ ρ : Space → ℝ, TFAdmissible M ρ ∧ tfFunctional Z ρ = e}

/-- Open bridge (c), physics: for mass `M ≥ 0` the frozen Thomas-Fermi set is nonempty (`ρ = 0`
or a scaled Gaussian) and bounded below (Hölder on a ball: `Z ∫ρ/|x| ≤ C Z R^{1/5} ‖ρ‖_{5/3} + Z M/R`,
absorbed by `T ‖ρ‖_{5/3}^{5/3}`; for `Z ≤ 0` the functional is `≥ 0`). -/
def TFBounded : Prop :=
  ∀ Z M : ℝ, 0 ≤ M → (frozenTFSet Z M).Nonempty ∧ BddBelow (frozenTFSet Z M)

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

section ReaderCRadii
open OAI.NeutralAtom

/-- Open bridge (c), measure-theoretic only: a reader-C neutral ground state (form-domain element
whose form value equals the `EReal` infimum `energyE Z Z`) is a frozen normalized ground state.
No physics is needed: `coe (formValue) = sInf` already makes every reader-C admissible value
`≥` it, and every frozen `FormDomain` state maps to a reader-C admissible state with the same value
(product with counting measure versus spin sums, real versus complex tests, `i < j` versus all
pairs by symmetry). Provable, not done in the time box. -/
def C_GroundToFrozen : Prop :=
  ∀ (n : ℕ) (ψ : ReaderC.Conf (n + 1) → ℂ), ReaderC.IsNeutralGround (n + 1) ψ →
    IsNormalizedGroundState (n + 1) (fun s x => ψ (x, s))

/-- Open bridge (c), measure-theoretic: reader C's `EReal` radius of the `lintegral` density equals
the frozen real radius, for a ground state and `m ≥ 1` (the set is nonempty since the exterior mass
of a finite total mass `n + 1` tends to `0`, bounded below by `0`). Provable. -/
def C_RadiusBridge : Prop :=
  ∀ (n m : ℕ) (ψ : ReaderC.Conf (n + 1) → ℂ), 1 ≤ m → ReaderC.IsNeutralGround (n + 1) ψ →
    ReaderC.radiusR m (ReaderC.neutralDensity (n + 1) ψ)
      = ((radius (fun s x => ψ (x, s)) m : ℝ) : EReal)

theorem closure_C_radii_main (hG : C_GroundToFrozen) (hR : C_RadiusBridge) :
    type_of% @ReaderC.radii_main := by
  intro Ψ hΨ
  have hF := generalized_outer_radii (fun N s x => Ψ (N + 1) (x, s))
    (fun N => hG N (Ψ (N + 1)) (hΨ (N + 1) (by omega)))
  refine ⟨hF.1.congr' ?_, hF.2.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with m hm
    unfold upperRadius ReaderC.innerLimsupR
    rw [audit_largeCharge, limsup_subtype_gt
      (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) m]
    congr 1
    rw [← limsup_nat_add (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) 1]
    exact limsup_congr (Eventually.of_forall fun N =>
      (hR N m (Ψ (N + 1)) hm (hΨ (N + 1) (by omega))).symm)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    unfold lowerRadius ReaderC.innerLiminfR
    rw [audit_largeCharge, liminf_subtype_gt
      (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) m]
    congr 1
    rw [← liminf_nat_add (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) 1]
    exact liminf_congr (Eventually.of_forall fun N =>
      (hR N m (Ψ (N + 1)) hm (hΨ (N + 1) (by omega))).symm)

end ReaderCRadii

end ClosureIonization

#print axioms ClosureIonization.audit_tf_unique
#print axioms ClosureIonization.audit_iterated_genuine
#print axioms ClosureIonization.audit_ionization_junk
#print axioms ClosureIonization.audit_tfEnergy_neg
#print axioms ClosureIonization.audit_largeCharge
#print axioms ClosureIonization.TFEnergy_A_zero
#print axioms ClosureIonization.A_not_TFConstant
#print axioms ClosureIonization.refute_A_joint_limit
#print axioms ClosureIonization.refute_A_iterated_upper
#print axioms ClosureIonization.refute_A_iterated_lower
#print axioms ClosureIonization.groundEnergy_A_nonneg
#print axioms ClosureIonization.closure_A_radii_limsup
#print axioms ClosureIonization.closure_A_radii_liminf
#print axioms ClosureIonization.ETF_B_zero
#print axioms ClosureIonization.B_TFConstant_iff
#print axioms ClosureIonization.refute_B_TFConstantExists
#print axioms ClosureIonization.refute_B_JointLimit
#print axioms ClosureIonization.refute_B_IteratedUpper
#print axioms ClosureIonization.refute_B_IteratedLower
#print axioms ClosureIonization.B_ground_vacuous
#print axioms ClosureIonization.closure_B_RadiiLimsup
#print axioms ClosureIonization.closure_B_RadiiLiminf
#print axioms ClosureIonization.closure_C_ionization_main
#print axioms ClosureIonization.closure_C_radii_main
#print axioms ClosureIonization.tfSet_A_corrected
#print axioms ClosureIonization.joint_eps
