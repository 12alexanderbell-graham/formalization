import Readings.ionization
import ComparatorChallenges.CoulombIonization
import ComparatorChallenges.CoulombRadii

/-!
# Closure of family `ionization` (target O, O150; run 2026-12-03T2228Z)

Frozen statements: `OAI.CoulombAtom.generalized_ionization` (CoulombIonization) and
`OAI.NeutralAtom.generalized_outer_radii` (CoulombRadii). Scope document 263.

Every reading theorem is proved below from the frozen theorems, modulo named bridge Props
(status (c)). The logical part of every link (joint limit as sequences versus thresholds versus a
filter on pairs, real versus `EReal` limsup/liminf and their junk values, the uniqueness of the
Thomas-Fermi constant, the shift `Z = N + 1`, the subtype `{Z // m < Z}`, `largeCharge m = atTop`,
the scaling constant inside or outside the limsup) is proved. The Thomas-Fermi bridge of reader A is
proved outright (`tfEnergy_A`). What is left open is model identification of the quantum objects,
stated as the following named Props (each tested for refutation, see the comments at each):

* `A_CoreBridge`, `B_CoreBridge`: the form infimum over smooth compactly supported normalized
  antisymmetric states (readers A, B) equals the frozen infimum over the antisymmetric `H¹` form
  domain (density of the core in the form norm plus continuity of the form; Hardy, KLMN).
* `B_XclsCoulombFinite`: on `L¹ ∩ L^{5/3}` the two Coulomb terms of the Thomas-Fermi functional are
  integrable (Hölder with the inverse distance in `L^{5/2}` of a ball).
* `FrozenFormBounded`, `TFBounded`: the frozen energy sets are nonempty and bounded below (only
  reader C, whose infima are in `EReal`, needs them: the frozen real `sInf` would otherwise be junk).
* `C_FormBridge`, `C_TFSetBridge`, `C_GroundToFrozen`, `C_RadiusBridge`, `A_RadiusBridge`,
  `B_RadiusBridge`: measure-theoretic identifications (product with counting measure versus a sum over
  spins, complex versus real test functions, `lintegral` versus Bochner integral, the index set
  `{i // i ≠ 0}` versus `Fin n`); provable, not done in the time box.
* `A_GroundToFrozen`: a distributional eigenfunction at the bottom of the spectrum lies in the form
  domain and minimizes the form (essential self-adjointness on the core, Kato).
* `B_GroundToFrozen`: a form minimizer over the core infimum is a frozen ground state (Hardy
  integrability on `H¹` and the core density).

Links (reading → frozen theorem used; bridges):
* A `reading_joint_limit` → `generalized_ionization` (JointLimit, TFCharacterization); `A_CoreBridge`.
* A `reading_iterated_upper/lower` → `generalized_ionization` (IteratedLimits); `A_CoreBridge`.
* A `reading_radii_limsup/liminf` → `generalized_outer_radii`; `A_GroundToFrozen`, `A_RadiusBridge`.
* B `readingTFConstantExists` → `generalized_ionization`; `B_XclsCoulombFinite`.
* B `readingJointLimit`, `readingIteratedUpper/Lower` → `generalized_ionization`;
  `B_XclsCoulombFinite`, `B_CoreBridge`.
* B `readingRadiiLimsup/Liminf` → `generalized_outer_radii`; `B_GroundToFrozen`, `B_RadiusBridge`.
* C `ionization_main` → `generalized_ionization`; `C_FormBridge`, `FrozenFormBounded`,
  `C_TFSetBridge`, `TFBounded`.
* C `radii_main` → `generalized_outer_radii`; `C_GroundToFrozen`, `C_RadiusBridge`.

Auditor lemmas on the frozen statements: `audit_largeCharge`, `audit_iterated_genuine`,
`audit_ionization_junk`, `audit_tfEnergy_neg`, `audit_tf_unique`.
-/

namespace ClosureIonization

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ## Generic lemmas -/

lemma coe_mono : Monotone ((↑) : ℝ → EReal) := fun _ _ h => EReal.coe_le_coe_iff.2 h

lemma ereal_sInf_coe {S : Set ℝ} (hne : S.Nonempty) (hb : BddBelow S) :
    sInf (((↑) : ℝ → EReal) '' S) = ((sInf S : ℝ) : EReal) :=
  (coe_mono.map_csInf_of_continuousAt continuous_coe_real_ereal.continuousAt hne hb).symm

lemma ereal_limsup_coe {ι : Type*} {F : Filter ι} {u : ι → ℝ} (h : limsup u F ≠ 0) :
    limsup (fun n => (u n : EReal)) F = ((limsup u F : ℝ) : EReal) := by
  have hb : IsBoundedUnder (· ≤ ·) F u := by
    by_contra hb; exact h (Real.limsup_of_not_isBoundedUnder hb)
  have hc : IsCoboundedUnder (· ≤ ·) F u := by
    by_contra hc; exact h (Real.limsup_of_not_isCoboundedUnder hc)
  exact (coe_mono.map_limsup_of_continuousAt u continuous_coe_real_ereal.continuousAt hb hc).symm

lemma ereal_liminf_coe {ι : Type*} {F : Filter ι} {u : ι → ℝ} (h : liminf u F ≠ 0) :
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
  rw [Metric.mem_ball, Real.dist_eq] at hj
  exact absurd (hbad j) (not_le.2 hj)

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

/-! ## Reader A -/

section ReaderAClosure
open OAI.CoulombAtom

/-- Thomas-Fermi bridge for reader A, proved: same value set as the frozen one. -/
lemma tfSet_A (Z N : ℝ) :
    {e : ℝ | ∃ ρ : ReaderA.E3 → ℝ, ReaderA.Ionization.IsTFAdmissible ρ ∧ ∫ x, ρ x = N ∧
        ReaderA.Ionization.TF Z ρ = e}
      = {e | ∃ ρ : Space → ℝ, TFAdmissible N ρ ∧ tfFunctional Z ρ = e} := by
  ext e
  constructor
  · rintro ⟨ρ, ⟨hnn, h1, _, hk, hn, hr⟩, hN, rfl⟩
    exact ⟨ρ, ⟨ae_of_all _ hnn, memLp_one_iff_integrable.1 h1, hN, hk, hn, hr⟩, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hnn', h1', h53', ⟨-, -, hmass', hk', hn', hr'⟩, hval⟩ := posPart_admissible hρ Z
    exact ⟨_, ⟨hnn', h1', h53', hk', hn', hr'⟩, hmass', hval⟩

lemma tfEnergy_A (Z N : ℝ) : ReaderA.Ionization.TFEnergy Z N = tfEnergy Z N := by
  unfold ReaderA.Ionization.TFEnergy tfEnergy
  rw [tfSet_A]

lemma tfIon_A : ReaderA.Ionization.TFIon = tfIonization := by
  funext m Z
  unfold ReaderA.Ionization.TFIon tfIonization
  rw [tfEnergy_A, tfEnergy_A]

lemma isTFConstant_A {a : ℝ} :
    ReaderA.Ionization.IsTFConstant a ↔ 0 < a ∧ TFCharacterization a := by
  unfold ReaderA.Ionization.IsTFConstant TFCharacterization
  rw [tfIon_A]

/-- Open bridge (c): the infimum of the energy form over reader A's trial states (normalized,
pointwise antisymmetric, `C_c^∞` in the positions for each spin configuration) equals the frozen
infimum over the antisymmetric `H¹` form domain, for every charge `Z` and every `N ≥ 1`.
Refutation attempts: `Z = 0` (both infima `0`, approached by dilation, attained by neither);
`N > Z + 1` (no ground state; still equal, both are the bottom of the spectrum); junk values
(both sets nonempty by a Slater determinant of disjoint bumps, bounded below by `-N Z²/2`, so no
`sInf` junk); antisymmetrization of a `C_c^∞` approximant stays in the core. Missing in Mathlib:
density of `C_c^∞` in `H¹((ℝ³)^N)`, Hardy's inequality, KLMN. -/
def A_CoreBridge : Prop :=
  ∀ Z N : ℕ, 1 ≤ N → ReaderA.Ionization.groundEnergy Z N = energy (Z : ℝ) N

lemma ionEnergy_A (hB : A_CoreBridge) {m Z : ℕ} (h1 : 1 ≤ m) (h2 : m < Z) :
    ReaderA.Ionization.ionEnergy m Z h1 h2 = ionization m Z := by
  unfold ReaderA.Ionization.ionEnergy ionization
  rw [hB Z (Z - m) (by omega), hB Z Z (by omega)]

lemma ionSeq_A (hB : A_CoreBridge) {m : ℕ} (hm : 1 ≤ m) :
    (fun Z => ((ReaderA.Ionization.ionSeq m Z : ℝ) : EReal)) =ᶠ[atTop]
      (fun Z => ((ionization m Z : ℝ) : EReal)) := by
  filter_upwards [eventually_gt_atTop m] with Z hZ
  unfold ReaderA.Ionization.ionSeq
  rw [dif_pos ⟨hm, hZ⟩, ionEnergy_A hB]

theorem closure_A_joint_limit (hB : A_CoreBridge) :
    type_of% @ReaderA.Ionization.reading_joint_limit := by
  obtain ⟨a, ha, hTF, hJ, -⟩ := generalized_ionization
  refine ⟨a, isTFConstant_A.2 ⟨ha, hTF⟩, fun ε hε => ?_⟩
  obtain ⟨M, K, hMK⟩ := joint_eps hJ ε hε
  refine ⟨M, K, fun m Z h1 h2 hM hK => ?_⟩
  rw [ionEnergy_A hB]
  exact hMK m Z h1 h2 hM hK

theorem closure_A_iterated_upper (hB : A_CoreBridge) :
    type_of% @ReaderA.Ionization.reading_iterated_upper := by
  obtain ⟨a, ha, hTF, -, hI⟩ := generalized_ionization
  refine ⟨a, isTFConstant_A.2 ⟨ha, hTF⟩, (iter_upper_transfer ha hI.1).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [limsup_congr (ionSeq_A hB hm)]

theorem closure_A_iterated_lower (hB : A_CoreBridge) :
    type_of% @ReaderA.Ionization.reading_iterated_lower := by
  obtain ⟨a, ha, hTF, -, hI⟩ := generalized_ionization
  refine ⟨a, isTFConstant_A.2 ⟨ha, hTF⟩, (iter_lower_transfer ha hI.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [liminf_congr (ionSeq_A hB hm)]

end ReaderAClosure

section ReaderARadii
open OAI.NeutralAtom

/-- Open bridge (c): a reader-A ground state (normalized, pointwise antisymmetric `L²` function
satisfying `H_Z Ψ = E Ψ` against all `C_c^∞` test functions, with `E` below the form on the
antisymmetric core) is a frozen normalized ground state (it has a weak gradient in `L²`, finite
Coulomb terms, and minimizes the frozen form). True: `H_Z` is essentially self-adjoint on `C_c^∞`
(Kato), so `Ψ ∈ D(H_Z) ⊂ H¹`, `⟨Ψ, H_Z Ψ⟩ = E ≤` the form on the core, hence on the form domain
(density). Missing in Mathlib: Kato's theorem, Hardy's inequality, the density. -/
def A_GroundToFrozen : Prop :=
  ∀ (n : ℕ) (Ψ : ReaderA.WaveFn (n + 1)), ReaderA.Radii.IsGroundState (n + 1) Ψ →
    IsNormalizedGroundState (n + 1) (fun s x => Ψ x s)

/-- Open bridge (c), measure-theoretic: for a reader-A ground state, reader A's radius (density as a
`lintegral` over the index set `{i // i.val ≠ 0}`, exterior mass compared in `ℝ≥0∞`) equals the
frozen radius (Bochner integrals over `Fin n`, `Fin.cons`). Provable: `Fin n ≃ {i // i.val ≠ 0}`
is measure preserving for the product Lebesgue measures, the slices are integrable for almost
every `x` (Fubini), and both exterior masses are finite and nonnegative. -/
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
  rw [audit_largeCharge, ← limsup_nat_add _ 1, limsup_congr (radiusSeq_A hR Ψ hΨ hm)]
  rfl

theorem closure_A_radii_liminf (hG : A_GroundToFrozen) (hR : A_RadiusBridge) :
    type_of% @ReaderA.Radii.reading_radii_liminf := by
  intro Ψ hΨ
  have hF := (generalized_outer_radii (fun N s x => Ψ (N + 1) x s)
    (fun N => hG N (Ψ (N + 1)) (hΨ (N + 1) (by omega)))).2
  refine hF.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  unfold lowerRadius
  rw [audit_largeCharge, ← liminf_nat_add _ 1, liminf_congr (radiusSeq_A hR Ψ hΨ hm)]
  rfl

end ReaderARadii

/-! ## Reader B -/

section ReaderBClosure
open OAI.CoulombAtom

/-- Open bridge (c): on reader B's class `𝒳` (pointwise nonnegative, `L¹ ∩ L^{5/3}`, no
integrability of the Coulomb terms required) the two Coulomb terms are integrable, so reader B's
Bochner integrals are not junk. True: `ρ/|x| ≤ ρ` off the unit ball and Hölder on the ball with
`|x|⁻¹ ∈ L^{5/2}` (since `5/2 < 3`); the same bound uniformly in the other variable gives the
direct term. Refutation attempts: measurability (both are a.e. strongly measurable from `MemLp`),
`ρ = 0`, densities concentrated at the origin (`ρ ∈ L^{5/3}` caps the singularity). -/
def B_XclsCoulombFinite : Prop :=
  ∀ ρ : ReaderB.E3 → ℝ, ρ ∈ ReaderB.Ionization.Xcls →
    Integrable (fun x => ρ x / ‖x‖) volume ∧ Integrable (directIntegrand ρ) volume

lemma tfSet_B (hX : B_XclsCoulombFinite) (Z N : ℝ) :
    {e : ℝ | ∃ ρ ∈ ReaderB.Ionization.Xcls, ∫ x, ρ x = N ∧ e = ReaderB.Ionization.calT Z ρ}
      = {e | ∃ ρ : Space → ℝ, TFAdmissible N ρ ∧ tfFunctional Z ρ = e} := by
  ext e
  constructor
  · rintro ⟨ρ, hρ, hN, rfl⟩
    obtain ⟨hnn, h1, h53⟩ := hρ
    obtain ⟨hn, hr⟩ := hX ρ ⟨hnn, h1, h53⟩
    exact ⟨ρ, ⟨ae_of_all _ hnn, memLp_one_iff_integrable.1 h1, hN,
      (memLp53_iff h1.aestronglyMeasurable hnn).1 h53, hn, hr⟩, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hnn', h1', h53', ⟨-, -, hmass', -⟩, hval⟩ := posPart_admissible hρ Z
    exact ⟨_, ⟨hnn', h1', h53'⟩, hmass', hval.symm⟩

lemma ETF_B (hX : B_XclsCoulombFinite) (Z N : ℝ) : ReaderB.Ionization.ETF Z N = tfEnergy Z N := by
  unfold ReaderB.Ionization.ETF tfEnergy
  rw [tfSet_B hX]

lemma isTFConstant_B (hX : B_XclsCoulombFinite) {a : ℝ} :
    ReaderB.Ionization.IsTFConstant a ↔ TFCharacterization a := by
  have : ReaderB.Ionization.ITF = tfIonization := by
    funext m Z
    unfold ReaderB.Ionization.ITF tfIonization
    rw [ETF_B hX, ETF_B hX]
  unfold ReaderB.Ionization.IsTFConstant TFCharacterization
  rw [this]

/-- Open bridge (c): as `A_CoreBridge`, for reader B's core infimum (Coulomb terms as
`lintegral` then `toReal`, finite on `C_c^∞` since `|x|⁻¹` is locally integrable in `ℝ³`). -/
def B_CoreBridge : Prop :=
  ∀ Z N : ℕ, 1 ≤ N → ReaderB.Ionization.EZ Z N = energy (Z : ℝ) N

lemma I_B (hB : B_CoreBridge) {m Z : ℕ} (h1 : 1 ≤ m) (h2 : m < Z) :
    ReaderB.Ionization.I m Z = ionization m Z := by
  unfold ReaderB.Ionization.I ionization
  rw [hB Z (Z - m) (by omega), hB Z Z (by omega)]

theorem closure_B_TFConstantExists (hX : B_XclsCoulombFinite) :
    type_of% @ReaderB.Ionization.readingTFConstantExists := by
  obtain ⟨a, ha, hTF, -⟩ := generalized_ionization
  exact ⟨a, ha, (isTFConstant_B hX).2 hTF⟩

theorem closure_B_JointLimit (hX : B_XclsCoulombFinite) (hB : B_CoreBridge) :
    type_of% @ReaderB.Ionization.readingJointLimit := by
  intro a ha
  obtain ⟨a₀, ha₀, hTF, hJ, -⟩ := generalized_ionization
  obtain rfl : a = a₀ := audit_tf_unique ((isTFConstant_B hX).1 ha) hTF
  refine ⟨ha₀, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨M, K, hMK⟩ := joint_eps hJ ε hε
  have hmem : {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2} ∩ (Prod.fst ⁻¹' Set.Ici ⌈M⌉₊) ∩
      ((fun p : ℕ × ℕ => (p.2 : ℝ) / (p.1 : ℝ)) ⁻¹' Set.Ici K) ∈ ReaderB.Ionization.jointFilter :=
    inter_mem_inf (inter_mem_inf (mem_principal_self _) (preimage_mem_comap (Ici_mem_atTop _)))
      (preimage_mem_comap (Ici_mem_atTop _))
  filter_upwards [hmem] with p hp
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
  rw [Real.dist_eq, I_B hB h1 h2]
  exact hMK p.1 p.2 h1 h2 ((Nat.le_ceil M).trans (by exact_mod_cast h3)) h4

theorem closure_B_IteratedUpper (hX : B_XclsCoulombFinite) (hB : B_CoreBridge) :
    type_of% @ReaderB.Ionization.readingIteratedUpper := by
  intro a ha
  obtain ⟨a₀, ha₀, hTF, -, hI⟩ := generalized_ionization
  obtain rfl : a = a₀ := audit_tf_unique ((isTFConstant_B hX).1 ha) hTF
  refine (iter_upper_transfer ha₀ hI.1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hc : (0 : ℝ) < (m : ℝ) ^ (7 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  rw [limsup_div_const hc]
  congr 1
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop m] with Z hZ
  rw [I_B hB hm hZ]

theorem closure_B_IteratedLower (hX : B_XclsCoulombFinite) (hB : B_CoreBridge) :
    type_of% @ReaderB.Ionization.readingIteratedLower := by
  intro a ha
  obtain ⟨a₀, ha₀, hTF, -, hI⟩ := generalized_ionization
  obtain rfl : a = a₀ := audit_tf_unique ((isTFConstant_B hX).1 ha) hTF
  refine (iter_lower_transfer ha₀ hI.2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hc : (0 : ℝ) < (m : ℝ) ^ (7 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  rw [liminf_div_const hc]
  congr 1
  refine liminf_congr ?_
  filter_upwards [eventually_gt_atTop m] with Z hZ
  rw [I_B hB hm hZ]

end ReaderBClosure

section ReaderBRadii
open OAI.NeutralAtom

/-- Open bridge (c): a reader-B ground state (a.e. antisymmetric, normalized, weak gradient in `L²`
against complex `C_c^∞` tests, form value equal to the infimum `E0` over the smooth core) is a
frozen normalized ground state. True: on `H¹` the Coulomb terms are finite (Hardy), so reader B's
`lintegral`-`toReal` terms are the frozen integrals and the frozen integrability holds; `E0` equals
the frozen form infimum (core density), so the form value is minimal. Missing in Mathlib: Hardy's
inequality, density of `C_c^∞` in `H¹`. -/
def B_GroundToFrozen : Prop :=
  ∀ (n : ℕ) (ψ : ReaderB.Radii.Wave (n + 1)), ReaderB.Radii.IsGroundState (n + 1) ψ →
    IsNormalizedGroundState (n + 1) ψ

/-- Open bridge (c), measure-theoretic: reader B's radius (density as `lintegral` of
`ofReal ‖ψ‖²`, exterior mass in `ℝ≥0∞`) equals the frozen radius (Bochner) for a ground state and
`m ≥ 1`. Provable (Tonelli, a.e. integrable slices, finite total mass). -/
def B_RadiusBridge : Prop :=
  ∀ (n m : ℕ) (ψ : ReaderB.Radii.Wave (n + 1)), 1 ≤ m → ReaderB.Radii.IsGroundState (n + 1) ψ →
    ReaderB.Radii.R n m ψ = radius ψ m

theorem closure_B_RadiiLimsup (hG : B_GroundToFrozen) (hR : B_RadiusBridge) :
    type_of% @ReaderB.Radii.readingRadiiLimsup := by
  intro Ψ hΨ
  have hF := (generalized_outer_radii Ψ (fun N => hG N (Ψ N) (hΨ N))).1
  refine hF.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  unfold upperRadius
  rw [audit_largeCharge, limsup_const_mul_coe (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
  congr 1
  refine limsup_congr (Eventually.of_forall fun n => ?_)
  rw [hR n m (Ψ n) hm (hΨ n)]

theorem closure_B_RadiiLiminf (hG : B_GroundToFrozen) (hR : B_RadiusBridge) :
    type_of% @ReaderB.Radii.readingRadiiLiminf := by
  intro Ψ hΨ
  have hF := (generalized_outer_radii Ψ (fun N => hG N (Ψ N) (hΨ N))).2
  refine hF.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  unfold lowerRadius
  rw [audit_largeCharge, liminf_const_mul_coe (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
  congr 1
  refine liminf_congr (Eventually.of_forall fun n => ?_)
  rw [hR n m (Ψ n) hm (hΨ n)]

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
      (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) m, ← limsup_nat_add _ 1]
    congr 1
    refine limsup_congr ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    rw [hR N m (Ψ (N + 1)) hm (hΨ (N + 1) (by omega))]
  · filter_upwards [eventually_ge_atTop 1] with m hm
    unfold lowerRadius ReaderC.innerLiminfR
    rw [audit_largeCharge, liminf_subtype_gt
      (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) m, ← liminf_nat_add _ 1]
    congr 1
    refine liminf_congr ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    rw [hR N m (Ψ (N + 1)) hm (hΨ (N + 1) (by omega))]

end ReaderCRadii

end ClosureIonization

#print axioms ClosureIonization.closure_A_joint_limit
#print axioms ClosureIonization.closure_A_iterated_upper
#print axioms ClosureIonization.closure_A_iterated_lower
#print axioms ClosureIonization.closure_A_radii_limsup
#print axioms ClosureIonization.closure_A_radii_liminf
#print axioms ClosureIonization.closure_B_TFConstantExists
#print axioms ClosureIonization.closure_B_JointLimit
#print axioms ClosureIonization.closure_B_IteratedUpper
#print axioms ClosureIonization.closure_B_IteratedLower
#print axioms ClosureIonization.closure_B_RadiiLimsup
#print axioms ClosureIonization.closure_B_RadiiLiminf
#print axioms ClosureIonization.closure_C_ionization_main
#print axioms ClosureIonization.closure_C_radii_main
#print axioms ClosureIonization.tfEnergy_A
#print axioms ClosureIonization.audit_tf_unique
#print axioms ClosureIonization.audit_iterated_genuine
#print axioms ClosureIonization.audit_ionization_junk
#print axioms ClosureIonization.audit_tfEnergy_neg
#print axioms ClosureIonization.audit_largeCharge
