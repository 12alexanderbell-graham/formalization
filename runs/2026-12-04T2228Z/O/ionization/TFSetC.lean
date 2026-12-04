import Closure.IonizationMain

/-!
# O150 reader C: the Thomas-Fermi value set bridge `C_TFSetBridge`, proved (run 2026-12-04T2228Z)

`runs/2026-12-03T2228Z/O/ionization/closure/ClosureIon.lean` closed reader C's `ionization_main` from OpenAI's
frozen `generalized_ionization` modulo four named Props. One of them, the measure-theoretic identification
`C_TFSetBridge` (reader C's Thomas-Fermi values — `lintegral`s with finiteness, mass as `ofReal`, everywhere
nonnegative densities in `L¹ ∩ L^{5/3}` — are the frozen ones — Bochner integrals, integrability, a.e.
nonnegative densities), is proved here:
* frozen ⊆ reader C: the positive part (`posPart_admissible`) is everywhere nonnegative, in `L¹ ∩ L^{5/3}`,
  frozen-admissible with the same mass and value; for such a density every frozen integrability is finiteness of
  the matching `lintegral` (`fin_iff`), every Bochner integral is the `toReal` of it
  (`integral_eq_lintegral_of_nonneg_ae`), the mass `∫ ρ = M` is `∫⁻ ofReal ρ = ofReal M` (`M ≥ 0`), and the
  direct term is Tonelli (`lintegral_prod`);
* reader C ⊆ frozen: the same identities read backwards.
`ofReal (ρ x / ‖x‖) = ofReal (ρ x) * ofReal ‖x‖⁻¹` for `ρ x ≥ 0` (`‖0‖⁻¹ = 0` on both sides). No junk value
differs. `closure_C_ionization_main_TF`: reader C's `ionization_main` now rests on `C_FormBridge`,
`FrozenFormBounded`, `TFBounded` only.
-/

namespace ClosureIonizationTF

open MeasureTheory Filter
open scoped ENNReal
open OAI.CoulombAtom

noncomputable section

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

theorem c_tfSetBridge : ClosureIonization.C_TFSetBridge := by
  intro Z M hM
  unfold ReaderC.tfValues ClosureIonization.frozenTFSet
  ext e
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hρ' := hρ
    obtain ⟨-, hnn, h1, h53, -⟩ := hρ'
    exact ⟨ρ, (adm_iff hnn h1 h53 hM).1 hρ, (value_eq hnn h1.aestronglyMeasurable Z).symm⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hnn', h1', h53', hadm', hval⟩ := ClosureIonization.posPart_admissible hρ Z
    refine ⟨_, (adm_iff hnn' h1' h53' hM).2 hadm', ?_⟩
    rw [value_eq hnn' h1'.aestronglyMeasurable Z, hval]

theorem closure_C_ionization_main_TF (hB : ClosureIonization.C_FormBridge)
    (hF : ClosureIonization.FrozenFormBounded) (hb : ClosureIonization.TFBounded) :
    type_of% @ReaderC.ionization_main :=
  ClosureIonization.closure_C_ionization_main hB hF c_tfSetBridge hb

end

end ClosureIonizationTF

#print axioms ClosureIonizationTF.c_tfSetBridge
#print axioms ClosureIonizationTF.closure_C_ionization_main_TF
