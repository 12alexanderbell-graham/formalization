import Mathlib
import OAI.Analysis.CoulombIonization.Main
import Readings.ionization

/-!
# O150 reader C: the three open bridges of the ionization reading, proved (run 2026-12-18T1827Z)

`runs/2026-12-03T2228Z/O/ionization/closure/ClosureIon.lean` closed reader C's `ionization_main` from OpenAI's
frozen `generalized_ionization` modulo four named Props; run 2026-12-04T2228Z proved `C_TFSetBridge`
(`TFSetC.lean`). The other three are proved here, at OpenAI's pin, against OpenAI's library
(`OAI.Analysis.CoulombIonization.Main`), with standard axioms:

* `frozenFormBounded` (`FrozenFormBounded`): for `N ≥ 1` the frozen value set of the energy form is nonempty and
  bounded below. From OpenAI's library: `OAI.CoulombAtom.formValues_nonempty` and
  `OAI.CoulombAtom.formEnergy_uniform_lower_bound` (bound `-2 Z² ⌈2Z⌉`). This also settles the junk-scan line of
  run 2026-12-18T1627Z: the frozen `energy Z N = sInf …` is a genuine infimum for every `Z ≥ 0`, `N ≥ 1`, never
  the junk `sInf` of an empty or unbounded set.
* `tfBounded` (`TFBounded`): for `M ≥ 0` the frozen Thomas-Fermi value set is nonempty and bounded below, for every
  real `Z`. `Z > 0`: OpenAI's `OAI.CoulombAnalysis.tfEnergy_class_nonempty`, `tfEnergy_class_bddBelow`. `Z ≤ 0`:
  every term of the functional is `≥ 0` (`tf_nonneg_of_nonpos`).
* `c_formBridge` (`C_FormBridge`): reader C's value set (states on positions × spins with Lebesgue × counting
  measure, complex test functions, Coulomb integrability for all pairs `i, l`) is the frozen value set (one
  function per spin configuration, real test functions, pairs `i ≠ j`). General tools (`cfg_eq`, `integral_cfg`,
  `integrable_cfg_iff`, `ae_cfg_iff`, `memLp2_cfg_iff`): a function on `X × S` with `S` finite and the measure
  `μ.prod count` is the family of its slices, for integrals, integrability, `L²` and almost-everywhere statements.
  Test functions: a real one is a complex one (`ofReal ∘ φ`); a complex one is `re + im·i`, and the integrals
  split because an `L²` function times a continuous compactly supported one is integrable.
-/

namespace ClosureIonFormBridge

open MeasureTheory Filter
open scoped ENNReal
open OAI.CoulombAtom

noncomputable section

/-! ## General tools: `μ.prod count` on a finite second factor is the family of slices -/

section Slices

set_option linter.unusedSectionVars false

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  {μ : Measure X} [SFinite μ]

/-- general tool: `μ × count` on a finite type is the finite sum of the slice embeddings `x ↦ (x, s)`. -/
lemma prod_count_eq : μ.prod (Measure.count : Measure S) = ∑ s, Measure.map (fun x => (x, s)) μ := by
  rw [Measure.count, Measure.prod_sum_right, Measure.sum_fintype]
  simp only [Measure.prod_dirac]

lemma slice_emb (s : S) : MeasurableEmbedding (fun x : X => (x, s)) :=
  MeasurableEmbedding.id.prodMk_right s

/-- general tool. -/
lemma integrable_prod_count_iff {E : Type*} [NormedAddCommGroup E] {f : X × S → E} :
    Integrable f (μ.prod Measure.count) ↔ ∀ s, Integrable (fun x => f (x, s)) μ := by
  rw [prod_count_eq, integrable_finsetSum_measure]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun s => (slice_emb s).integrable_map_iff

/-- general tool. -/
lemma integral_prod_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X × S → E}
    (hf : ∀ s, Integrable (fun x => f (x, s)) μ) :
    ∫ p, f p ∂(μ.prod Measure.count) = ∑ s, ∫ x, f (x, s) ∂μ := by
  rw [prod_count_eq, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun s _ => (slice_emb s).integral_map _
  · intro s _; exact (slice_emb s).integrable_map_iff.2 (hf s)

/-- general tool. -/
lemma ae_prod_count_iff {P : X × S → Prop} :
    (∀ᵐ p ∂(μ.prod Measure.count), P p) ↔ ∀ s, ∀ᵐ x ∂μ, P (x, s) := by
  rw [Measure.count, Measure.prod_sum_right, Measure.ae_sum_eq, Filter.eventually_iSup]
  simp only [Measure.prod_dirac]
  exact forall_congr' fun s => (slice_emb s).ae_map_iff

/-- general tool. -/
lemma aesm_prod_count_iff {E : Type*} [NormedAddCommGroup E] {f : X × S → E} :
    AEStronglyMeasurable f (μ.prod Measure.count) ↔ ∀ s, AEStronglyMeasurable (fun x => f (x, s)) μ := by
  rw [Measure.count, Measure.prod_sum_right, aestronglyMeasurable_sum_measure_iff]
  simp only [Measure.prod_dirac]
  exact forall_congr' fun s => (slice_emb s).aestronglyMeasurable_map_iff

/-- general tool. -/
lemma memLp2_prod_count_iff {E : Type*} [NormedAddCommGroup E] {f : X × S → E} :
    MemLp f 2 (μ.prod Measure.count) ↔ ∀ s, MemLp (fun x => f (x, s)) 2 μ := by
  constructor
  · intro h s
    have hm := aesm_prod_count_iff.1 h.aestronglyMeasurable s
    refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
    exact integrable_prod_count_iff.1 ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h) s
  · intro h
    have hm : AEStronglyMeasurable f (μ.prod Measure.count) := aesm_prod_count_iff.2 fun s => (h s).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
    exact integrable_prod_count_iff.2 fun s => (memLp_two_iff_integrable_sq_norm (h s).aestronglyMeasurable).1 (h s)

end Slices

/-! ## Reader C's configuration measure -/

lemma posMeasure_eq (N : ℕ) : ReaderC.posMeasure N = volume := (volume_pi).symm

abbrev cfg (N : ℕ) : Measure (ReaderC.Conf N) := ReaderC.cfgMeasure N

lemma cfg_def (N : ℕ) : ReaderC.cfgMeasure N = (volume : Measure (Configuration N)).prod Measure.count := by
  rw [ReaderC.cfgMeasure, posMeasure_eq]

lemma integrable_cfg_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E] {f : ReaderC.Conf N → E} :
    Integrable f (ReaderC.cfgMeasure N) ↔ ∀ s, Integrable (fun x : Configuration N => f (x, s)) volume := by
  rw [cfg_def]; exact integrable_prod_count_iff

lemma integral_cfg {N : ℕ} {f : ReaderC.Conf N → ℝ}
    (hf : ∀ s, Integrable (fun x : Configuration N => f (x, s)) volume) :
    ∫ p, f p ∂(ReaderC.cfgMeasure N) = ∑ s : Spins N, ∫ x : Configuration N, f (x, s) := by
  rw [cfg_def]; exact integral_prod_count hf

lemma ae_cfg_iff {N : ℕ} {P : ReaderC.Conf N → Prop} :
    (∀ᵐ p ∂(ReaderC.cfgMeasure N), P p) ↔ ∀ s, ∀ᵐ x : Configuration N, P (x, s) := by
  rw [cfg_def]; exact ae_prod_count_iff

lemma memLp2_cfg_iff {N : ℕ} {f : ReaderC.Conf N → ℂ} :
    MemLp f 2 (ReaderC.cfgMeasure N) ↔ ∀ s, MemLp (fun x : Configuration N => f (x, s)) 2 volume := by
  rw [cfg_def]; exact memLp2_prod_count_iff

/-! ## The correspondence of states -/

/-- A reader-C state and gradient as a frozen `FormVector` (one function per spin configuration). -/
def ofC {N : ℕ} (ψ : ReaderC.Conf N → ℂ) (g : Fin N → Fin 3 → ReaderC.Conf N → ℂ) : FormVector N :=
  ⟨fun s x => ψ (x, s), fun s i a x => g i a (x, s)⟩

lemma sum_ite_zero {ι : Type*} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℝ) :
    (∑ s, if c then f s else 0) = if c then ∑ s, f s else 0 := by
  split_ifs <;> simp

lemma sum3 {I K S : Type*} [Fintype I] [Fintype K] [Fintype S] (f : I → K → S → ℝ) :
    ∑ i, ∑ k, ∑ s, f i k s = ∑ s, ∑ i, ∑ k, f i k s := by
  calc ∑ i, ∑ k, ∑ s, f i k s = ∑ i, ∑ s, ∑ k, f i k s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ i, ∑ k, f i k s := Finset.sum_comm

/-- The two energy forms agree on a reader-C state with `L²` gradient and the Coulomb integrabilities. -/
lemma formValue_eq {N : ℕ} (Z : ℕ) (ψ : ReaderC.Conf N → ℂ) (g : Fin N → Fin 3 → ReaderC.Conf N → ℂ)
    (hg : ∀ i k, MemLp (g i k) 2 (ReaderC.cfgMeasure N)) (hc : ReaderC.CoulombOK N ψ) :
    ReaderC.formValue Z N ψ g = formEnergy (Z : ℝ) (ofC ψ g) := by
  obtain ⟨hc1, hc2⟩ := hc
  have hk : ∀ i k, ∫ p, ‖g i k p‖ ^ 2 ∂(ReaderC.cfgMeasure N)
      = ∑ s : Spins N, ∫ x : Configuration N, ‖g i k (x, s)‖ ^ 2 := fun i k =>
    integral_cfg (integrable_cfg_iff.1 ((hg i k).integrable_norm_pow two_ne_zero))
  have hn : ∀ i, ∫ p, ‖ψ p‖ ^ 2 * ‖p.1 i‖⁻¹ ∂(ReaderC.cfgMeasure N)
      = ∑ s : Spins N, ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i‖ := fun i => by
    rw [integral_cfg (integrable_cfg_iff.1 (hc1 i))]; simp only [div_eq_mul_inv]
  have hr : ∀ i l, ∫ p, ‖ψ p‖ ^ 2 * ‖p.1 i - p.1 l‖⁻¹ ∂(ReaderC.cfgMeasure N)
      = ∑ s : Spins N, ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i - x l‖ := fun i l => by
    rw [integral_cfg (integrable_cfg_iff.1 (hc2 i l))]; simp only [div_eq_mul_inv]
  have eK : (∑ i : Fin N, ∑ k : Fin 3, ∑ s : Spins N, ∫ x : Configuration N, ‖g i k (x, s)‖ ^ 2)
      = ∑ s : Spins N, ∑ i : Fin N, ∑ k : Fin 3, ∫ x : Configuration N, ‖g i k (x, s)‖ ^ 2 := sum3 _
  have eN : (∑ i : Fin N, ∑ s : Spins N, ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i‖)
      = ∑ s : Spins N, ∑ i : Fin N, ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i‖ := Finset.sum_comm
  have eR : (∑ i : Fin N, ∑ l : Fin N, if i < l then
        ∑ s : Spins N, ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i - x l‖ else 0)
      = ∑ s : Spins N, ∑ i : Fin N, ∑ l : Fin N, if i < l then
        ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i - x l‖ else 0 := by
    simp only [← sum_ite_zero]; exact sum3 _
  unfold ReaderC.formValue formEnergy ofC
  simp only [hk, hn, hr]
  rw [eK, eN, eR]

/-! ## Test functions -/

lemma lineDeriv_eq {N : ℕ} {φ : Configuration N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Configuration N)
    (i : Fin N) (a : Fin 3) :
    lineDeriv ℝ φ x (direction i a) = fderiv ℝ φ x (Pi.single i (EuclideanSpace.single a (1 : ℝ))) :=
  ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv

lemma fderiv_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
    (hφ : Differentiable ℝ φ) (x v : E) :
    fderiv ℝ (fun y => (φ y : ℂ)) x v = ((fderiv ℝ φ x v : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y => (φ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hφ x).hasFDerivAt
  rw [h.fderiv]; rfl

lemma fderiv_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℂ}
    (hφ : Differentiable ℝ φ) (x v : E) :
    fderiv ℝ (fun y => (φ y).re) x v = (fderiv ℝ φ x v).re := by
  have h : HasFDerivAt (fun y => (φ y).re) (Complex.reCLM.comp (fderiv ℝ φ x)) x :=
    Complex.reCLM.hasFDerivAt.comp x (hφ x).hasFDerivAt
  rw [h.fderiv]; rfl

lemma fderiv_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℂ}
    (hφ : Differentiable ℝ φ) (x v : E) :
    fderiv ℝ (fun y => (φ y).im) x v = (fderiv ℝ φ x v).im := by
  have h : HasFDerivAt (fun y => (φ y).im) (Complex.imCLM.comp (fderiv ℝ φ x)) x :=
    Complex.imCLM.hasFDerivAt.comp x (hφ x).hasFDerivAt
  rw [h.fderiv]; rfl

/-- An `L²` function times a continuous compactly supported real function (cast to `ℂ`) is integrable. -/
lemma integrable_mul_test {N : ℕ} {f : Configuration N → ℂ} (hf : MemLp f 2 volume)
    {φ : Configuration N → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => f x * (φ x : ℂ)) volume := by
  have h2 : MemLp (fun x => (φ x : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hc).memLp_of_hasCompactSupport (hs.comp_left Complex.ofReal_zero)
  exact hf.integrable_mul h2

/-- The weak-derivative condition against complex test functions follows from the one against real ones. -/
lemma weak_complex {N : ℕ} {u w : Configuration N → ℂ} (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (v : Configuration N)
    (hreal : ∀ φ : Configuration N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, u x * ((fderiv ℝ φ x v : ℝ) : ℂ) = -∫ x, w x * (φ x : ℂ))
    (φ : Configuration N → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) :
    ∫ x, u x * fderiv ℝ φ x v = -∫ x, w x * φ x := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set φr : Configuration N → ℝ := fun y => (φ y).re
  set φi : Configuration N → ℝ := fun y => (φ y).im
  have hr : ContDiff ℝ (⊤ : ℕ∞) φr := Complex.reCLM.contDiff.comp hφ
  have hi : ContDiff ℝ (⊤ : ℕ∞) φi := Complex.imCLM.contDiff.comp hφ
  have hrs : HasCompactSupport φr := hs.comp_left Complex.zero_re
  have his : HasCompactSupport φi := hs.comp_left Complex.zero_im
  have dr : Differentiable ℝ φr := hr.differentiable (by simp)
  have di : Differentiable ℝ φi := hi.differentiable (by simp)
  -- derivatives of the parts
  have hDr : Continuous fun x => fderiv ℝ φr x v :=
    (hr.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDi : Continuous fun x => fderiv ℝ φi x v :=
    (hi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDrs : HasCompactSupport fun x => fderiv ℝ φr x v := hrs.fderiv_apply (𝕜 := ℝ) v
  have hDis : HasCompactSupport fun x => fderiv ℝ φi x v := his.fderiv_apply (𝕜 := ℝ) v
  have split_d : ∀ x, fderiv ℝ φ x v
      = ((fderiv ℝ φr x v : ℝ) : ℂ) + ((fderiv ℝ φi x v : ℝ) : ℂ) * Complex.I := fun x => by
    rw [fderiv_re hd, fderiv_im hd, Complex.re_add_im]
  have split_φ : ∀ x, φ x = ((φr x : ℝ) : ℂ) + ((φi x : ℝ) : ℂ) * Complex.I := fun x =>
    (Complex.re_add_im _).symm
  have i1 := integrable_mul_test hu hDr hDrs
  have i2 := integrable_mul_test hu hDi hDis
  have i3 := integrable_mul_test hw hr.continuous hrs
  have i4 := integrable_mul_test hw hi.continuous his
  have eL : ∫ x, u x * fderiv ℝ φ x v
      = (∫ x, u x * ((fderiv ℝ φr x v : ℝ) : ℂ)) + (∫ x, u x * ((fderiv ℝ φi x v : ℝ) : ℂ)) * Complex.I := by
    rw [← integral_mul_const, ← integral_add i1 (i2.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [split_d x]; ring
  have eR : ∫ x, w x * φ x
      = (∫ x, w x * ((φr x : ℝ) : ℂ)) + (∫ x, w x * ((φi x : ℝ) : ℂ)) * Complex.I := by
    rw [← integral_mul_const, ← integral_add i3 (i4.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [split_φ x]; ring
  rw [eL, eR, hreal φr hr hrs, hreal φi hi his]
  ring

/-! ## The bridge -/

/-- Reader C's admissible class lands in the frozen one, with the same value. -/
lemma C_to_frozen {N : ℕ} (Z : ℕ) {ψ : ReaderC.Conf N → ℂ} {g : Fin N → Fin 3 → ReaderC.Conf N → ℂ}
    (h : ReaderC.FormElt N ψ g) :
    FormAdmissible (ofC ψ g) ∧ formEnergy (Z : ℝ) (ofC ψ g) = ReaderC.formValue Z N ψ g := by
  obtain ⟨⟨hL2, hanti⟩, hnorm, hc, hgrad⟩ := h
  refine ⟨⟨fun s => memLp2_cfg_iff.1 hL2 s, fun s i a => memLp2_cfg_iff.1 (hgrad i a).1 s, ?_, ?_, ?_, ?_, ?_⟩,
    (formValue_eq Z ψ g (fun i k => (hgrad i k).1) hc).symm⟩
  · intro s i a φ hφ hs
    have hw := (hgrad i a).2 (fun x => (φ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ)
      (hs.comp_left Complex.ofReal_zero) s
    rw [posMeasure_eq] at hw
    simp only [ofC]
    simp only [lineDeriv_eq hφ, ← fderiv_ofReal (hφ.differentiable (by simp))]
    exact hw
  · intro π s
    exact (ae_cfg_iff.1 (hanti π)) s
  · simp only [ofC]
    rw [← integral_cfg (integrable_cfg_iff.1 (hL2.integrable_norm_pow two_ne_zero))]
    exact hnorm
  · intro s i
    simpa [ofC, div_eq_mul_inv] using integrable_cfg_iff.1 (hc.1 i) s
  · intro s i j _
    simpa [ofC, div_eq_mul_inv] using integrable_cfg_iff.1 (hc.2 i j) s

/-- A frozen admissible vector gives a reader-C admissible state, with the same value. -/
lemma frozen_to_C {N : ℕ} {ψ : FormVector N} (h : FormAdmissible ψ) :
    ReaderC.FormElt N (fun p => ψ.value p.2 p.1) (fun i a p => ψ.gradient p.2 i a p.1) := by
  obtain ⟨hL2, hgL2, hweak, hanti, hnorm, hnuc, hpair⟩ := h
  have hpsi : MemLp (fun p : ReaderC.Conf N => ψ.value p.2 p.1) 2 (ReaderC.cfgMeasure N) :=
    memLp2_cfg_iff.2 hL2
  refine ⟨⟨hpsi, fun π => ae_cfg_iff.2 fun s => ?_⟩, ?_, ⟨fun i => ?_, fun i l => ?_⟩, fun i k => ⟨?_, ?_⟩⟩
  · exact hanti π s
  · unfold ReaderC.IsNormalized
    rw [integral_cfg (integrable_cfg_iff.1 (hpsi.integrable_norm_pow two_ne_zero))]
    exact hnorm
  · refine integrable_cfg_iff.2 fun s => ?_
    simpa [div_eq_mul_inv] using hnuc s i
  · refine integrable_cfg_iff.2 fun s => ?_
    by_cases hil : i = l
    · subst hil; simp
    · simpa [div_eq_mul_inv] using hpair s i l hil
  · exact memLp2_cfg_iff.2 fun s => hgL2 s i k
  · intro φ hφ hs s
    rw [posMeasure_eq]
    refine weak_complex (hL2 s) (hgL2 s i k) _ (fun φr hr hrs => ?_) φ hφ hs
    have := hweak s i k φr hr hrs
    simp only [lineDeriv_eq hr] at this
    exact this

/-- general tool for O150: `C_FormBridge` of `ClosureIon.lean`, restated verbatim. -/
def frozenFormSet (Z : ℝ) (N : ℕ) : Set ℝ :=
  {e | ∃ ψ : FormVector N, FormAdmissible ψ ∧ formEnergy Z ψ = e}

def C_FormBridge : Prop :=
  ∀ Z N : ℕ, 1 ≤ N → ReaderC.formValues Z N = frozenFormSet Z N

theorem c_formBridge : C_FormBridge := by
  intro Z N _
  ext c
  constructor
  · rintro ⟨ψ, g, h, rfl⟩
    exact ⟨ofC ψ g, (C_to_frozen Z h).1, (C_to_frozen Z h).2⟩
  · rintro ⟨ψ, h, rfl⟩
    have hC := frozen_to_C h
    refine ⟨_, _, hC, ?_⟩
    rw [formValue_eq Z _ _ (fun i k => hC.2.2.2 i k |>.1) hC.2.2.1]
    rfl

/-! ## Boundedness of the frozen value sets -/

def FrozenFormBounded : Prop :=
  ∀ Z N : ℕ, 1 ≤ N → (frozenFormSet Z N).Nonempty ∧ BddBelow (frozenFormSet Z N)

theorem frozenFormBounded : FrozenFormBounded := by
  intro Z N _
  refine ⟨formValues_nonempty (Z : ℝ) N, ⟨-2 * (Z : ℝ) ^ 2 * ⌈2 * (Z : ℝ)⌉₊, ?_⟩⟩
  rintro e ⟨ψ, hψ, rfl⟩
  exact formEnergy_uniform_lower_bound (Nat.cast_nonneg Z) (Nat.le_ceil _) hψ

/-- The junk-scan question of run 2026-12-18T1627Z, settled: for `Z ≥ 0` and `N ≥ 1` the frozen `energy Z N` is
the infimum of a nonempty set bounded below (a genuine infimum, never the junk `sInf` of `∅` or of an unbounded
set), and it is a lower bound attained up to every `ε`. -/
theorem energy_genuine {Z : ℝ} (hZ : 0 ≤ Z) {N : ℕ} (hN : N ≠ 0) :
    (frozenFormSet Z N).Nonempty ∧ BddBelow (frozenFormSet Z N) ∧ energy Z N = sInf (frozenFormSet Z N) ∧
      (∀ ψ : FormVector N, FormAdmissible ψ → energy Z N ≤ formEnergy Z ψ) ∧
      ∀ ε > 0, ∃ ψ : FormVector N, FormAdmissible ψ ∧ formEnergy Z ψ < energy Z N + ε := by
  have hne : (frozenFormSet Z N).Nonempty := formValues_nonempty Z N
  have hb : BddBelow (frozenFormSet Z N) := by
    refine ⟨-2 * Z ^ 2 * ⌈2 * Z⌉₊, ?_⟩
    rintro e ⟨ψ, hψ, rfl⟩
    exact formEnergy_uniform_lower_bound hZ (Nat.le_ceil _) hψ
  have he : energy Z N = sInf (frozenFormSet Z N) := by
    rw [energy, if_neg hN]; rfl
  refine ⟨hne, hb, he, fun ψ hψ => he ▸ csInf_le hb ⟨ψ, hψ, rfl⟩, fun ε hε => ?_⟩
  obtain ⟨e, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf (frozenFormSet Z N) < energy Z N + ε by
    rw [he]; linarith)
  exact ⟨ψ, hψ, hlt⟩

def frozenTFSet (Z M : ℝ) : Set ℝ := {e | ∃ ρ : Space → ℝ, TFAdmissible M ρ ∧ tfFunctional Z ρ = e}

def TFBounded : Prop :=
  ∀ Z M : ℝ, 0 ≤ M → (frozenTFSet Z M).Nonempty ∧ BddBelow (frozenTFSet Z M)

/-- For `Z ≤ 0` every term of the Thomas-Fermi functional is `≥ 0` on an admissible density. -/
lemma tf_nonneg_of_nonpos {Z M : ℝ} (hZ : Z ≤ 0) {ρ : Space → ℝ} (h : TFAdmissible M ρ) :
    0 ≤ tfFunctional Z ρ := by
  obtain ⟨hnn, -, -, -, -, -⟩ := h
  have h1 : 0 ≤ ∫ x, ρ x ^ (5 / 3 : ℝ) :=
    integral_nonneg_of_ae (hnn.mono fun x hx => Real.rpow_nonneg hx _)
  have h2 : 0 ≤ ∫ x, ρ x / ‖x‖ :=
    integral_nonneg_of_ae (hnn.mono fun x hx => div_nonneg hx (norm_nonneg _))
  have hf : ∀ᵐ p : Space × Space ∂(volume.prod volume), 0 ≤ ρ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hnn
  have hs : ∀ᵐ p : Space × Space ∂(volume.prod volume), 0 ≤ ρ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hnn
  have h3 : 0 ≤ ∫ p, directIntegrand ρ p := by
    refine integral_nonneg_of_ae ?_
    have : (volume : Measure (Space × Space)) = volume.prod volume := rfl
    rw [this]
    filter_upwards [hf, hs] with p h1 h2
    exact div_nonneg (mul_nonneg h1 h2) (norm_nonneg _)
  have hk : 0 ≤ tfKinetic := by unfold tfKinetic; positivity
  unfold tfFunctional
  have : 0 ≤ -Z * ∫ x, ρ x / ‖x‖ := mul_nonneg (by linarith) h2
  nlinarith [mul_nonneg hk h1]

theorem tfBounded : TFBounded := by
  intro Z M hM
  refine ⟨OAI.CoulombAnalysis.tfEnergy_class_nonempty hM Z, ?_⟩
  rcases lt_or_ge 0 Z with hZ | hZ
  · exact OAI.CoulombAnalysis.tfEnergy_class_bddBelow hZ M
  · refine ⟨0, ?_⟩
    rintro e ⟨ρ, hρ, rfl⟩
    exact tf_nonneg_of_nonpos hZ hρ

end

end ClosureIonFormBridge

#print axioms ClosureIonFormBridge.c_formBridge
#print axioms ClosureIonFormBridge.frozenFormBounded
#print axioms ClosureIonFormBridge.tfBounded
#print axioms ClosureIonFormBridge.energy_genuine
