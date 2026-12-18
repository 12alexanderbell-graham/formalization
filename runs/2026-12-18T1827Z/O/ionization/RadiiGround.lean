import Mathlib
import OAI.Analysis.CoulombRadii.Main
import Readings.ionization

/-!
# O150 reader C radii: the bridge `C_GroundToFrozen`, proved (run 2026-12-18T1827Z)

`runs/2026-12-03T2228Z/O/ionization/closure/ClosureRadii.lean` closed reader C's `radii_main` from OpenAI's frozen
`generalized_outer_radii` modulo two named Props. `C_GroundToFrozen` (a reader-C neutral ground state is a frozen
normalized ground state) is proved here at OpenAI's pin against OpenAI's library `OAI.Analysis.CoulombRadii.Main`:
a reader-C state is a frozen `FormDomain` state with the same energy and norm (`C_to_FD`, `energy_eq`), every frozen
`FormDomain` state of norm one is a reader-C admissible state (`FD_to_C`: pairs `i > j` by `‖x i - x j‖ = ‖x j - x i‖`,
`i = j` by `‖0‖⁻¹ = 0`), so the reader-C infimum bounds every frozen energy. `closure_C_radii_main_G`: reader C's
`radii_main` now rests on `C_RadiusBridge` only.

The general slice tools and test-function lemmas below are copied from `Closure.IonFormBridge`
(`runs/2026-12-18T1827Z/O/ionization/FormBridge.lean`), which imports the ionization library; this module is compiled
against the radii library, whose build does not contain it.
-/

namespace ClosureIonRadii

open MeasureTheory Filter
open scoped ENNReal
open OAI.NeutralAtom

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

/-! ## Test functions -/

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


/-! ## The correspondence of states (radii model) -/

lemma sum_ite_zero {ι : Type*} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℝ) :
    (∑ s, if c then f s else 0) = if c then ∑ s, f s else 0 := by
  split_ifs <;> simp

lemma sum3 {I K S : Type*} [Fintype I] [Fintype K] [Fintype S] (f : I → K → S → ℝ) :
    ∑ i, ∑ k, ∑ s, f i k s = ∑ s, ∑ i, ∑ k, f i k s := by
  calc ∑ i, ∑ k, ∑ s, f i k s = ∑ i, ∑ s, ∑ k, f i k s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ i, ∑ k, f i k s := Finset.sum_comm

/-- The frozen radii energy of a reader-C state is reader C's form value. -/
lemma energy_eq {N : ℕ} (Z : ℕ) (ψ : ReaderC.Conf N → ℂ) (g : Fin N → Fin 3 → ReaderC.Conf N → ℂ)
    (hg : ∀ i k, MemLp (g i k) 2 (ReaderC.cfgMeasure N)) (hc : ReaderC.CoulombOK N ψ) :
    energy Z (fun s x => ψ (x, s)) (fun s i a x => g i a (x, s)) = ReaderC.formValue Z N ψ g := by
  obtain ⟨hc1, hc2⟩ := hc
  have hc1' : ∀ s i, Integrable (fun x : Configuration N => ‖x i‖⁻¹ * ‖ψ (x, s)‖ ^ 2) volume := fun s i => by
    simpa [mul_comm] using integrable_cfg_iff.1 (hc1 i) s
  have hc2' : ∀ s i j, Integrable (fun x : Configuration N => ‖x i - x j‖⁻¹ * ‖ψ (x, s)‖ ^ 2) volume :=
    fun s i j => by simpa [mul_comm] using integrable_cfg_iff.1 (hc2 i j) s
  have hpot : ∀ s, ∫ x : Configuration N, coulombPotential Z x * ‖ψ (x, s)‖ ^ 2
      = -(Z : ℝ) * (∑ i, ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i‖)
        + ∑ i, ∑ j, if i < j then ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i - x j‖ else 0 := fun s => by
    have e : ∀ x : Configuration N, coulombPotential Z x * ‖ψ (x, s)‖ ^ 2
        = -(Z : ℝ) * (∑ i, ‖x i‖⁻¹ * ‖ψ (x, s)‖ ^ 2)
          + ∑ i, ∑ j, if i < j then ‖x i - x j‖⁻¹ * ‖ψ (x, s)‖ ^ 2 else 0 := fun x => by
      unfold coulombPotential
      simp only [Finset.sum_filter, add_mul, Finset.sum_mul, mul_assoc, ite_mul, zero_mul]
    simp_rw [e]
    have i1 : Integrable (fun x : Configuration N => -(Z : ℝ) * ∑ i, ‖x i‖⁻¹ * ‖ψ (x, s)‖ ^ 2) volume :=
      (integrable_finsetSum _ fun i _ => hc1' s i).const_mul _
    have i2 : ∀ i j, Integrable (fun x : Configuration N =>
        if i < j then ‖x i - x j‖⁻¹ * ‖ψ (x, s)‖ ^ 2 else 0) volume := fun i j => by
      split_ifs
      · exact hc2' s i j
      · exact integrable_zero _ _ _
    rw [integral_add i1 (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j),
      integral_const_mul, integral_finsetSum _ fun i _ => hc1' s i,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j]
    have a1 : ∀ i, ∫ x : Configuration N, ‖x i‖⁻¹ * ‖ψ (x, s)‖ ^ 2
        = ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i‖ := fun i =>
      integral_congr_ae (ae_of_all _ fun x => by simp only [div_eq_mul_inv, mul_comm])
    have a2 : ∀ i j, ∫ x : Configuration N, (if i < j then ‖x i - x j‖⁻¹ * ‖ψ (x, s)‖ ^ 2 else 0)
        = if i < j then ∫ x : Configuration N, ‖ψ (x, s)‖ ^ 2 / ‖x i - x j‖ else 0 := fun i j => by
      split_ifs
      · exact integral_congr_ae (ae_of_all _ fun x => by simp only [div_eq_mul_inv, mul_comm])
      · simp
    have a3 : ∀ i, ∫ x : Configuration N, (∑ j, if i < j then ‖x i - x j‖⁻¹ * ‖ψ (x, s)‖ ^ 2 else 0)
        = ∑ j, ∫ x : Configuration N, (if i < j then ‖x i - x j‖⁻¹ * ‖ψ (x, s)‖ ^ 2 else 0) := fun i =>
      integral_finsetSum _ fun j _ => i2 i j
    simp only [a3, a1, a2]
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
  unfold energy ReaderC.formValue
  simp only [hk, hn, hr, hpot]
  rw [eK, eN, eR, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A reader-C admissible state is a frozen form-domain state of norm one. -/
lemma C_to_FD {N : ℕ} {ψ : ReaderC.Conf N → ℂ} {g : Fin N → Fin 3 → ReaderC.Conf N → ℂ}
    (h : ReaderC.FormElt N ψ g) :
    FormDomain (fun s x => ψ (x, s)) (fun s i a x => g i a (x, s)) ∧ normSquared (fun s x => ψ (x, s)) = 1 := by
  obtain ⟨⟨hL2, hanti⟩, hnorm, ⟨hc1, hc2⟩, hgrad⟩ := h
  refine ⟨⟨fun π s => (ae_cfg_iff.1 (hanti π)) s, ?_, fun s => memLp2_cfg_iff.1 hL2 s,
    fun s i a => memLp2_cfg_iff.1 (hgrad i a).1 s, fun s i => ?_, fun s i j _ => ?_⟩, ?_⟩
  · intro s i a φ hφ hs
    have hw := (hgrad i a).2 (fun x => (φ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ)
      (hs.comp_left Complex.ofReal_zero) s
    rw [posMeasure_eq] at hw
    simp only [fderiv_ofReal (hφ.differentiable (by simp))] at hw
    simp only [coordinateDirection]
    simpa only [mul_comm] using hw
  · simpa [mul_comm] using integrable_cfg_iff.1 (hc1 i) s
  · simpa [mul_comm] using integrable_cfg_iff.1 (hc2 i j) s
  · unfold normSquared
    rw [← integral_cfg (integrable_cfg_iff.1 (hL2.integrable_norm_pow two_ne_zero))]
    exact hnorm

/-- A frozen form-domain state of norm one is a reader-C admissible state. -/
lemma FD_to_C {N : ℕ} {χ : Wavefunction N} {h : Gradient N} (hD : FormDomain χ h) (hn : normSquared χ = 1) :
    ReaderC.FormElt N (fun p => χ p.2 p.1) (fun i a p => h p.2 i a p.1) := by
  obtain ⟨hanti, hweak, hL2, hgL2, hnuc, hpair⟩ := hD
  have hpsi : MemLp (fun p : ReaderC.Conf N => χ p.2 p.1) 2 (ReaderC.cfgMeasure N) := memLp2_cfg_iff.2 hL2
  refine ⟨⟨hpsi, fun π => ae_cfg_iff.2 fun s => hanti π s⟩, ?_, ⟨fun i => ?_, fun i l => ?_⟩,
    fun i k => ⟨memLp2_cfg_iff.2 fun s => hgL2 s i k, ?_⟩⟩
  · unfold ReaderC.IsNormalized
    rw [integral_cfg (integrable_cfg_iff.1 (hpsi.integrable_norm_pow two_ne_zero))]
    exact hn
  · exact integrable_cfg_iff.2 fun s => by simpa [mul_comm] using hnuc s i
  · refine integrable_cfg_iff.2 fun s => ?_
    rcases lt_trichotomy i l with hil | rfl | hli
    · simpa [mul_comm] using hpair s i l hil
    · simp
    · have := hpair s l i hli
      have e : (fun x : Configuration N => ‖x l - x i‖⁻¹ * ‖χ s x‖ ^ 2)
          = fun x => ‖χ s x‖ ^ 2 * ‖x i - x l‖⁻¹ := funext fun x => by rw [norm_sub_rev, mul_comm]
      rw [e] at this; exact this
  · intro φ hφ hs s
    rw [posMeasure_eq]
    refine weak_complex (hL2 s) (hgL2 s i k) _ (fun φr hr hrs => ?_) φ hφ hs
    have := hweak s i k φr hr hrs
    simp only [coordinateDirection] at this
    simpa only [mul_comm] using this

/-- `C_GroundToFrozen` of `ClosureRadii.lean`, restated verbatim. -/
def C_GroundToFrozen : Prop :=
  ∀ (n : ℕ) (ψ : ReaderC.Conf (n + 1) → ℂ), ReaderC.IsNeutralGround (n + 1) ψ →
    IsNormalizedGroundState (n + 1) (fun s x => ψ (x, s))

theorem c_groundToFrozen : C_GroundToFrozen := by
  intro n ψ ⟨g, hFE, hv⟩
  obtain ⟨hD, hn⟩ := C_to_FD hFE
  refine ⟨fun s i a x => g i a (x, s), hD, hn, fun χ h hχ hχn => ?_⟩
  have hC := FD_to_C hχ hχn
  have hle : ReaderC.energyE (n + 1) (n + 1) ≤
      ((ReaderC.formValue (n + 1) (n + 1) (fun p => χ p.2 p.1) (fun i a p => h p.2 i a p.1) : ℝ) : EReal) := by
    unfold ReaderC.energyE
    rw [if_neg (Nat.succ_ne_zero n)]
    exact sInf_le ⟨_, ⟨_, _, hC, rfl⟩, rfl⟩
  rw [← hv, EReal.coe_le_coe_iff] at hle
  rw [energy_eq (n + 1) ψ g (fun i k => (hFE.2.2.2 i k).1) hFE.2.2.1]
  have e2 := energy_eq (n + 1) (fun p => χ p.2 p.1) (fun i a p => h p.2 i a p.1)
    (fun i k => (hC.2.2.2 i k).1) hC.2.2.1
  exact hle.trans_eq e2.symm


/-! ## The radius bridge -/

/-- general tool: an integrable function on `Fin (n+1) → E` gives an integrable function of `(a, y)` through
`Fin.cons a y` (the measure-preserving `piFinSuccAbove` at `0`). -/
lemma cons_integrable {n : ℕ} {f : (Fin (n + 1) → Position) → ℝ} (hf : Integrable f volume) :
    Integrable (fun p : Position × (Fin n → Position) => f (Fin.cons p.1 p.2))
      ((volume : Measure Position).prod (Measure.pi fun _ : Fin n => (volume : Measure Position))) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure Position)) 0).symm
  have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) => Position) 0).symm.measurableEmbedding).2 (by rwa [← volume_pi])
  have e : (f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Position) 0).symm)
      = fun p : Position × (Fin n → Position) => f (Fin.cons p.1 p.2) := by
    funext p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  rw [e] at h2
  exact h2

/-- `C_RadiusBridge` of `ClosureRadii.lean`, restated verbatim. -/
def C_RadiusBridge : Prop :=
  ∀ (n m : ℕ) (ψ : ReaderC.Conf (n + 1) → ℂ), 1 ≤ m → ReaderC.IsNeutralGround (n + 1) ψ →
    ReaderC.radiusR m (ReaderC.neutralDensity (n + 1) ψ)
      = ((radius (fun s x => ψ (x, s)) m : ℝ) : EReal)

section Radius

variable {n : ℕ} {ψ : ReaderC.Conf (n + 1) → ℂ}

lemma slice_int (hL2 : MemLp ψ 2 (ReaderC.cfgMeasure (n + 1))) (s : Spins (n + 1)) :
    Integrable (fun p : Position × (Fin n → Position) => ‖ψ (Fin.cons p.1 p.2, s)‖ ^ 2)
      ((volume : Measure Position).prod (Measure.pi fun _ : Fin n => (volume : Measure Position))) :=
  cons_integrable (f := fun z => ‖ψ (z, s)‖ ^ 2) ((memLp2_cfg_iff.1 hL2 s).integrable_norm_pow two_ne_zero)

lemma density_nonneg (x : Position) : 0 ≤ density (fun s z => ψ (z, s)) x := by
  unfold density
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => integral_nonneg fun y => by positivity)

lemma density_int (hL2 : MemLp ψ 2 (ReaderC.cfgMeasure (n + 1))) :
    Integrable (density (fun s z => ψ (z, s))) volume := by
  unfold density
  refine (integrable_finsetSum _ fun σ _ => ?_).const_mul _
  exact (slice_int hL2 σ).integral_prod_left

lemma density_ae (hL2 : MemLp ψ 2 (ReaderC.cfgMeasure (n + 1))) :
    ∀ᵐ x : Position, ReaderC.neutralDensity (n + 1) ψ x
      = ENNReal.ofReal (density (fun s z => ψ (z, s)) x) := by
  have hall : ∀ᵐ x : Position, ∀ s : Spins (n + 1),
      Integrable (fun y => ‖ψ (Fin.cons x y, s)‖ ^ 2) (Measure.pi fun _ : Fin n => (volume : Measure Position)) :=
    ae_all_iff.2 fun s => (slice_int hL2 s).prod_right_ae
  filter_upwards [hall] with x hx
  rw [← volume_pi] at hx
  simp only [ReaderC.neutralDensity, density]
  have hsum : ∀ s ∈ (Finset.univ : Finset (Spins (n + 1))),
      0 ≤ ∫ y : Configuration n, ‖ψ (Fin.cons x y, s)‖ ^ 2 := fun s _ => integral_nonneg fun y => by positivity
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg hsum]
  congr 1
  · rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hx s) (ae_of_all _ fun y => by positivity), ReaderC.posMeasure,
      ← volume_pi]

lemma ext_meas (r : ℝ) : MeasurableSet {x : Position | r < ‖x‖} :=
  measurableSet_lt measurable_const measurable_norm

lemma key (hL2 : MemLp ψ 2 (ReaderC.cfgMeasure (n + 1))) (r : ℝ) :
    ∫⁻ x in {x : Position | r < ‖x‖}, ReaderC.neutralDensity (n + 1) ψ x
      = ENNReal.ofReal (exteriorMass (fun s z => ψ (z, s)) r) := by
  unfold exteriorMass
  rw [ofReal_integral_eq_lintegral_ofReal (density_int hL2).integrableOn
    (ae_of_all _ fun x => density_nonneg x)]
  exact lintegral_congr_ae (ae_restrict_of_ae (density_ae hL2))

lemma ext_tendsto (hL2 : MemLp ψ 2 (ReaderC.cfgMeasure (n + 1))) :
    Tendsto (fun k : ℕ => exteriorMass (fun s z => ψ (z, s)) k) atTop (nhds 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := density (fun s z => ψ (z, s)))
    (s := fun k : ℕ => {x : Position | (k : ℝ) < ‖x‖}) (fun k => ext_meas k)
    (fun a b hab x (hx : (b : ℝ) < ‖x‖) => (show (a : ℝ) < ‖x‖ from lt_of_le_of_lt (Nat.cast_le.2 hab) hx)) ⟨0, (density_int hL2).integrableOn⟩
  have he : (⋂ k : ℕ, {x : Position | (k : ℝ) < ‖x‖}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    exact ⟨k, hk⟩
  rw [he, Measure.restrict_empty, integral_zero_measure] at h
  exact h

theorem c_radiusBridge : C_RadiusBridge := by
  rintro n m ψ hm ⟨g, hFE, -⟩
  have hL2 := hFE.1.1
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ exteriorMass (fun s z => ψ (z, s)) r ≤ m}
  have hS : {r : ℝ | 0 ≤ r ∧ ∫⁻ x in {x : ReaderC.E3 | r < ‖x‖}, ReaderC.neutralDensity (n + 1) ψ x
      ≤ ENNReal.ofReal (m : ℝ)} = S := by
    ext r
    simp only [Set.mem_setOf_eq, S]
    rw [key hL2 r, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg m)]
  have hne : S.Nonempty := by
    have hev := (ext_tendsto hL2).eventually (gt_mem_nhds (show (0 : ℝ) < m by exact_mod_cast hm))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨k, Nat.cast_nonneg k, hk.le⟩
  have hbd : BddBelow S := ⟨0, fun r hr => hr.1⟩
  unfold ReaderC.radiusR radius
  rw [hS]
  exact (Monotone.map_csInf_of_continuousAt continuous_coe_real_ereal.continuousAt
    (fun _ _ h => EReal.coe_le_coe_iff.2 h) hne hbd).symm


/-- Junk scan of the frozen radii statement (run 2026-12-18T1827Z): for every frozen state with `L²` spin components
(every `FormDomain` state, in particular every normalized ground state) and every `m ≥ 1`, the set whose `sInf` is
`radius ψ m` is nonempty and bounded below by `0`, so `radius ψ m` is its greatest lower bound (never the junk
`sInf ∅ = 0`); the density is integrable, so `exteriorMass` is a genuine integral. -/
theorem radius_genuine {n : ℕ} (ψ : Wavefunction (n + 1)) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (density ψ) volume ∧
    {r : ℝ | 0 ≤ r ∧ exteriorMass ψ r ≤ m}.Nonempty ∧ BddBelow {r : ℝ | 0 ≤ r ∧ exteriorMass ψ r ≤ m} ∧
    IsGLB {r : ℝ | 0 ≤ r ∧ exteriorMass ψ r ≤ m} (radius ψ m) := by
  have hL2 : MemLp (fun p : ReaderC.Conf (n + 1) => ψ p.2 p.1) 2 (ReaderC.cfgMeasure (n + 1)) :=
    memLp2_cfg_iff.2 hψ
  have ht : Tendsto (fun k : ℕ => exteriorMass ψ k) atTop (nhds 0) :=
    ext_tendsto (ψ := fun p : ReaderC.Conf (n + 1) => ψ p.2 p.1) hL2
  have hd : Integrable (density ψ) volume := density_int (ψ := fun p : ReaderC.Conf (n + 1) => ψ p.2 p.1) hL2
  have hne : {r : ℝ | 0 ≤ r ∧ exteriorMass ψ r ≤ m}.Nonempty := by
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < m by exact_mod_cast hm))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨k, Nat.cast_nonneg k, hk.le⟩
  have hbd : BddBelow {r : ℝ | 0 ≤ r ∧ exteriorMass ψ r ≤ m} := ⟨0, fun r hr => hr.1⟩
  exact ⟨hd, hne, hbd, isGLB_csInf hne hbd⟩

end Radius

#print axioms c_radiusBridge
#print axioms radius_genuine

end

end ClosureIonRadii

#print axioms ClosureIonRadii.c_groundToFrozen
