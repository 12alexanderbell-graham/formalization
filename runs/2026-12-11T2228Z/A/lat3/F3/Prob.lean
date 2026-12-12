import F3.Defs
import Closure.Bridge3Final

/-! # R3: reader F's probability space and SIVP condition in reader B's form (run 2026-12-11T2228Z), so that run
1028Z's `Bridge3.failC_B` and `Bridge3.condSIVP_B` apply. Statements fixed. -/

namespace F3

open MeasureTheory
open scoped ENNReal

theorem r3_fibre {N k q : ℕ} {Ω : Type} (A : Ω → Matrix (Fin k) (Fin N) (ZMod q))
    (a0 : Fin N → Fin k → ZMod q) :
    (fun ω => colsF (A ω)) ⁻¹' {a0} = {ω | A ω = Matrix.of fun r i => a0 i r} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro h; subst h; ext r i; rfl
  · rintro h; rw [h]; rfl

theorem contGauss_eq (α : ℝ) (hα : 0 < α) : ReaderLat3F.contGauss α = ReaderLat3B.noiseMeasure α := by
  have h0 : (0:ℝ) ≤ α ^ 2 / (2 * Real.pi) := by positivity
  have hv : (α ^ 2 / (2 * Real.pi)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  unfold ReaderLat3F.contGauss ReaderLat3B.noiseMeasure
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv]
  congr 1
  funext x
  simp only [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def,
    Real.coe_toNNReal _ h0, sub_zero]
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 : 2 * Real.pi * (α ^ 2 / (2 * Real.pi)) = α ^ 2 := by field_simp
  rw [h1, Real.sqrt_sq hα.le]
  congr 3
  field_simp

theorem hyps_B {N k q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → Matrix (Fin k) (Fin N) (ZMod q)) (e : Ω → Fin N → ℝ)
    (Z : Ω → Fin N → Fin N → ℤ)
    (hAm : ∀ A₀, MeasurableSet {ω | A ω = A₀}) (he : Measurable e) (hZm : ∀ Z₀, MeasurableSet {ω | Z ω = Z₀})
    (hlaw : ∀ A₀ (S : Set (Fin N → ℝ)), MeasurableSet S →
      P {ω | A ω = A₀ ∧ e ω ∈ S} =
        ((q : ENNReal) ^ (k * N))⁻¹ * Measure.pi (fun _ : Fin N => ReaderLat3F.contGauss α) S)
    (hCI : ∀ A₀ Z₀ (S : Set (Fin N → ℝ)), MeasurableSet S →
      P {ω | A ω = A₀ ∧ Z ω = Z₀ ∧ e ω ∈ S} * P {ω | A ω = A₀} =
        P {ω | A ω = A₀ ∧ Z ω = Z₀} * P {ω | A ω = A₀ ∧ e ω ∈ S}) :
    Measurable (fun ω => colsF (A ω)) ∧ Measurable Z ∧
    (∀ (a0 : Fin N → Fin k → ZMod q) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P ((fun ω => colsF (A ω)) ⁻¹' {a0} ∩ e ⁻¹' S) =
        (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) S) ∧
    (∀ (a0 : Fin N → Fin k → ZMod q) (T : Set (Fin N → Fin N → ℤ)) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P ((fun ω => colsF (A ω)) ⁻¹' {a0} ∩ Z ⁻¹' T ∩ e ⁻¹' S) * P ((fun ω => colsF (A ω)) ⁻¹' {a0}) =
        P ((fun ω => colsF (A ω)) ⁻¹' {a0} ∩ Z ⁻¹' T) * P ((fun ω => colsF (A ω)) ⁻¹' {a0} ∩ e ⁻¹' S)) := by
  have hF : ∀ a0 : Fin N → Fin k → ZMod q, MeasurableSet ((fun ω => colsF (A ω)) ⁻¹' {a0}) :=
    fun a0 => by rw [r3_fibre]; exact hAm _
  have hZ : Measurable Z := measurable_to_countable' fun Z₀ => hZm Z₀
  refine ⟨measurable_to_countable' hF, hZ, ?_, ?_⟩
  · intro a0 S hS
    rw [r3_fibre, ← pow_mul, ← contGauss_eq α hα, ← hlaw _ S hS]
    rfl
  · intro a0 T S hS
    rw [r3_fibre]
    set A₀ : Matrix (Fin k) (Fin N) (ZMod q) := Matrix.of fun r i => a0 i r
    have hFm : MeasurableSet {ω | A ω = A₀} := hAm A₀
    have hT : MeasurableSet (Z ⁻¹' T) := hZ (Set.to_countable T).measurableSet
    have key : ∀ E, P (Z ⁻¹' T ∩ E) = ∑' b : T, P (Z ⁻¹' {(b : Fin N → Fin N → ℤ)} ∩ E) := by
      intro E
      rw [← Measure.restrict_apply hT, ← tsum_measure_preimage_singleton (Set.to_countable T)
        (fun y _ => hZm y)]
      congr 1
      funext b
      exact Measure.restrict_apply (hZm b)
    have e1 : {ω | A ω = A₀} ∩ Z ⁻¹' T ∩ e ⁻¹' S = Z ⁻¹' T ∩ ({ω | A ω = A₀} ∩ e ⁻¹' S) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]; tauto
    have e2 : {ω | A ω = A₀} ∩ Z ⁻¹' T = Z ⁻¹' T ∩ {ω | A ω = A₀} := Set.inter_comm _ _
    rw [e1, e2, key, key, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1
    funext b
    have h := hCI A₀ b S hS
    have e3 : Z ⁻¹' {(b : Fin N → Fin N → ℤ)} ∩ ({ω | A ω = A₀} ∩ e ⁻¹' S) =
        {ω | A ω = A₀ ∧ Z ω = b ∧ e ω ∈ S} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage,
        Set.mem_singleton_iff]; tauto
    have e4 : Z ⁻¹' {(b : Fin N → Fin N → ℤ)} ∩ {ω | A ω = A₀} = {ω | A ω = A₀ ∧ Z ω = b} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage,
        Set.mem_singleton_iff]; tauto
    rw [e3, e4, h]
    rfl

theorem sivp_B {N k q : ℕ} (γ : ℝ) (A₀ : Matrix (Fin k) (Fin N) (ZMod q)) (z : Fin N → Fin N → ℤ)
    (h : ReaderLat3F.IsSIVPSolution γ A₀ z) :
    ReaderLat3B.IsSIVPSol (ReaderLat3B.qaryLattice (Matrix.of fun r j => colsF A₀ j r)) γ
      (fun i j => ((z i j : ℤ) : ℝ)) := by
  obtain ⟨hmem, hli, hnorm⟩ := h
  have hL : ReaderLat3B.lambdaN (ReaderLat3B.qaryLattice (Matrix.of fun r j => colsF A₀ j r)) =
      ReaderLat3F.lambdaN A₀ := by
    unfold ReaderLat3B.lambdaN ReaderLat3F.lambdaN
    congr 1
    ext r
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨v, hv, hall⟩
      choose z hz hzA using fun i => (hall i).1
      have hvz : v = fun j i => (z j i : ℝ) := funext fun j => funext fun i => hz j i
      subst hvz
      exact ⟨z, fun j => hzA j, hv, fun j => (hall j).2⟩
    · rintro ⟨v, hv, hli, hn⟩
      exact ⟨fun j i => (v j i : ℝ), hli, fun j => ⟨⟨v j, fun i => rfl, hv j⟩, hn j⟩⟩
  refine ⟨hli, fun j => ⟨⟨z j, fun i => rfl, hmem j⟩, ?_⟩⟩
  rw [hL]
  exact hnorm j

#print axioms contGauss_eq
#print axioms hyps_B
#print axioms sivp_B

end F3
