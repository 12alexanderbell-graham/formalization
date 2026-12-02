import Readings.lattice
import ComparatorChallenges.TriangularGaussian

/-!
# Closure of the `lattice` family (O111), part 3: sharp Gaussian minorants (`TriangularGaussian`)

Imports `ComparatorChallenges.TriangularGaussian` only (its `OAI.AtomicTriangular.{Plane,b,A,…}`
clash with `TriangularEnergy` and `AtomicGaussian`).

## Links
* `ReaderA.reading_sharp_gaussian_minorants` → `OAI.AtomicTriangular.sharp_gaussian_minorants_with_construction`
  (closed).
* `ReaderB.readingSharpGaussian` → same (closed; complexified Schwartz function).
* `ReaderC.reading_sharp_gaussian_minorants` → same, composed with the isometry
  `eL : ℝ × ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` (closed).
The frozen conjunct `1 ≤ α → AtomicConstruction α f` is dropped: the readings do not formalize
the construction, so the frozen statement is stronger than all three readings.

Bridges: `latticeA_eq`, `triA_eq`, `mem_latticeC` (lattice); `dualA_iff`, `mem_dualC` (dual
lattice: the frozen `⟪a, w⟫ ∈ ℤ` vs the readers' `⟪w, a⟫ ∈ ℤ`, symmetric); `gauss_eq`, `gaussC`
(`exp (-π α |x|²)`); `realFourier` is `𝓕` of the complexification by definition, and reader C's
explicit integral is it at `eL ξ` (`fourierT_eq`).
-/
/-! Alternative to `Closure2.lean`: the same three readings from the second frozen Gaussian statement. -/

namespace LatticeClosure3
open MeasureTheory Filter Topology Metric
open scoped ENNReal FourierTransform

noncomputable section

abbrev Pl := OAI.AtomicTriangular.Plane

lemma frozen_b_pos : 0 < OAI.AtomicTriangular.b := by
  unfold OAI.AtomicTriangular.b; positivity

lemma tp0 (jk : ℤ × ℤ) : OAI.AtomicTriangular.triangularPoint jk 0 =
    (Real.sqrt OAI.AtomicTriangular.b)⁻¹ * ((jk.1 : ℝ) + (jk.2 : ℝ) / 2) := by
  simp [OAI.AtomicTriangular.triangularPoint]

lemma tp1 (jk : ℤ × ℤ) : OAI.AtomicTriangular.triangularPoint jk 1 =
    (Real.sqrt OAI.AtomicTriangular.b)⁻¹ * ((jk.2 : ℝ) * OAI.AtomicTriangular.b) := by
  simp [OAI.AtomicTriangular.triangularPoint]

lemma gauss_eq (α : ℝ) (x : Pl) :
    OAI.AtomicTriangular.gaussian α x = Real.exp (-(Real.pi * α * ‖x‖ ^ 2)) := by
  unfold OAI.AtomicTriangular.gaussian; congr 1; ring

lemma dualA_iff (S : Set Pl) (hS : S = OAI.AtomicTriangular.A) (w : Pl) :
    (∀ a ∈ S, ∃ z : ℤ, inner ℝ w a = (z : ℝ)) ↔ w ∈ OAI.AtomicTriangular.dualA := by
  subst hS
  simp only [OAI.AtomicTriangular.dualA, Set.mem_setOf_eq, real_inner_comm w]

/-! Reader A -/

lemma ptA (m n : ℤ) : ReaderA.b ^ (-(1 / 2 : ℝ)) • ((m : ℝ) • !₂[1, 0] + (n : ℝ) • !₂[1 / 2, ReaderA.b])
    = OAI.AtomicTriangular.triangularPoint (m, n) := by
  have hb := frozen_b_pos
  have hpow : ReaderA.b ^ (-(1 / 2 : ℝ)) = (Real.sqrt OAI.AtomicTriangular.b)⁻¹ := by
    show OAI.AtomicTriangular.b ^ (-(1 / 2 : ℝ)) = _
    rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
  rw [hpow]
  ext i; fin_cases i
  · simp [tp0]; ring
  · simp [tp1, ReaderA.b, OAI.AtomicTriangular.b]

lemma latticeA_eq : ReaderA.latticeA = OAI.AtomicTriangular.A := by
  ext x; constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨(m, n), (ptA m n).symm⟩
  · rintro ⟨⟨m, n⟩, rfl⟩; exact ⟨m, n, (ptA m n).symm⟩

theorem closure3_A_sharp_gaussian_minorants :
    type_of% @ReaderA.reading_sharp_gaussian_minorants := by
  intro α hα
  obtain ⟨f, hrad, hle, hpos, hint, hdual, -⟩ :=
    OAI.AtomicTriangular.sharp_gaussian_minorants_with_construction α hα
  refine ⟨f, hrad, fun x => ?_, hpos, fun a ha => ?_, fun w hw => ?_⟩
  · rw [ReaderA.gaussK, ← gauss_eq]; exact hle x
  · rw [ReaderA.gaussK, ← gauss_eq]
    rw [latticeA_eq] at ha
    exact hint a ha.1 ha.2
  · exact hdual w ((dualA_iff _ latticeA_eq w).1 hw.1) hw.2

/-! Reader B -/

lemma ptB (m n : ℤ) : ReaderB.bb ^ (-(1 / 2 : ℝ)) •
    ((m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[(1 : ℝ) / 2, ReaderB.bb])
    = OAI.AtomicTriangular.triangularPoint (m, n) := by
  have hb := frozen_b_pos
  have hpow : ReaderB.bb ^ (-(1 / 2 : ℝ)) = (Real.sqrt OAI.AtomicTriangular.b)⁻¹ := by
    show OAI.AtomicTriangular.b ^ (-(1 / 2 : ℝ)) = _
    rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
  rw [hpow]
  ext i; fin_cases i
  · simp [tp0]; ring
  · simp [tp1, ReaderB.bb, OAI.AtomicTriangular.b]

lemma triA_eq : ReaderB.triA = OAI.AtomicTriangular.A := by
  ext x; constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨(m, n), (ptB m n).symm⟩
  · rintro ⟨⟨m, n⟩, rfl⟩; exact ⟨m, n, (ptB m n).symm⟩

def cplx (f : SchwartzMap Pl ℝ) : SchwartzMap Pl ℂ :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f

lemma cplx_apply (f : SchwartzMap Pl ℝ) (x : Pl) : cplx f x = (f x : ℂ) := rfl

lemma fourier_cplx (f : SchwartzMap Pl ℝ) (ξ : Pl) :
    𝓕 (⇑(cplx f) : Pl → ℂ) ξ = OAI.AtomicTriangular.realFourier f ξ := rfl

theorem closure3_B_SharpGaussian : type_of% @ReaderB.readingSharpGaussian := by
  intro α hα
  obtain ⟨f, hrad, hle, hpos, hint, hdual, -⟩ :=
    OAI.AtomicTriangular.sharp_gaussian_minorants_with_construction α hα
  refine ⟨cplx f, ⟨fun x => by simp [cplx_apply], fun x y h => by
      rw [cplx_apply, cplx_apply, hrad x y h]⟩, fun x => ?_, fun ξ => ?_, fun a ha ha0 => ?_,
    fun w hw hw0 => ?_⟩
  · rw [cplx_apply, Complex.ofReal_re, ReaderB.kGauss, ← gauss_eq]; exact hle x
  · show _ ∧ _
    rw [fourier_cplx]; exact hpos ξ
  · rw [cplx_apply, Complex.ofReal_re, ReaderB.kGauss, ← gauss_eq]
    rw [triA_eq] at ha
    exact hint a ha ha0
  · rw [fourier_cplx]
    exact hdual w ((dualA_iff _ triA_eq w).1 hw) hw0

/-! Reader C -/

def eL : (ℝ × ℝ) ≃L[ℝ] Pl :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

@[simp] lemma eL_apply0 (p : ℝ × ℝ) : eL p 0 = p.1 := rfl
@[simp] lemma eL_apply1 (p : ℝ × ℝ) : eL p 1 = p.2 := rfl

lemma norm_eL_sq (p : ℝ × ℝ) : ‖eL p‖ ^ 2 = ReaderC.normSq p := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [ReaderC.normSq]

lemma normR_eq (p : ℝ × ℝ) : ReaderC.normR p = ‖eL p‖ := by
  rw [ReaderC.normR, ← norm_eL_sq, Real.sqrt_sq (norm_nonneg _)]

lemma inner_eL (p q : ℝ × ℝ) : inner ℝ (eL p) (eL q) = p.1 * q.1 + p.2 * q.2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma ptC (m n : ℤ) : eL (ReaderC.scaleA * ((m : ℝ) * 1 + (n : ℝ) * (1 / 2)),
    ReaderC.scaleA * ((m : ℝ) * 0 + (n : ℝ) * ReaderC.bConst))
    = OAI.AtomicTriangular.triangularPoint (m, n) := by
  have hb := frozen_b_pos
  have hpow : ReaderC.scaleA = (Real.sqrt OAI.AtomicTriangular.b)⁻¹ := by
    show OAI.AtomicTriangular.b ^ (-(1 / 2 : ℝ)) = _
    rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
  rw [hpow]
  ext i; fin_cases i
  · simp [tp0]; left; ring
  · simp [tp1, ReaderC.bConst, OAI.AtomicTriangular.b]

lemma mem_latticeC (x : ℝ × ℝ) : x ∈ ReaderC.latticeA ↔ eL x ∈ OAI.AtomicTriangular.A := by
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨(m, n), (ptC m n).symm⟩
  · rintro ⟨⟨m, n⟩, h⟩; exact ⟨m, n, eL.injective (h.symm.trans (ptC m n).symm)⟩

lemma mem_dualC (w : ℝ × ℝ) : w ∈ ReaderC.dualLatticeA ↔ eL w ∈ OAI.AtomicTriangular.dualA := by
  simp only [ReaderC.dualLatticeA, OAI.AtomicTriangular.dualA, Set.mem_setOf_eq]
  constructor
  · intro h a ha
    obtain ⟨k, hk⟩ := h (eL.symm a) ((mem_latticeC _).2 (by simpa using ha))
    refine ⟨k, ?_⟩
    rw [← eL.apply_symm_apply a, inner_eL, ← hk]; ring
  · intro h a ha
    obtain ⟨k, hk⟩ := h (eL a) ((mem_latticeC a).1 ha)
    exact ⟨k, by rw [← hk, inner_eL]; ring⟩

lemma eL_mp : MeasurePreserving eL volume volume := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  convert h using 1
  funext p; ext i; fin_cases i <;> rfl

lemma fourierT_eq (F : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ) :
    ReaderC.fourierT F ξ = 𝓕 (fun y => (F (eL.symm y) : ℂ)) (eL ξ) := by
  rw [Real.fourier_eq', ← eL_mp.integral_comp eL.toHomeomorph.measurableEmbedding]
  unfold ReaderC.fourierT
  congr 1; funext x
  simp only [ContinuousLinearEquiv.symm_apply_apply, inner_eL, smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring

def fC (f : SchwartzMap Pl ℝ) : SchwartzMap (ℝ × ℝ) ℝ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ eL f

lemma coe_fC (f : SchwartzMap Pl ℝ) : (⇑(fC f) : ℝ × ℝ → ℝ) = fun x => f (eL x) := rfl

lemma fourierT_fC (f : Pl → ℝ) (ξ : ℝ × ℝ) :
    ReaderC.fourierT (fun x => f (eL x)) ξ = OAI.AtomicTriangular.realFourier f (eL ξ) := by
  rw [fourierT_eq]; simp [OAI.AtomicTriangular.realFourier]

lemma gaussC (α : ℝ) (x : ℝ × ℝ) : ReaderC.kGauss α x = OAI.AtomicTriangular.gaussian α (eL x) := by
  rw [gauss_eq, norm_eL_sq]; rfl

theorem closure3_C_sharp_gaussian_minorants :
    type_of% @ReaderC.reading_sharp_gaussian_minorants := by
  intro α hα
  obtain ⟨f, hrad, hle, hpos, hint, hdual, -⟩ :=
    OAI.AtomicTriangular.sharp_gaussian_minorants_with_construction α hα
  refine ⟨fC f, fun x y h => ?_, fun x => ?_, fun ξ => ?_, fun a ha ha0 => ?_, fun w hw hw0 => ?_⟩
  · rw [coe_fC]; apply hrad
    rw [← normR_eq, ← normR_eq, ReaderC.normR, ReaderC.normR, h]
  · rw [coe_fC, gaussC]; exact hle _
  · rw [coe_fC, fourierT_fC]; exact ⟨(hpos _).2, (hpos _).1⟩
  · rw [coe_fC, gaussC]
    exact hint _ ((mem_latticeC a).1 ha) (by rwa [Ne, eL.map_eq_zero_iff])
  · rw [coe_fC, fourierT_fC]
    exact hdual _ ((mem_dualC w).1 hw) (by rwa [Ne, eL.map_eq_zero_iff])

end
end LatticeClosure3

#print axioms LatticeClosure3.closure3_A_sharp_gaussian_minorants
#print axioms LatticeClosure3.closure3_B_SharpGaussian
#print axioms LatticeClosure3.closure3_C_sharp_gaussian_minorants
