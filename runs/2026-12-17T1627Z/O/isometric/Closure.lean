import Closure.IsometricBridge
import Readings.isometric

/-!
# O83, isometric immersion (`IsometricImmersion`, scope document 334): closures (run 2026-12-17T1627Z)

The frozen theorem `exists_local_metric_without_local_immersion` is written with manifold calculus on the open
square as an `Opens` subtype; `Closure.IsometricBridge` proves the bridge (`mfderiv` of a restriction to an open
set is `fderiv`, `ContMDiff` on the subtype from `ContDiffOn`) and restates the frozen theorem with `fderiv`
(`frozen_fderiv`). Here each reader's Theorem A (both sentences) is derived from it through a linear change of
coordinates: reader A and C on `ℝ × ℝ`, reader B on `EuclideanSpace ℝ (Fin 2)`, reader C's target `Fin 3 → ℝ`
with the dot product.
-/

namespace ClosureIsometric

open OAI.SmoothLocal.Geometry Set
open scoped Matrix ContDiff InnerProductSpace

/-- The generic transport: a reader-coordinate immersion gives a frozen-coordinate one. -/
theorem transport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (eX : X ≃L[ℝ] Coord)
    (b : Fin 2 → X) (hb : ∀ v : Coord, eX.symm v = ∑ i, v i • b i)
    (G : Coord → Matrix (Fin 2) (Fin 2) ℝ)
    (hno : ∀ U : Set Coord, IsOpen U → (0 : Coord) ∈ U → U ⊆ square → ∀ F : Coord → Ambient,
        ContDiffOn ℝ ∞ F U →
        ¬ ∀ p ∈ U, ∀ v w : Coord, inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) = v ⬝ᵥ (G p *ᵥ w))
    (U : Set X) (hU : IsOpen U) (h0 : (0 : X) ∈ U) (hUS : ∀ x ∈ U, eX x ∈ square)
    (F : X → Ambient) (hF : ContDiffOn ℝ ∞ F U)
    (hiso : ∀ x ∈ U, ∀ i j, inner ℝ (fderiv ℝ F x (b i)) (fderiv ℝ F x (b j)) = G (eX x) i j) :
    False := by
  refine hno (eX.symm ⁻¹' U) (hU.preimage eX.symm.continuous) (by simpa using h0)
    (fun p hp => by simpa using hUS _ hp) (F ∘ eX.symm)
    (hF.comp eX.symm.contDiff.contDiffOn (fun p hp => hp)) (fun p hp v w => ?_)
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  have h := fun i j => hiso _ hp i j
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hb v, hb w]
  simp only [Fin.sum_univ_two, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, h, dotProduct, Matrix.mulVec, conj_trivial]
  ring

theorem posForm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (M *ᵥ v) := by
  have := hM.dotProduct_mulVec_pos hv
  simpa using this

theorem symm_of_posDef {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (i j : Fin 2) : M i j = M j i := by
  have := hM.1.apply i j
  simpa using this.symm

/-! ## Reader B (`EuclideanSpace ℝ (Fin 2)`) -/

noncomputable abbrev eP : ReaderB.Plane ≃L[ℝ] Coord := EuclideanSpace.equiv (Fin 2) ℝ

theorem eP_square {x : ReaderB.Plane} (hx : x ∈ ReaderB.Square) : eP x ∈ square := by
  intro i
  have := abs_lt.1 (hx i)
  simpa [eP, square] using this

theorem eP_symm_sum (v : Coord) : eP.symm v = ∑ i, v i • ReaderB.e i := by
  ext k
  fin_cases k <;> simp [ReaderB.e, eP]

theorem closure_B_readingTheoremA : type_of% @ReaderB.readingTheoremA := by
  obtain ⟨G, hGs, hGp, hno⟩ := frozen_fderiv
  refine ⟨fun i j x => G (eP x) i j, ⟨fun i j => (hGs i j).comp eP.contDiff.contDiffOn
      (fun x hx => eP_square hx), fun i j x hx => symm_of_posDef (hGp _ (eP_square hx)) i j,
      fun x hx v hv => ?_⟩, fun U hU h0 hUS => ?_, fun U hU h0 hUS => ?_⟩
  · have := posForm (hGp _ (eP_square hx)) v hv
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at this ⊢
    linarith
  · rintro ⟨F, hF, hiso, -⟩
    exact transport eP ReaderB.e eP_symm_sum G hno U hU h0 (fun x hx => eP_square (hUS hx)) F hF hiso
  · rintro ⟨F, ⟨hF, hiso, -⟩, -⟩
    exact transport eP ReaderB.e eP_symm_sum G hno U hU h0 (fun x hx => eP_square (hUS hx)) F hF hiso

/-! ## Readers A and C (`ℝ × ℝ`) -/

noncomputable abbrev eA : (ℝ × ℝ) ≃L[ℝ] Coord := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

theorem eA_square {x : ℝ × ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) : eA x ∈ square := by
  intro i
  fin_cases i
  · simpa [eA, square] using hx.1
  · simpa [eA, square] using hx.2

theorem eA_symm_sum (v : Coord) : eA.symm v = ∑ i, v i • ReaderA.coordVec i := by
  ext <;> simp [eA, ReaderA.coordVec]

theorem eA_symm_sumC (v : Coord) : eA.symm v = ∑ i, v i • ReaderC.basis i := by
  ext <;> simp [eA, ReaderC.basis]

theorem closure_A_reading_theoremA : type_of% @ReaderA.reading_theoremA := by
  obtain ⟨G, hGs, hGp, hno⟩ := frozen_fderiv
  refine ⟨fun x => G (eA x), ⟨fun i j => (hGs i j).comp eA.contDiff.contDiffOn
      (fun x hx => eA_square hx), fun x hx => hGp _ (eA_square hx)⟩, fun U hU => ?_, fun U hU => ?_⟩
  · rintro ⟨F, hF, -, hiso⟩
    exact transport eA ReaderA.coordVec eA_symm_sum G hno U hU.1 hU.2.1
      (fun x hx => eA_square (hU.2.2 hx)) F hF hiso
  · rintro ⟨F, ⟨hF, -, hiso⟩, -⟩
    exact transport eA ReaderA.coordVec eA_symm_sum G hno U hU.1 hU.2.1
      (fun x hx => eA_square (hU.2.2 hx)) F hF hiso

noncomputable abbrev eT : Ambient ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ

theorem inner_eT (a b : Fin 3 → ℝ) : inner ℝ (eT.symm a) (eT.symm b) = a ⬝ᵥ b := by
  simp [eT, dotProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem C_to_frozen {G : Coord → Matrix (Fin 2) (Fin 2) ℝ}
    (hno : ∀ U : Set Coord, IsOpen U → (0 : Coord) ∈ U → U ⊆ square → ∀ F : Coord → Ambient,
        ContDiffOn ℝ ∞ F U →
        ¬ ∀ p ∈ U, ∀ v w : Coord, inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) = v ⬝ᵥ (G p *ᵥ w))
    (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → (Fin 3 → ℝ))
    (h : ReaderC.IsSmoothIsometricImmersion (fun x => G (eA x)) U F) : False := by
  obtain ⟨hU, h0, hUS, hF, hiso⟩ := h
  refine transport eA ReaderC.basis eA_symm_sumC G hno U hU h0 (fun x hx => eA_square (hUS hx))
    (eT.symm ∘ F) (eT.symm.contDiff.comp_contDiffOn hF) (fun x hx i j => ?_)
  have hd : fderiv ℝ (eT.symm ∘ F) x = (eT.symm : (Fin 3 → ℝ) →L[ℝ] Ambient).comp (fderiv ℝ F x) :=
    eT.symm.comp_fderiv
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, inner_eT]
  exact hiso x hx i j

theorem closure_C_reading_theorem_A : type_of% @ReaderC.reading_theorem_A := by
  obtain ⟨G, hGs, hGp, hno⟩ := frozen_fderiv
  refine ⟨fun x => G (eA x), ⟨fun p hp i j => symm_of_posDef (hGp _ (eA_square hp)) i j,
      fun i j => (hGs i j).comp eA.contDiff.contDiffOn (fun x hx => eA_square hx),
      fun p hp v hv => posForm (hGp _ (eA_square hp)) v hv⟩, ?_, ?_⟩
  · rintro ⟨U, F, h⟩
    exact C_to_frozen hno U F h
  · rintro ⟨U, F, h, -⟩
    exact C_to_frozen hno U F h

end ClosureIsometric

#print axioms ClosureIsometric.closure_A_reading_theoremA
#print axioms ClosureIsometric.closure_B_readingTheoremA
#print axioms ClosureIsometric.closure_C_reading_theorem_A
