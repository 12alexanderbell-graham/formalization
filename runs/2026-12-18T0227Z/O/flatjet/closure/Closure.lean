import Closure.FlatJet.MetricFlat
import Closure.FlatJet.ReaderJets

/-!
# O83 flat-jet corollary: closures of the three blind readings (run 2026-12-18T0227Z)

Readings committed alone in run 2026-12-18T0027Z (`runs/2026-12-18T0027Z/O/flatjet/{A,B,C}/reading.lean`). The frozen
`exists_local_metric_without_local_immersion` is existential in the metric and says nothing about its jet, so each
reading is closed from OpenAI's own construction, kernel-checked in its library: `counterexampleMetric` is smooth and
positive definite on the square (`counterexampleMetric_smoothPositive`), has no `C^∞` isometric immersion of any open
`U ∋ 0` inside the square (`counterexampleMetric_no_local_isometric_immersion`), and every entry of
`counterexampleMetric − I` is flat at `0` (`counterexampleMetric_entry_flat`, this run, from the library's jet facts
and the jet lemma `jet_flat_warped`). Each reader's coordinates `ℝ × ℝ` are moved to OpenAI's `Fin 2 → ℝ` by
`eA = (finTwoArrow).symm`; the immersion transport is the one of `runs/2026-12-17T1627Z/O/isometric/Closure.lean`,
copied here because that module imports another set of readings with the same namespaces.
-/

namespace TargetO.FlatJet.ClosureFJ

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

/-- OpenAI's no-immersion theorem in the form `transport` takes. -/
theorem hno : ∀ U : Set Coord, IsOpen U → (0 : Coord) ∈ U → U ⊆ square → ∀ F : Coord → Ambient,
    ContDiffOn ℝ ∞ F U →
    ¬ ∀ p ∈ U, ∀ v w : Coord, inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) =
      v ⬝ᵥ (counterexampleMetric p *ᵥ w) :=
  fun _ hU h0 hUS F hF hall => counterexampleMetric_no_local_isometric_immersion hU hUS h0 F ⟨hF, hall⟩

theorem hGs (i j : Fin 2) : ContDiffOn ℝ ∞ (fun p => counterexampleMetric p i j) square :=
  counterexampleMetric_smoothPositive.1 i j

theorem hGp {p : Coord} (hp : p ∈ square) : (counterexampleMetric p).PosDef :=
  counterexampleMetric_smoothPositive.2 p hp

noncomputable abbrev eA : (ℝ × ℝ) ≃L[ℝ] Coord := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

theorem eA_square {x : ℝ × ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) : eA x ∈ square := by
  intro i
  fin_cases i
  · simpa [eA, square] using hx.1
  · simpa [eA, square] using hx.2

theorem eA_open : IsOpen (eA ⁻¹' square) := OAI.SmoothLocal.ODE.coordinate_square_isOpen.preimage eA.continuous

theorem eA_zero_mem : (0 : ℝ × ℝ) ∈ eA ⁻¹' square := by
  show eA 0 ∈ square
  rw [map_zero]; exact Library.zero_mem_square

/-- The pulled-back metric. -/
noncomputable def gA (i j : Fin 2) (x : ℝ × ℝ) : ℝ := counterexampleMetric (eA x) i j

theorem gA_smooth (i j : Fin 2) : ContDiffOn ℝ ∞ (gA i j) (eA ⁻¹' square) :=
  (hGs i j).comp eA.contDiff.contDiffOn (fun _ hx => hx)

theorem gA_smooth_sq (i j : Fin 2) : ContDiffOn ℝ ∞ (gA i j) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
  (gA_smooth i j).mono (fun _ hx => eA_square hx)

/-- `gA − δ` is flat at the origin, entrywise. -/
theorem gA_flat (i j : Fin 2) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => gA i j x - (if i = j then 1 else 0)) 0 = 0 := by
  have := flat_comp_equiv eA (g := fun q => counterexampleMetric q i j - (if i = j then 1 else 0)) (y := 0)
    (by rw [map_zero]; exact Library.counterexampleMetric_entry_flat i j) n
  exact this

theorem gA_sub_smooth (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => gA i j x - (if i = j then 1 else 0)) (eA ⁻¹' square) :=
  (gA_smooth i j).sub contDiffOn_const

theorem gA_posForm {x : ℝ × ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, v i * v j * gA i j x := by
  have := posForm (hGp (eA_square hx)) v hv
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, gA] at this ⊢
  linarith

/-! ## Reader A -/

theorem eA_symm_sumA (v : Coord) : eA.symm v = ∑ i, v i • ReaderA.coordVec i := by
  ext <;> simp [eA, ReaderA.coordVec]

/-- The `ReaderA.SmoothMetric` given by OpenAI's metric. -/
noncomputable def metricA : ReaderA.SmoothMetric where
  g := gA
  smooth := gA_smooth_sq
  symm := fun i j _ hp => symm_of_posDef (hGp (eA_square hp)) i j
  posDef := fun _ hp v hv => gA_posForm hp v hv

theorem A_no_imm (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬ ReaderA.IsSmoothIsometricImmersion metricA U F := by
  rintro ⟨hU, h0, hUS, hF, hiso, -⟩
  exact transport eA ReaderA.coordVec eA_symm_sumA counterexampleMetric hno U hU h0
    (fun x hx => eA_square (hUS hx)) F hF hiso

theorem closure_A_flatJet : type_of% @ReaderA.reading_flatJet := by
  refine ⟨metricA, A_no_imm, fun U F h => A_no_imm U F h.1, fun α i j => ?_⟩
  exact A_jet (gA_flat i j) α

/-! ## Reader B -/

theorem B_square {x : ℝ × ℝ} (hx : x ∈ ReaderB.square) : eA x ∈ square := eA_square hx

theorem eA_symm_sumB (v : Coord) :
    eA.symm v = ∑ i : Fin 2, v i • (if i = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) := by
  ext <;> simp [eA]

theorem B_metric : ReaderB.IsSmoothMetric gA :=
  ⟨gA_smooth_sq, fun _ hp i j => symm_of_posDef (hGp (B_square hp)) i j,
    fun _ hp v hv => by
      have := gA_posForm hp v hv
      simp only [Fin.sum_univ_two] at this ⊢
      linarith⟩

theorem B_no_imm (U : Set (ℝ × ℝ)) (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U) (hUS : U ⊆ ReaderB.square) :
    ¬ ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ReaderB.IsSmoothIsomImmersion gA U F := by
  rintro ⟨F, hF, hiso⟩
  exact transport eA (fun i => if i = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) eA_symm_sumB counterexampleMetric hno
    U hU h0 (fun x hx => B_square (hUS hx)) F hF hiso

theorem closure_B_flatJet : type_of% @ReaderB.readingFlatJet := by
  refine ⟨gA, B_metric, B_no_imm, fun α i j => ?_⟩
  have h := B_jet eA_open eA_zero_mem (gA_sub_smooth i j) (gA_flat i j) α
  simpa [ReaderB.kd] using h

theorem closure_B_theoremA : type_of% @ReaderB.readingTheoremA :=
  ⟨gA, B_metric, B_no_imm⟩

/-! ## Reader C -/

theorem eA_symm_sumC (v : Coord) : eA.symm v = ∑ i, v i • ReaderC.coordVec i := by
  ext <;> simp [eA, ReaderC.coordVec]

noncomputable abbrev eT : Ambient ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ

theorem inner_eT (a b : Fin 3 → ℝ) : inner ℝ (eT.symm a) (eT.symm b) = ∑ k, a k * b k := by
  simp [eT, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem C_no_imm (U : Set (ℝ × ℝ)) (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U) (hUS : U ⊆ ReaderC.square)
    (F : ℝ × ℝ → Fin 3 → ℝ) (h : ReaderC.IsSmoothIsometricImmersion gA U F) : False := by
  obtain ⟨hF, -, hiso⟩ := h
  refine transport eA ReaderC.coordVec eA_symm_sumC counterexampleMetric hno U hU h0
    (fun x hx => eA_square (hUS hx)) (eT.symm ∘ F) (eT.symm.contDiff.comp_contDiffOn hF) (fun x hx i j => ?_)
  have hd : fderiv ℝ (eT.symm ∘ F) x = (eT.symm : (Fin 3 → ℝ) →L[ℝ] Ambient).comp (fderiv ℝ F x) :=
    eT.symm.comp_fderiv
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, inner_eT]
  exact hiso x hx i j

theorem C_metric : ReaderC.IsSmoothPosDefMetric gA :=
  ⟨gA_smooth_sq, fun _ hp i j => symm_of_posDef (hGp (eA_square hp)) i j,
    fun _ hp v hv => by
      have := gA_posForm hp v hv
      simp only [Fin.sum_univ_two] at this ⊢
      linarith⟩

theorem C_thmA : ReaderC.TheoremAProperty gA :=
  ⟨C_metric, fun U hU h0 hUS =>
    ⟨fun ⟨F, h⟩ => C_no_imm U hU h0 hUS F h, fun ⟨F, h, _⟩ => C_no_imm U hU h0 hUS F h⟩⟩

theorem C_jets (α : ℕ × ℕ) (i j : Fin 2) :
    ReaderC.partialOrder (fun p => gA i j p - (if i = j then (1 : ℝ) else 0)) α (0 : ℝ × ℝ) = 0 :=
  C_jet (gA_flat i j) α

theorem closure_C_cor_flat_jet : type_of% @ReaderC.reading_cor_flat_jet := ⟨gA, C_thmA, C_jets⟩

theorem closure_C_theoremA : type_of% @ReaderC.reading_theoremA := ⟨gA, C_thmA⟩

theorem closure_C_abstract : type_of% @ReaderC.reading_abstract_first_sentence := ⟨gA, C_metric, C_jets⟩

end TargetO.FlatJet.ClosureFJ

#print axioms TargetO.FlatJet.ClosureFJ.closure_A_flatJet
#print axioms TargetO.FlatJet.ClosureFJ.closure_B_flatJet
#print axioms TargetO.FlatJet.ClosureFJ.closure_B_theoremA
#print axioms TargetO.FlatJet.ClosureFJ.closure_C_cor_flat_jet
#print axioms TargetO.FlatJet.ClosureFJ.closure_C_theoremA
#print axioms TargetO.FlatJet.ClosureFJ.closure_C_abstract
