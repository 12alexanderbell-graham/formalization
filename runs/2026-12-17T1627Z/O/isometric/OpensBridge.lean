import ComparatorChallenges.IsometricImmersion

/-! The `Opens` bridge for O83: on an open subset `U` of a normed space, the manifold derivative of
`x ↦ f x` (a map on the subtype) is the Fréchet derivative of `f`. -/

namespace ClosureIsometric

open TopologicalSpace Manifold Set Filter Topology
open scoped ContDiff

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

theorem contMDiff_restrict {U : Opens E} {f : E → E'} (hf : ContDiffOn ℝ ∞ f U) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun x : U => f x) := by
  intro x
  rw [contMDiffAt_subtype_iff]
  exact (hf.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt

theorem mfderiv_restrict {U : Opens E} {f : E → E'} (hf : ContDiffOn ℝ ∞ f U) (x : U) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y : U => f y) x = fderiv ℝ f x := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y : U => f y) x :=
    (contMDiff_restrict hf x).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hev : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E') x (fun y : U => f y) =ᶠ[𝓝 (x : E)] f := by
    have h := U.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := x)
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply] at h
    filter_upwards [h] with y hy
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, Function.comp_apply]
    simp only [id, Function.comp_apply] at hy
    simp only [chartAt_self_eq, PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm,
      OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_coe, modelWithCornersSelf_partialEquiv,
      Function.comp_apply, id, OpenPartialHomeomorph.coe_coe_symm, PartialEquiv.refl_symm]
    rw [← hy]
  have hx : (extChartAt 𝓘(ℝ, E) x) x = (x : E) := by
    simp [extChartAt, OpenPartialHomeomorph.extend]
    first
    | rfl
    | simp [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ, hx, hev.fderiv_eq]
  ext v
  simp [tangentSpaceCastModel]
  rfl


/-! ## The frozen theorem in `fderiv` form on the coordinate square -/

open OAI.SmoothLocal.Geometry
open scoped Matrix

open Classical in
/-- The frozen metric extended by `0` off the square. -/
noncomputable def ext (g : coordinateSquareOpen → Matrix (Fin 2) (Fin 2) ℝ) (p : Coord) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if h : p ∈ square then g ⟨p, h⟩ else 0

theorem ext_of_mem (g : coordinateSquareOpen → Matrix (Fin 2) (Fin 2) ℝ) {p : Coord} (h : p ∈ square) :
    ext g p = g ⟨p, h⟩ := by
  simp [ext, h]

theorem ext_smooth (g : coordinateSquareOpen → Matrix (Fin 2) (Fin 2) ℝ)
    (hg : LocalSmoothPositive coordinateSquareOpen g) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p => ext g p i j) square := by
  intro p hp
  have h1 := hg.1 i j ⟨p, hp⟩
  have e : (fun q : coordinateSquareOpen => g q i j) = fun q : coordinateSquareOpen => ext g q i j := by
    funext q; rw [ext_of_mem g q.2]
  rw [e] at h1
  have h1' : ContMDiffAt 𝓘(ℝ, Coord) 𝓘(ℝ, ℝ) ∞ (fun p => ext g p i j) p :=
    (contMDiffAt_subtype_iff (U := coordinateSquareOpen) (f := fun p => ext g p i j) (x := ⟨p, hp⟩)).1 h1
  have h2 : ContDiffAt ℝ ∞ (fun p => ext g p i j) p := contMDiffAt_iff_contDiffAt.1 h1'
  exact h2.contDiffWithinAt

theorem frozen_fderiv :
    ∃ G : Coord → Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, ContDiffOn ℝ ∞ (fun p => G p i j) square) ∧
      (∀ p ∈ square, (G p).PosDef) ∧
      ∀ U : Set Coord, IsOpen U → (0 : Coord) ∈ U → U ⊆ square → ∀ F : Coord → Ambient,
        ContDiffOn ℝ ∞ F U →
        ¬ ∀ p ∈ U, ∀ v w : Coord, inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) = v ⬝ᵥ (G p *ᵥ w) := by
  obtain ⟨g, hg, hno⟩ := exists_local_metric_without_local_immersion
  refine ⟨ext g, ext_smooth g hg, fun p hp => by rw [ext_of_mem g hp]; exact hg.2 _,
    fun U hU h0 hUS F hF hiso => ?_⟩
  let U' : Opens Coord := ⟨U, hU⟩
  refine hno U' hUS h0 (fun y => F y) ⟨contMDiff_restrict (U := U') hF, fun p v w => ?_⟩
  rw [mfderiv_restrict (U := U') hF p]
  have h := hiso p p.2 v w
  rw [ext_of_mem g (hUS p.2)] at h
  exact h

end ClosureIsometric

#print axioms ClosureIsometric.mfderiv_restrict
#print axioms ClosureIsometric.contMDiff_restrict
#print axioms ClosureIsometric.ext_smooth
