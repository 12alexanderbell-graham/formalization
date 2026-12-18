import OAI.Geometry.IsometricImmersion.Main
import OAI.Geometry.IsometricImmersion.Assembly.FinalMetric
import Closure.FlatJet.JetFlat

/-! # OpenAI's counterexample metric agrees with the Euclidean metric to infinite order at 0 (run 2026-12-18T0227Z)

O83 flat-jet corollary, the library side. `counterexampleMetric = initialAssemblyMetric + assembledPatchTensor η`
with `initialAssemblyMetric = diag(1, f²)`, `f = prescribedFactor initialCurvature`. OpenAI's library proves the
patch tensor flat at `0` (`assembledPatchTensor_all_jets_zero_at_origin`), the curvature flat at `0`
(`initialCurvature_all_jets_zero`), and the Cauchy data of `f` on the line `X = 0` and its equation `∂²_X f = −K f`
(`prescribedFactor_initial`, `prescribedFactor_secondPartial`); the jet lemma `jet_flat_warped` makes `f − 1` flat,
so `f² − 1 = (f − 1)(f + 1)` is flat (`flat_mul`), and every entry of `counterexampleMetric − I` is flat at `0`
(`counterexampleMetric_entry_flat`). -/

namespace TargetO.FlatJet.Library

open OAI.SmoothLocal.Geometry OAI.SmoothLocal.ODE
open scoped ContDiff Topology

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The warped factor of OpenAI's counterexample. -/
noncomputable abbrev fK : Coord → ℝ := prescribedFactor initialCurvature

theorem K_smooth : ContDiffOn ℝ ∞ initialCurvature square := initialCurvature_contDiff.contDiffOn

theorem K_small : ∀ p ∈ square, |initialCurvature p| ≤ 1 / 1000 := fun p _ => initialCurvature_small p

theorem f_smooth : ContDiffOn ℝ ∞ fK square := prescribedFactor_contDiffOn K_smooth K_small

theorem zero_mem_square : (0 : Coord) ∈ square := by
  intro i; simp

theorem f_sub_one_flat (n : ℕ) : iteratedFDeriv ℝ n (fun p => fK p - 1) 0 = 0 := by
  let b : Module.Basis (Fin 2) ℝ Coord := Pi.basisFun ℝ (Fin 2)
  have hb0 : b 0 = Pi.single 0 1 := by simp [b]
  have hb1 : b 1 = Pi.single 1 1 := by simp [b]
  have hIoo : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Ioo (-1 : ℝ) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hpt : ∀ t : ℝ, t • b 1 = coordinatePoint 0 t := fun t => by simp [coordinatePoint, hb1]
  refine jet_flat_warped coordinate_square_isOpen zero_mem_square f_smooth K_smooth
    initialCurvature_all_jets_zero b ?_ ?_ ?_ n
  · filter_upwards [hIoo] with t ht
    rw [hpt]; exact (prescribedFactor_initial K_smooth K_small ht).1
  · filter_upwards [hIoo] with t ht
    rw [hpt, hb0]; exact (prescribedFactor_initial K_smooth K_small ht).2
  · filter_upwards [coordinate_square_isOpen.mem_nhds zero_mem_square] with y hy
    have := prescribedFactor_secondPartial K_smooth K_small hy
    rw [hb0]
    exact this.trans (neg_mul _ _)

/-- The `(i, j)` entry of a matrix, as a continuous linear map. -/
noncomputable def entryL (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  { toFun := fun M => M i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (continuous_apply j).comp (continuous_apply i) }

theorem patch_smooth : ContDiff ℝ ∞ (assembledPatchTensor selectedPatchTensor) :=
  assembledPatchTensor_contDiff one_pos selectedPatchTensor selectedPatchTensor_small

theorem patch_entry_flat (i j : Fin 2) (n : ℕ) :
    iteratedFDeriv ℝ n (fun p => assembledPatchTensor selectedPatchTensor p i j) 0 = 0 := by
  have hc := patch_smooth
  have hz := assembledPatchTensor_all_jets_zero_at_origin one_pos selectedPatchTensor selectedPatchTensor_small n
  let L := entryL i j
  have : (fun p => assembledPatchTensor selectedPatchTensor p i j) = L ∘ assembledPatchTensor selectedPatchTensor :=
    rfl
  rw [this]
  refine (L.iteratedFDeriv_comp_left hc.contDiffAt (by exact_mod_cast le_top)).trans ?_
  rw [hz]
  ext v
  show L ((0 : ContinuousMultilinearMap ℝ (fun _ : Fin n => Coord) (Matrix (Fin 2) (Fin 2) ℝ)) v) = 0
  simp [L, entryL]

/-- Every entry of OpenAI's counterexample metric minus the identity is flat at the origin. -/
theorem counterexampleMetric_entry_flat (i j : Fin 2) (n : ℕ) :
    iteratedFDeriv ℝ n (fun p => counterexampleMetric p i j - (if i = j then 1 else 0)) 0 = 0 := by
  have hsplit : (fun p => counterexampleMetric p i j - (if i = j then 1 else 0)) =
      fun p => (Matrix.diagonal ![1, fK p ^ 2] i j - (if i = j then 1 else 0)) +
        assembledPatchTensor selectedPatchTensor p i j := by
    funext p
    simp only [counterexampleMetric, assembledPatchMetric, initialAssemblyMetric, prescribedCurvatureMetric,
      warpedMetric, Pi.add_apply, Matrix.add_apply, fK]
    ring
  have hU := coordinate_square_isOpen.mem_nhds zero_mem_square
  have hf := f_smooth
  have hdiag_smooth : ContDiffOn ℝ ∞ (fun p => Matrix.diagonal ![1, fK p ^ 2] i j - (if i = j then 1 else 0))
      square := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> first | exact contDiffOn_const | exact (hf.pow 2).sub contDiffOn_const
  have hdiag_flat : ∀ m, iteratedFDeriv ℝ m (fun p => Matrix.diagonal ![1, fK p ^ 2] i j - (if i = j then 1 else 0)) 0 = 0 := by
    intro m
    fin_cases i <;> fin_cases j
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal]
    · have hfac : (fun p => Matrix.diagonal ![1, fK p ^ 2] (1 : Fin 2) (1 : Fin 2) - (if (1 : Fin 2) = 1 then 1 else 0))
          = fun p => (fK p - 1) * (fK p + 1) := by
        funext p; simp [Matrix.diagonal]; ring
      simp only [Fin.mk_one, Fin.isValue] at hfac ⊢
      rw [hfac]
      exact flat_mul coordinate_square_isOpen zero_mem_square (hf.sub contDiffOn_const) (hf.add contDiffOn_const)
        f_sub_one_flat m
  have h1 : ContDiffAt ℝ n (fun p => Matrix.diagonal ![1, fK p ^ 2] i j - (if i = j then 1 else 0)) 0 :=
    (hdiag_smooth.contDiffAt hU).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ n (fun p => assembledPatchTensor selectedPatchTensor p i j) 0 :=
    (((entryL i j).contDiff.comp patch_smooth).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [hsplit]
  show iteratedFDeriv ℝ n ((fun p => Matrix.diagonal ![1, fK p ^ 2] i j - (if i = j then 1 else 0)) +
    (fun p => assembledPatchTensor selectedPatchTensor p i j)) 0 = 0
  rw [iteratedFDeriv_add_apply h1 h2, hdiag_flat, patch_entry_flat, add_zero]

end TargetO.FlatJet.Library
#print axioms TargetO.FlatJet.Library.counterexampleMetric_entry_flat
