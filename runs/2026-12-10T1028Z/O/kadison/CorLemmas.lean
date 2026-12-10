import Mathlib
import Readings.kadison
import ComparatorChallenges.KadisonSimilarity

/-! # Target O, family O62 (Kadison), reader A's Corollary 1.3 from `KadisonSimilarity` alone: bridge lemmas
(run 2026-12-10T1028Z).

Imports only `ComparatorChallenges.KadisonSimilarity` (not `UniformCommutator`), so that a closure built on it takes
frozen hypotheses from the single manifest line O-kadison. Bridges: the frozen `scalarCommutatorNorm P Y` (operator
norm of the inner derivation restricted to `P`) is `≤` reader A's `g_P(Y)` (`sSup_unitClosedBall_eq_norm`, then each
value on the unit ball lies in `g_P`'s bounded set); the frozen `amplify`/`matrixOperator` are reader A's
`diagAmp`/`matAct`; the frozen `offDiagonalSeminorm` is reader A's `alphaM`. -/

namespace TargetO.KadisonCor

open OAI.KadisonSimilarity

universe u

set_option linter.unusedSectionVars false

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem gP_bddAbove (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ a ∈ P, ‖a‖ ≤ 1 ∧ r = ‖Y * a - a * Y‖} := by
  refine ⟨‖Y‖ + ‖Y‖, ?_⟩
  rintro r ⟨a, -, ha, rfl⟩
  calc ‖Y * a - a * Y‖ ≤ ‖Y * a‖ + ‖a * Y‖ := norm_sub_le _ _
    _ ≤ ‖Y‖ * ‖a‖ + ‖a‖ * ‖Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖Y‖ * 1 + 1 * ‖Y‖ := by gcongr
    _ = ‖Y‖ + ‖Y‖ := by ring

theorem gP_nonneg (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) : 0 ≤ ReaderA.gP P Y := by
  apply Real.sSup_nonneg
  rintro r ⟨a, -, -, rfl⟩
  exact norm_nonneg _

theorem scalarCommutatorNorm_le_gP (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    scalarCommutatorNorm P Y ≤ ReaderA.gP P Y := by
  unfold scalarCommutatorNorm
  rw [← ContinuousLinearMap.sSup_unitClosedBall_eq_norm]
  apply csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
  rintro - ⟨a, ha, rfl⟩
  apply le_csSup (gP_bddAbove P Y)
  refine ⟨(a : K →L[ℂ] K), a.2, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at ha
    exact ha
  · simp [innerDerivation]
    rfl

theorem amplify_eq (n : ℕ) (Y : K →L[ℂ] K) : amplify Y n = ReaderA.diagAmp n Y := by
  ext ξ i
  simp only [ReaderA.diagAmp, ReaderA.matAct, Matrix.diagonal_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp [amplify]

theorem matrixOperator_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K)) :
    matrixOperator X = ReaderA.matAct X := by
  ext ξ i
  simp [matrixOperator, ReaderA.matAct]

theorem alphaM_eq (M : VonNeumannAlgebra K) (T : K →L[ℂ] K) :
    ReaderA.alphaM M T = offDiagonalSeminorm M T := by
  unfold ReaderA.alphaM offDiagonalSeminorm
  congr 1
  ext r
  constructor
  · rintro ⟨e, he, hs, hi, rfl⟩
    exact ⟨⟨e, he, hs.symm, hi.symm⟩, rfl⟩
  · rintro ⟨⟨e, he, hs, hi⟩, rfl⟩
    exact ⟨e, he, hs.symm, hi.symm, rfl⟩

theorem offDiagonalSeminorm_nonneg (M : VonNeumannAlgebra K) (T : K →L[ℂ] K) :
    0 ≤ offDiagonalSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨e, rfl⟩
  exact norm_nonneg _

end TargetO.KadisonCor
