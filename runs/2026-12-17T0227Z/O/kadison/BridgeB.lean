import Mathlib
import Readings.kadison
import ComparatorChallenges.KadisonSimilarity
import Closure.KadisonBCNonneg

/-! # O62 preparation (run 2026-12-17T0227Z): reader B's admissible constant gives OpenAI's `CommutatorEstimate`.

Against the challenge's definitions (identical to the library's `Representation/Amplification.lean`): reader B's
`g_P(Y)` is at most `scalarCommutatorNorm P Y` (each `‖[Y, a]‖ ≤ ‖D‖ ‖a‖` for the restricted inner derivation `D`),
B's `amplify`/`diagAmp` are the frozen `matrixOperator`/`amplify`, and `n = 0` is trivial; with `C ≥ 0`
(`admissible_nonneg`) every admissible `C` of B's Theorem 1.2 satisfies `CommutatorEstimate P C` for every `P`.
The closure of B's Corollary 1.3 then applies the library's `hyperreflexivity_of_spectralSteps_and_arveson`
(proved, with `spectralStepApproximation` and `arvesonDistanceFormula`) to `P = M.commutant`; it must import the
library, so these lemmas are to be repeated there (as for O127). -/

namespace TargetO.KadisonBC

open OAI.KadisonSimilarity

universe u

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem gP_le_scalar (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    ReaderB.gP P Y ≤ scalarCommutatorNorm P Y := by
  unfold ReaderB.gP
  refine csSup_le ?_ ?_
  · exact ⟨‖Y * 0 - 0 * Y‖, 0, P.toStarSubalgebra.zero_mem, by simp, rfl⟩
  rintro r ⟨a, ha, hna, rfl⟩
  unfold scalarCommutatorNorm
  let D := (innerDerivation Y).comp P.toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL
  have hD : D ⟨a, ha⟩ = Y * a - a * Y := by simp [D, innerDerivation]; rfl
  calc ‖Y * a - a * Y‖ = ‖D ⟨a, ha⟩‖ := by rw [hD]
    _ ≤ ‖D‖ * ‖(⟨a, ha⟩ : P.toStarSubalgebra.toSubalgebra.toSubmodule)‖ := D.le_opNorm _
    _ ≤ ‖D‖ * 1 := by gcongr; exact hna
    _ = ‖D‖ := mul_one _

theorem B_gP_nonneg (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) : 0 ≤ ReaderB.gP P Y := by
  apply Real.sSup_nonneg
  rintro r ⟨a, -, -, rfl⟩
  exact norm_nonneg _

theorem B_amplify_eq' {h : ℕ} (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) :
    ReaderB.amplify X = matrixOperator X := rfl

theorem B_diagAmp_eq' (h : ℕ) (Y : K →L[ℂ] K) : ReaderB.diagAmp h Y = amplify Y h := by
  ext ξ i
  simp only [ReaderB.diagAmp, B_amplify_eq']
  simp [matrixOperator, amplify, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

theorem B_estimate {C : ℝ} (hC : ReaderB.UniformCommutatorConstant.{u} C) (P : VonNeumannAlgebra K) :
    CommutatorEstimate P C := by
  have hC0 := admissible_nonneg hC
  intro Y n X hX
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : commutator (amplify Y 0) (matrixOperator X) = 0 := by
      ext ξ i; exact absurd i.2 (Nat.not_lt_zero _)
    rw [this, norm_zero]
    exact mul_nonneg (mul_nonneg hC0 ((B_gP_nonneg P Y).trans (gP_le_scalar P Y))) (norm_nonneg _)
  · have hb := hC K P Y n hn X hX
    rw [B_diagAmp_eq', B_amplify_eq'] at hb
    calc ‖commutator (amplify Y n) (matrixOperator X)‖
        = ‖amplify Y n * matrixOperator X - matrixOperator X * amplify Y n‖ := rfl
      _ ≤ C * ReaderB.gP P Y * ‖matrixOperator X‖ := hb
      _ ≤ C * scalarCommutatorNorm P Y * ‖matrixOperator X‖ := by
          gcongr; exact gP_le_scalar P Y

theorem B_alphaM_eq (M : VonNeumannAlgebra K) (T : K →L[ℂ] K) :
    ReaderB.alphaM M T = offDiagonalSeminorm M T := by
  unfold ReaderB.alphaM offDiagonalSeminorm
  congr 1
  ext r
  constructor
  · rintro ⟨e, he, hs, hi, rfl⟩
    exact ⟨⟨e, he, hs, hi⟩, rfl⟩
  · rintro ⟨⟨e, he, hs, hi⟩, rfl⟩
    exact ⟨e, he, hs, hi, rfl⟩

end TargetO.KadisonBC

#print axioms TargetO.KadisonBC.B_estimate
#print axioms TargetO.KadisonBC.B_alphaM_eq
