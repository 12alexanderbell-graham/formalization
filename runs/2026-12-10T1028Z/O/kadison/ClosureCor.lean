import Mathlib
import Readings.kadison
import ComparatorChallenges.KadisonSimilarity
import Closure.KadisonCorLemmas

/-! # Target O, family O62 (Kadison), reader A's Corollary 1.3 from the O-kadison manifest line alone
(run 2026-12-10T1028Z).

Frozen statements (taken by name, never retyped): `OAI.KadisonSimilarity.universalCommutatorTheorem` and
`OAI.KadisonSimilarity.universalHyperreflexivity`; `ComparatorChallenges.UniformCommutator` is not imported.
The constant is `max C₀ universalConstant`. Estimate: the frozen bound `C₀ · scalarCommutatorNorm P Y · ‖X‖` is
`≤ C · g_P(Y) · ‖X‖` since `scalarCommutatorNorm ≤ g_P` (`Closure.KadisonCorLemmas`) and all factors are `≥ 0`;
the frozen `commutator (amplify Y h) (matrixOperator X)` is reader A's `diagAmp h Y * matAct X - matAct X * diagAmp h Y`
(the frozen statement holds for every `n`, reader A asks only `h ≥ 1`). Hyperreflexivity: `alphaM = offDiagonalSeminorm`,
monotone in the constant since it is `≥ 0`. -/

namespace TargetO.KadisonCor

open OAI.KadisonSimilarity

universe u

theorem closure_A_cor_1_3_sim (frozen₁ : type_of% @universalCommutatorTheorem.{u})
    (frozen₂ : type_of% @universalHyperreflexivity.{u}) :
    type_of% @ReaderA.reading_cor_1_3_hyperreflexivity.{u} := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := frozen₁
  refine ⟨max C₀ universalConstant, ?_, ?_⟩
  · intro K _ _ _ P Y h _ X hX
    have key := hC₀ K P Y h X hX
    rw [OAI.KadisonSimilarity.commutator, amplify_eq, matrixOperator_eq] at key
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (scalarCommutatorNorm_le_gP P Y) hC₀0).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (gP_nonneg P Y))
  · intro H _ _ _ M T
    rw [alphaM_eq]
    refine (frozen₂ H M T).trans ?_
    gcongr
    · exact offDiagonalSeminorm_nonneg M T
    · exact le_max_right _ _

end TargetO.KadisonCor

#print axioms TargetO.KadisonCor.closure_A_cor_1_3_sim
