import Mathlib
import Readings.kadison
import ComparatorChallenges.KadisonSimilarity
import ComparatorChallenges.UniformCommutator
import Closure.KadisonCommLemmas

/-! # Target O, family O62 (Kadison's similarity problem), Theorem 1.2 and Corollary 1.3: closures
(run 2026-12-10T1028Z).

Frozen statements used (taken by name, never retyped): `OAI.Kadison.uniform_commutator` (Theorem 1.2 with
`h ≥ 1`, `commutatorSeminorm` = the readers' `g_P`, `diagonalAmplification`, `matrixOperator`) and, for reader A's
Corollary 1.3, `OAI.KadisonSimilarity.universalHyperreflexivity` (constant `universalConstant`).
Links (`Closure.KadisonCommLemmas`): reader A's and B's `g_P` are the frozen `commutatorSeminorm` by `rfl`; their
matrix action and amplification equal the frozen ones (B's `amplify` by `rfl`); reader C's `StarSubalgebra` with
`IsUnitalVN` is a Mathlib `VonNeumannAlgebra` (`toVNA`), and C's `opNormH` of a map on `Fin h → K` that is a
continuous linear map of `PiLp 2` is its operator norm (`sSup_unitClosedBall_eq_norm`). Reader A's Corollary 1.3
takes `max C universalConstant`; both bounds are monotone in the constant since `g_P`, `‖X‖`, `α_M` are `≥ 0`
(`Real.sSup_nonneg`, which holds also on junk values). Readers B's and C's Corollary 1.3 (for every constant valid
in Theorem 1.2) do not follow from the frozen statements and are not closed. -/

namespace TargetO.KadisonComm

open OAI

universe u

theorem closure_A_thm_1_2 (frozen : type_of% @Kadison.uniform_commutator.{u}) :
    type_of% @ReaderA.reading_thm_1_2_uniform_commutator.{u} := by
  obtain ⟨C, -, hC⟩ := frozen
  refine ⟨C, ?_⟩
  intro K _ _ _ P Y h hh X hX
  rw [A_matAct_eq, A_diagAmp_eq, A_gP_eq]
  exact hC K P Y h hh X hX

theorem closure_B_thm_1_2 (frozen : type_of% @Kadison.uniform_commutator.{u}) :
    type_of% @ReaderB.readingUniformCommutator.{u} := by
  obtain ⟨C, -, hC⟩ := frozen
  refine ⟨C, ?_⟩
  intro K _ _ _ P Y h hh X hX
  rw [B_amplify_eq, B_diagAmp_eq, B_gP_eq]
  exact hC K P Y h hh X hX

theorem closure_C_thm_1_2 (frozen : type_of% @Kadison.uniform_commutator.{u}) :
    type_of% @ReaderC.reading_thm_1_2.{u} := by
  obtain ⟨C, -, hC⟩ := frozen
  refine ⟨C, ?_⟩
  intro K _ _ _ P hP Y h hh X hX
  rw [C_opNormH_eq _ _ (C_comm_eq X Y), C_opNormH_eq _ _ (C_matAct_eq X), C_gP_eq P hP]
  exact hC K (toVNA P hP) Y h hh X hX

theorem closure_A_cor_1_3 (frozen₁ : type_of% @Kadison.uniform_commutator.{u})
    (frozen₂ : type_of% @KadisonSimilarity.universalHyperreflexivity.{u}) :
    type_of% @ReaderA.reading_cor_1_3_hyperreflexivity.{u} := by
  obtain ⟨C₀, -, hC₀⟩ := frozen₁
  refine ⟨max C₀ KadisonSimilarity.universalConstant, ?_, ?_⟩
  · intro K _ _ _ P Y h hh X hX
    rw [A_matAct_eq, A_diagAmp_eq, A_gP_eq]
    refine (hC₀ K P Y h hh X hX).trans ?_
    gcongr
    · exact commutatorSeminorm_nonneg P Y
    · exact le_max_left _ _
  · intro H _ _ _ M T
    rw [A_alphaM_eq]
    refine (frozen₂ H M T).trans ?_
    gcongr
    · exact offDiagonalSeminorm_nonneg M T
    · exact le_max_right _ _

end TargetO.KadisonComm

#print axioms TargetO.KadisonComm.closure_A_thm_1_2
#print axioms TargetO.KadisonComm.closure_B_thm_1_2
#print axioms TargetO.KadisonComm.closure_C_thm_1_2
#print axioms TargetO.KadisonComm.closure_A_cor_1_3
