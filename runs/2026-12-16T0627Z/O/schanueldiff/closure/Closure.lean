import Mathlib
import Readings.SDiffA
import Readings.SDiffB
import Readings.SDiffC
import ComparatorChallenges.SchanuelDiscrepancies

/-!
# Closures for round 6 (family 382): differential independence on the complex exponential graph

`frozen ⇔ reading` for `reading_rank` and `reading_realization` of readers A, B, C. Bridges: every reader's
`w` is the frozen `discrepancy` (`w_A/B/C`, by unfolding); readers A and B index tuples by `Fin n`, the frozen
statement by any finite type (`rank_reindex`: a finite type is equivalent to some `Fin n`, ranges agree);
reader A's field derivations are functions that are additive and Leibniz (`derOfFun`: such a function is a
`Derivation ℚ ℂ ℂ`, since additive maps between ℚ-vector spaces are ℚ-linear and δ 1 = 0 by Leibniz); readers A
and C take additive `f : ℂ → ℂ` as a predicate (`AddMonoidHom.mk'`).
-/

open OAI.NumberTheory.Transcendence.Schanuel

namespace TargetO.SDiff

theorem w_A (u : ℂ) : ReaderSDiffA.w u = discrepancy u := rfl
theorem w_B (u : ℂ) : ReaderSDiffB.w u = discrepancy u := rfl
theorem w_C (u : ℂ) : ReaderSDiffC.w u = discrepancy u := rfl

/-- The frozen rank identity for every finite index type follows from the `Fin n` case. -/
theorem rank_reindex
    (h : ∀ (n : ℕ) (z : Fin n → ℂ), Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range z)))
    (ι : Type) [Finite ι] (z : ι → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range z)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have := h n (z ∘ e.symm)
  rwa [← Function.comp_assoc, e.symm.surjective.range_comp, e.symm.surjective.range_comp] at this

/-! ## Claim 1, rank -/

theorem rank_closes_A (h : type_of% @finrank_span_discrepancy) : type_of% @ReaderSDiffA.reading_rank := by
  intro n z
  exact h (Fin n) z

theorem rank_of_A (h : type_of% @ReaderSDiffA.reading_rank) : type_of% @finrank_span_discrepancy :=
  rank_reindex (fun n z => h n z)

theorem rank_closes_B (h : type_of% @finrank_span_discrepancy) : type_of% @ReaderSDiffB.reading_rank := by
  intro n z
  exact h (Fin n) z

theorem rank_of_B (h : type_of% @ReaderSDiffB.reading_rank) : type_of% @finrank_span_discrepancy :=
  rank_reindex (fun _ z => h z)

theorem rank_closes_C (h : type_of% @finrank_span_discrepancy) : type_of% @ReaderSDiffC.reading_rank := by
  intro ι _ z
  exact h ι z

theorem rank_of_C (h : type_of% @ReaderSDiffC.reading_rank) : type_of% @finrank_span_discrepancy := by
  intro ι _ z
  have := Fintype.ofFinite ι
  exact h z

/-! ## Claim 2, realization of additive maps -/

/-- An additive function with the Leibniz rule is a `ℚ`-derivation of `ℂ`. -/
noncomputable def derOfFun (δ : ℂ → ℂ) (h : ReaderSDiffA.IsFieldDerivation δ) : Derivation ℚ ℂ ℂ where
  toFun := δ
  map_add' := h.1
  map_smul' q x := by
    have := map_rat_smul (AddMonoidHom.mk' δ h.1) q x
    simpa using this
  map_one_eq_zero' := by
    have := h.2 1 1
    simp only [mul_one, one_mul] at this
    show δ 1 = 0
    linear_combination -this
  leibniz' a b := by
    show δ (a * b) = a • δ b + b • δ a
    rw [h.2 a b, smul_eq_mul, smul_eq_mul]

theorem realization_closes_A (h : type_of% @exists_derivation_discrepancy_eq) :
    type_of% @ReaderSDiffA.reading_realization := by
  intro f hf
  obtain ⟨δ, hδ⟩ := h (AddMonoidHom.mk' f hf)
  refine ⟨δ, ⟨fun x y => map_add δ x y, fun x y => ?_⟩, fun z => hδ z⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem realization_of_A (h : type_of% @ReaderSDiffA.reading_realization) :
    type_of% @exists_derivation_discrepancy_eq := by
  intro f
  obtain ⟨δ, hδ, hz⟩ := h f (fun x y => map_add f x y)
  exact ⟨derOfFun δ hδ, hz⟩

theorem realization_closes_B (h : type_of% @exists_derivation_discrepancy_eq) :
    type_of% @ReaderSDiffB.reading_realization := h

theorem realization_of_B (h : type_of% @ReaderSDiffB.reading_realization) :
    type_of% @exists_derivation_discrepancy_eq := h

theorem realization_closes_C (h : type_of% @exists_derivation_discrepancy_eq) :
    type_of% @ReaderSDiffC.reading_realization := by
  intro f hf
  obtain ⟨δ, hδ⟩ := h (AddMonoidHom.mk' f hf)
  refine ⟨δ, fun z => ?_⟩
  rw [← div_eq_inv_mul]; exact hδ z

theorem realization_of_C (h : type_of% @ReaderSDiffC.reading_realization) :
    type_of% @exists_derivation_discrepancy_eq := by
  intro f
  obtain ⟨δ, hδ⟩ := h f (fun x y => map_add f x y)
  refine ⟨δ, fun z => ?_⟩
  rw [div_eq_inv_mul]; exact hδ z

end TargetO.SDiff

#print axioms TargetO.SDiff.rank_closes_A
#print axioms TargetO.SDiff.rank_of_A
#print axioms TargetO.SDiff.rank_closes_B
#print axioms TargetO.SDiff.rank_of_B
#print axioms TargetO.SDiff.rank_closes_C
#print axioms TargetO.SDiff.rank_of_C
#print axioms TargetO.SDiff.realization_closes_A
#print axioms TargetO.SDiff.realization_of_A
#print axioms TargetO.SDiff.realization_closes_B
#print axioms TargetO.SDiff.realization_of_B
#print axioms TargetO.SDiff.realization_closes_C
#print axioms TargetO.SDiff.realization_of_C
