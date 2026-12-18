import Mathlib
import Readings.Ramsey

/-! # Target O, family O21: reader B's Classification reading implies reader A's (run 2026-12-18T1027Z)

Run 2026-11-27T0628Z closed reader B's Classification against the frozen `EuclideanRamsey.classification`
(`ClosureClassification.lean`, `TargetO.Ramsey.B_classification`) and left reader A open: A writes the coordinate
field as the adjunction of `{x | ∃ i α, a i α = x}`, B as the adjunction of `Set.range fun p => a p.1 p.2`; the two
sets are equal but the terms differ, so the tensor rings are not syntactically the same. Here the criterion is
stated once for an arbitrary intermediate field containing the coordinates (`Crit`), invariant under equality of
the field (`crit_congr`, by `subst`); A's and B's criteria are `Crit` at their fields by unfolding, and the fields are
equal (`field_eq`). `ClassAFrozen.lean` composes this with `B_classification`. -/

namespace TargetO.RamseyClassAB

open scoped TensorProduct

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The tensor criterion for an intermediate field `F` containing every coordinate of `a`. -/
def Crit {s d : ℕ} (a : Fin s → E d) (F : IntermediateField ℚ ℝ) (hm : ∀ i α, a i α ∈ F) : Prop :=
  ∃ P : Matrix (Fin (d + 1)) (Fin (d + 1)) (F ⊗[ℚ] F),
    (∀ i : Fin s, ∑ α : Fin (d + 1), ∑ β : Fin (d + 1),
        ((Fin.cons (1 : F) (fun γ => (⟨a i γ, hm i γ⟩ : F)) : Fin (d + 1) → F) α ⊗ₜ[ℚ] (1 : F)) * P α β *
          ((1 : F) ⊗ₜ[ℚ] (Fin.cons (1 : F) (fun γ => (⟨a i γ, hm i γ⟩ : F)) : Fin (d + 1) → F) β) = 0) ∧
    ∀ α β : Fin d, Algebra.TensorProduct.lmul' ℚ (P α.succ β.succ) = if α = β then 1 else 0

theorem crit_congr {s d : ℕ} (a : Fin s → E d) {F G : IntermediateField ℚ ℝ} (h : F = G)
    (hF : ∀ i α, a i α ∈ F) (hG : ∀ i α, a i α ∈ G) : Crit a F hF ↔ Crit a G hG := by
  subst h; exact Iff.rfl

theorem field_eq {s d : ℕ} (a : Fin s → E d) : ReaderA.coordField a = ReaderB.coordField a := by
  unfold ReaderA.coordField ReaderB.coordField
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_range, Prod.exists]

theorem A_crit {s d : ℕ} (a : Fin s → E d) :
    (∃ P : Matrix (Fin (d + 1)) (Fin (d + 1)) (ReaderA.coordField a ⊗[ℚ] ReaderA.coordField a),
        (∀ i : Fin s,
          ∑ α : Fin (d + 1), ∑ β : Fin (d + 1),
            (ReaderA.liftPt a i α ⊗ₜ[ℚ] (1 : ReaderA.coordField a)) * P α β *
              ((1 : ReaderA.coordField a) ⊗ₜ[ℚ] ReaderA.liftPt a i β) = 0) ∧
        (∀ α β : Fin d,
          Algebra.TensorProduct.lmul' ℚ (P α.succ β.succ) = if α = β then 1 else 0)) ↔
      Crit a (ReaderA.coordField a) (fun i α => IntermediateField.subset_adjoin ℚ _ ⟨i, α, rfl⟩) :=
  Iff.rfl

theorem B_crit {s d : ℕ} (a : Fin s → E d) :
    ReaderB.HasTensorMatrix a ↔
      Crit a (ReaderB.coordField a) (fun i α => IntermediateField.subset_adjoin ℚ _ ⟨(i, α), rfl⟩) :=
  Iff.rfl

/-- Reader B's Classification reading implies reader A's. -/
theorem A_of_B : (type_of% @ReaderB.readingClassification) → (type_of% @ReaderA.reading_classification) := by
  intro hB d s a hinj hs hspan
  refine Iff.trans (hB a hinj hs hspan) ?_
  rw [B_crit, A_crit]
  exact crit_congr a (field_eq a).symm _ _

end TargetO.RamseyClassAB

#print axioms TargetO.RamseyClassAB.A_of_B
