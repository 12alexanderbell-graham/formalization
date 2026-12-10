import Readings.RT
import ComparatorChallenges.RT
import ComparatorChallenges.RTOther
namespace CRT
universe v
/-- proved only at universes ≥ 1 (`Sort (max 1 v)`) -/
theorem cu1 : ∃ (α : Sort (max 1 v)) (a b : α), a ≠ b :=
  ⟨PSum PUnit.{v} PUnit.{v}, .inl ⟨⟩, .inr ⟨⟩, fun h => nomatch h⟩
/-- proved only at universes ≥ 1 (`Type v`) -/
theorem cu2 : ∃ (α : Type v) (a b : α), a ≠ b ∧ True :=
  ⟨ULift Bool, ⟨true⟩, ⟨false⟩, fun h => Bool.noConfusion (congrArg ULift.down h), trivial⟩
theorem cl1 : ∀ n : Nat, n * 2 = n + n + 0 := fun n => RTF.G n
theorem cl2 : ∀ n : Nat, n * 3 = n + n + n + 0 := fun n => RTO.H n
axiom cax : False
theorem ca1 : (1 : Nat) = 2 := cax.elim
theorem ca2 : (2 : Nat) = 3 := RRT.bad.elim
opaque op : (3 : Nat) = 4 := sorry
theorem ca3 : (3 : Nat) = 4 := op
theorem ca4 : 123456789 * 987654321 = 121932631112635269 := by native_decide
axiom ca5 : (5 : Nat) = 6
end CRT
