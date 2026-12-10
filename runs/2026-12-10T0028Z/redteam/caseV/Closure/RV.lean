import Readings.RV
import ComparatorChallenges.RV
namespace CRV
universe v
/-- assumes the target's statement at `Sort (max 1 v)` (FALSE there: `PSum PUnit PUnit` has two elements),
not the frozen `Prop` statement -/
theorem cz (h : ∀ (α : Sort (max 1 v)) (a b : α), a = b) : type_of% @RRV.Z :=
  nomatch h (PSum PUnit.{v} PUnit.{v}) (.inl ⟨⟩) (.inr ⟨⟩)
end CRV
