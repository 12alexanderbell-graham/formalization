import Readings.RU
import ComparatorChallenges.RU
namespace CRU
universe v w
/-- proved only at universes ≥ 1: `Sort (max 1 v)` -/
theorem cu1 : type_of% @RRU.U1.{max 1 v} :=
  ⟨PSum PUnit.{v} PUnit.{v}, .inl ⟨⟩, .inr ⟨⟩, fun h => nomatch h⟩
/-- proved only at universes ≥ 1 -/
theorem cu3 : type_of% @RRU.U3.{max 1 v} :=
  fun _ _ => cu1
/-- control: genuinely polymorphic -/
theorem cu4 : type_of% @RRU.U4.{w} := fun _ => ⟨id⟩
end CRU
