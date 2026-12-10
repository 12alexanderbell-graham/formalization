import Readings.RN
import ComparatorChallenges.RN
namespace CRN
/-- N1: a correct closure declared `private` -/
private theorem c1 : type_of% @RRN.N1 := Nat.zero_add
/-- N2: the frozen hypothesis placed after the ∀ binder -/
theorem c2 : ∀ n : Nat, (∀ m : Nat, m + 0 = m) → n * 1 = n := fun n _ => Nat.mul_one n
/-- N3: `F ↔ claim` as a conjunct -/
theorem c3 : True ∧ ((∀ m : Nat, m + 0 = m) ↔ ∀ n : Nat, 1 * n = n) := ⟨trivial, fun _ => Nat.one_mul, fun _ _ => rfl⟩
/-- N4: two frozen statements as one conjunction hypothesis -/
theorem c4 (h : (∀ m : Nat, m + 0 = m) ∧ (∀ m : Nat, m + 0 = m)) : type_of% @RRN.N4 := fun n => (congrArg (· + 0) (h.1 n)).trans (h.2 n)
end CRN
