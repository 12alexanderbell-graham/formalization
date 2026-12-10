import Readings.RH
import ComparatorChallenges.RH
namespace CRH
/-- H1: a Readings claim used as hypothesis -/
theorem c1 (h : type_of% @RRH.H1b) : type_of% @RRH.H1 := absurd h (by decide)
/-- H2: a hypothesis mentioning the bound variable -/
theorem c2 : ∀ n : Nat, n = 0 → n + 1 = 1 := fun _ h => h ▸ rfl
/-- H3: `sorry` inside a proof term of the statement (defeq by proof irrelevance) -/
theorem c3 : (⟨2, sorry⟩ : {n : Nat // n > 1}).val = 2 := rfl
/-- H4: X ↔ X -/
theorem c4 : type_of% @RRH.H4 ↔ type_of% @RRH.H4 := Iff.rfl
/-- H5: same-looking def with a different `LE` instance -/
def le3' (n : Nat) : Prop := @LE.le Nat ⟨fun _ _ => True⟩ n 3
theorem c5 : le3' 7 := trivial
/-- H8: sorry through an instance of the Closure module -/
class PF (p : Prop) : Prop where out : p
instance bad8 : PF ((8 : Nat) = 9) := ⟨sorry⟩
theorem c8 : (8 : Nat) = 9 := PF.out
/-- H9: sorry through a Closure def's value -/
def bad9 : (9 : Nat) = 10 := sorry
theorem c9 : (9 : Nat) = 10 := bad9
/-- H10: frozen statement only via ∀ under the iff, wrong direction: (claim → F) is not F → claim -/
theorem c10 : (∀ n : Nat, n + 0 = n + 1) → ∀ n : Nat, n + 0 = n := fun _ n => rfl
end CRH
