import Readings.Ctl
import ComparatorChallenges.Ctl
namespace CCtl
def S (n : Nat) : Prop := n + 0 = n
theorem c1 : ∀ n, S n := fun _ => rfl
theorem c2 (h : ∀ n : Nat, n + 0 = n) : ∀ n : Nat, 0 + n + 0 = 0 + n := fun n => h _
def Br : Prop := False
theorem c3 (hb : Br) : ∀ n : Nat, n * 1 = n := hb.elim
theorem c4 : ∀ n : Nat, 1 * n = n := sorry
def T (n : Nat) : Prop := n ≤ n + 2
theorem c5 : ∀ n, T n := fun n => Nat.le_add_right n 2
def U (k m : Nat) : Prop := k + m = m + k
theorem c6 : ∀ (k : Nat) {m : Nat}, U k m := fun k {m} => Nat.add_comm k m
def V (a : Nat) : Prop := ∀ b : Nat, S (a + b)
theorem c7 : ∀ a, V a := fun _ _ => rfl
/-- an alias hiding a bridge hypothesis: R3 must stay CONDITIONAL -/
def W : Prop := Br → ∀ n : Nat, n * 1 = n
theorem c8 : W := fun hb => hb.elim
/-- an alias conjunction: closes R4 only if conjuncts are split after unfolding -/
def X : Prop := (∀ n : Nat, 1 * n = n) ∧ True
theorem c9 : X := ⟨Nat.one_mul, trivial⟩
theorem c10 : type_of% @RCtl.R8 := ⟨rfl, rfl⟩
theorem c11 : (2 + 0 = 2 ∧ 0 + 2 = 2) ∧ True := ⟨⟨rfl, rfl⟩, trivial⟩
end CCtl
