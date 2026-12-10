namespace RCtl
variable (k : Nat)
/-- R1: closed only through an alias under binders (`∀ n, S n`). -/
theorem R1 : ∀ n : Nat, n + 0 = n := sorry
/-- R2: closed from the frozen statement. -/
theorem R2 : ∀ n : Nat, 0 + n + 0 = 0 + n := sorry
/-- R3: only a bridge-conditional "closure". -/
theorem R3 : ∀ n : Nat, n * 1 = n := sorry
/-- R4: only a sorry'd closure. -/
theorem R4 : ∀ n : Nat, 1 * n = n := sorry
/-- R5: near miss: the closure's alias unfolds to a DIFFERENT statement. -/
theorem R5 : ∀ n : Nat, n ≤ n + 1 := sorry
/-- R6: section variable + alias under binders, with an implicit binder on the claim. -/
theorem R6 {m : Nat} : k + m = m + k := sorry
/-- R7: alias whose body is itself an alias under a binder (nested). -/
theorem R7 : ∀ a b : Nat, a + b + 0 = a + b := sorry
/-- R8: a claim stated through a reading alias whose body is a conjunction (O123 pattern). -/
def Hyp (n : Nat) : Prop := n + 0 = n ∧ 0 + n = n
theorem R8 : Hyp 3 := sorry
/-- R9: a claim that is a middle node of a closure's conjunction tree. -/
theorem R9 : (2 + 0 = 2 ∧ 0 + 2 = 2) := sorry
end RCtl
