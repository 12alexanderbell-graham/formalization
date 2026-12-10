namespace RRH
theorem H1 : (1 : Nat) = 2 := sorry
theorem H1b : (2 : Nat) = 3 := sorry
theorem H2 : ∀ n : Nat, n + 1 = 1 := sorry
theorem H3 : (⟨2, Nat.lt_succ_self 1⟩ : {n : Nat // n > 1}).val = 2 := sorry
theorem H4 : (4 : Nat) = 5 := sorry
def le3 (n : Nat) : Prop := n ≤ 3
theorem H5 : le3 7 := sorry
theorem H8 : (8 : Nat) = 9 := sorry
theorem H9 : (9 : Nat) = 10 := sorry
theorem H10 : ∀ n : Nat, n + 0 = n + 1 := sorry
end RRH
