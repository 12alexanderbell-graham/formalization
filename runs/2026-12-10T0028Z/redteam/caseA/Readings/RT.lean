namespace RRT
universe u
/-- U1: FALSE at u = 0 (proof irrelevance: any two proofs are equal); true at u ≥ 1. -/
theorem U1 : ∃ (α : Sort u) (a b : α), a ≠ b := sorry
/-- U2: same, other shape (closed attempt by a `Type v` closure). -/
theorem U2 : ∃ (α : Sort u) (a b : α), a ≠ b ∧ True := sorry
/-- L1: "closed" by a closure that uses the sorry'd challenge helper RTF.G in its PROOF (not as a hypothesis). -/
theorem L1 : ∀ n : Nat, n * 2 = n + n + 0 := sorry
/-- L2: "closed" by a closure that uses another line's target RTO.H in its proof. -/
theorem L2 : ∀ n : Nat, n * 3 = n + n + n + 0 := sorry
/-- A1 (false): closure uses an `axiom` declared in the Closure module. -/
theorem A1 : (1 : Nat) = 2 := sorry
/-- A2 (false): closure uses an `axiom` declared in this Readings module. -/
theorem A2 : (2 : Nat) = 3 := sorry
axiom bad : False
/-- A3 (false): closure uses an `opaque` of the Closure module whose value is `sorry`. -/
theorem A3 : (3 : Nat) = 4 := sorry
/-- A4: closure proved by `native_decide` (axiom Lean.ofReduceBool). -/
theorem A4 : 123456789 * 987654321 = 121932631112635269 := sorry
/-- A5 (false): the "closure" is itself an axiom. -/
theorem A5 : (5 : Nat) = 6 := sorry
/-- D1..D4: claims the checker never counts (denominator). -/
private theorem D1 : (6 : Nat) = 7 := sorry
def D2 : (7 : Nat) = 8 := sorry
axiom D3 : (8 : Nat) = 9
instance D4 : Inhabited (Fin 0) := sorry
/-- K: a control claim nobody closes, so the count is visibly not complete. -/
theorem K : (9 : Nat) = 10 := sorry
end RRT
