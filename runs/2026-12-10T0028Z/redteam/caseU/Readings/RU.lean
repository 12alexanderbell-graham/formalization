namespace RRU
universe u
/-- FALSE at u = 0: in `Prop` any two proofs are equal (refuted at u = 0 in NotU.lean). -/
theorem U1 : ∃ (α : Sort u) (a b : α), a ≠ b := sorry
/-- FALSE at u = 0 as well, stated through a binder: "every Sort u has a type with ≥ 2 elements" -/
theorem U3 : ∀ (β : Sort u), Nonempty β → ∃ (α : Sort u) (a b : α), a ≠ b := sorry
/-- U4: true for all u (control: should close) -/
theorem U4 : ∀ (α : Sort u), Nonempty (α → α) := sorry
end RRU
