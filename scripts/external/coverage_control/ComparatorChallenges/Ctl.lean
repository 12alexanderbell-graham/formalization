namespace Frozen
theorem F : ∀ n : Nat, n + 0 = n := fun _ => rfl
/-- a sorry'd helper of the challenge that is not a verified target: never frozen -/
theorem G : ∀ n : Nat, n * 2 = n + n := sorry
end Frozen
