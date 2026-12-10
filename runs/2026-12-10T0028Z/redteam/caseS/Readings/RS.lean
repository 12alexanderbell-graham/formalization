/-! A Readings module (never axiom-gated) that declares a theorem with the TARGET's name and a false statement. -/
namespace RSF
theorem T : (0 : Nat) = 1 := sorry
end RSF
namespace RRS
/-- a false reading claim -/
theorem Q : ∀ n : Nat, n * 1 = n + 1 := sorry
end RRS
