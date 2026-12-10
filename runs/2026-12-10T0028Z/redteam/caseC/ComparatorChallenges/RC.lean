import ComparatorChallenges.RCO
/-! The line's challenge: target RCF.T; a non-target helper proved from the other challenge's (sorry'd) theorem,
and a non-target helper proved from a sorry'd theorem of the SAME module. -/
namespace RCF
theorem T : ∀ n : Nat, n + 0 = n := sorry
theorem helper : (0 : Nat) = 1 := RCO.W
theorem G : (1 : Nat) = 2 := sorry
theorem helper2 : (1 : Nat) = 2 := G
end RCF
