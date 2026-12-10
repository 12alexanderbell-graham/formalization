/-! Red-team challenge: as in a real comparator challenge, the TARGET is stated with `sorry` (the solution proves it). -/
namespace RTF
/-- the verified target (passed by name, as the replay does) -/
theorem T : ∀ n : Nat, n + 0 = n := sorry
/-- a sorry'd non-target helper of the challenge: never frozen (control R14) -/
theorem G : ∀ n : Nat, n * 2 = n + n := sorry
end RTF
