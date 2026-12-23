import Mathlib

/-! Referee scratch: an `opaque` predicate (as in reader C's `IsDual`, `IsNTPairing`, `IsGenus`,
`IsDegLie`) can be neither proved nor refuted; the kernel does not unfold it. -/

namespace RefTestC

opaque IsGenus (n : ℕ) : Prop

-- Neither of these goes through: `IsGenus` carries no definition the kernel can use.
example : IsGenus 0 := by
  first
  | rfl
  | trivial
  | (unfold IsGenus; trivial)
  | exact sorry

example : ¬ IsGenus 0 := by
  first
  | (unfold IsGenus; simp)
  | exact sorry

end RefTestC
