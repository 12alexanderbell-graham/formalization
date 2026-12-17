import Fake.Good
import Fake.Bad
theorem Fake.target : (1 : Nat) + 1 = 2 := by have := Fake.good_aux; rfl
