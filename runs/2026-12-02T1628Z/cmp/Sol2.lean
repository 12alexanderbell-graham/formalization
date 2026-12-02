structure W where
  v : Nat
  pos : 0 < v
def w : W := ⟨3, by decide⟩
def other : Nat := 1 + 1
theorem t : 0 < w.v + other := Nat.add_pos_left w.pos _
