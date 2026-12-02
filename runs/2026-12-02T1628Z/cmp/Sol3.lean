structure W where
  v : Nat
  pos : 0 < v
def w : W := sorry
def other : Nat := 2
theorem t : 0 < w.v + other := Nat.add_pos_left w.pos _
