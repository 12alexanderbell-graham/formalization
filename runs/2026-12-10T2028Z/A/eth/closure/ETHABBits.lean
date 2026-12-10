import Readings.ETHC

/-!
# Bit facts shared by the A3 reader-A and reader-B closures (run 2026-12-10T2028Z, project eth)

Readers A and B write numbers as `Nat.bits` (least significant bit first, no trailing zeros); reader C
writes them as `bitsFixed w` (exactly `w` bits, least significant first). `bitsFixed_eq`: for
`i < 2^w` the fixed-width word is the `Nat.bits` word followed by zeros up to width `w`.
-/

namespace ETHABBits

theorem bits_length (i : ℕ) : (Nat.bits i).length = Nat.size i := Nat.size_eq_bits_len i

theorem bitsFixed_succ (s v : ℕ) :
    ReaderETHC.bitsFixed (s + 1) v = v.testBit 0 :: ReaderETHC.bitsFixed s (v / 2) := by
  simp only [ReaderETHC.bitsFixed, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Nat.testBit_add_one]

theorem bits_pos (i : ℕ) (h : 0 < i) : Nat.bits i = i.testBit 0 :: Nat.bits (i / 2) := by
  have e : i = Nat.bit (i.testBit 0) (i / 2) := by
    rw [Nat.bit_val]
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;>
      simp [Nat.testBit_zero, h2] <;> omega
  conv_lhs => rw [e]
  apply Nat.bits_append_bit
  intro h0
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · omega
  · simp [Nat.testBit_zero, h2]

/-- **A fixed-width word is the `Nat.bits` word padded with zeros.** -/
theorem bitsFixed_eq : ∀ (w i : ℕ), i < 2 ^ w →
    ReaderETHC.bitsFixed w i = Nat.bits i ++ List.replicate (w - Nat.size i) false
  | 0, i, h => by
    have : i = 0 := by simpa using h
    subst this; simp [ReaderETHC.bitsFixed]
  | w + 1, i, h => by
    rw [bitsFixed_succ, bitsFixed_eq w (i / 2) (by rw [pow_succ] at h; omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simp [List.replicate_succ]
    · rw [bits_pos i hp, List.cons_append]
      congr 2
      have e1 : Nat.size i = Nat.size (i / 2) + 1 := by
        rw [← bits_length, ← bits_length, bits_pos i hp, List.length_cons]
      rw [e1, Nat.add_sub_add_right]

theorem size_le_of_lt {i w : ℕ} (h : i < 2 ^ w) : Nat.size i ≤ w := Nat.size_le.2 h

theorem lt_two_pow_size_of_lt {i n : ℕ} (h : i < n) : i < 2 ^ Nat.size n :=
  lt_of_lt_of_le h (Nat.lt_size_self n).le

end ETHABBits
