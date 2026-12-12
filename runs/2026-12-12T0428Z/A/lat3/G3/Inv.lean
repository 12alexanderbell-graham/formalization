import G3.Defs

/-! # I: the frozen inversion algorithm reads the `b_i` only as rationals (run 2026-12-12T0428Z)

`Theorem_C_detailed` (Anthropic, `PaperDetails/P03.lean`) names its decoder: `M.inversion x z` computes
`b := fracVec x.2` and then works with `x.1` and `b` only (`PaperDetails/P03/Inversion.lean`). So two sample sets with
the same rows and the same `b_i` as rationals, at any two numbers `p`, `p'` of digits, give the same output
(`inversion_congr`). Reader G's word holds the `b_i` as rationals in lowest terms; written with `P = |w|` digits
(`samplesG`), they are the same rationals as at the true number `d` of digits, because the denominator of each `b_i`
divides `2^d` and is at most `2^|w|` (`den_dvd_two_pow_length`). -/

namespace G3

open QL QL.Common QL.P03

theorem i_length_le_flatMap {α β : Type} (f : α → List β) {l : List α} {a : α} (h : a ∈ l) :
    (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem i_digits_length_le (n : ℕ) :
    (Nat.digits 2 n).length ≤ (ReaderLat3G.encNat n).length := by
  unfold ReaderLat3G.encNat
  rw [List.length_append]
  suffices hs : ∀ l : List ℕ,
      l.length ≤ (l.flatMap fun d => if d = 1 then [false, true] else [false, false]).length by
    have := hs (Nat.digits 2 n); omega
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 : 1 ≤ (if x = 1 then [false, true] else [false, false]).length := by split <;> simp
    omega

theorem inversion_congr (M : Invert.LinearAlgebra) {N k q p p' : ℕ}
    (x : Samples (ZMod q) (ZMod (2 ^ p)) N k) (x' : Samples (ZMod q) (ZMod (2 ^ p')) N k)
    (z : Invert.Family N) (h1 : x.1 = x'.1) (h2 : fracVec x.2 = fracVec x'.2) :
    M.inversion x z = M.inversion x' z := by
  simp only [Invert.LinearAlgebra.inversion, h1, h2]

/-- With `P` digits, a rational `0 ≤ b < 1` whose denominator divides `2^P` is written exactly. -/
theorem fracVec_samplesG {k N q : ℕ} (P : ℕ) (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ)
    (hb : ∀ i, 0 ≤ b i ∧ b i < 1) (hd : ∀ i, (b i).den ∣ 2 ^ P) :
    fracVec (samplesG P A b).2 = b := by
  funext i
  obtain ⟨hb0, hb1⟩ := hb i
  obtain ⟨m, hm⟩ := hd i
  have hP : (0 : ℚ) < 2 ^ P := by positivity
  have hx : b i * 2 ^ P = (((b i).num * m : ℤ) : ℚ) := by
    have h2 : ((2 : ℚ) ^ P) = (((b i).den * m : ℕ) : ℚ) := by exact_mod_cast hm
    rw [h2]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (b i).num * m := mul_nonneg (Rat.num_nonneg.2 hb0) (Int.natCast_nonneg m)
  have hnq : ((((b i).num * m).toNat : ℕ) : ℚ) = b i * 2 ^ P := by
    rw [hx]
    have h3 : ((((b i).num * m).toNat : ℕ) : ℤ) = (b i).num * m := Int.toNat_of_nonneg hnn
    rw [← Int.cast_natCast, h3]
  have hlt : ((b i).num * m).toNat < 2 ^ P := by
    have h4 : ((((b i).num * m).toNat : ℕ) : ℚ) < 2 ^ P := by rw [hnq]; nlinarith
    exact_mod_cast h4
  simp only [fracVec, samplesG]
  rw [hx, Int.floor_intCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hnq]
  push_cast
  exact mul_div_cancel_right₀ _ (ne_of_gt hP)

/-- A truncated `b_i = j/2^d` in reader G's word: its denominator divides `2^|w|`. -/
theorem den_dvd_two_pow_length {k N q : ℕ} (d : ℕ) (A : Fin k → Fin N → Fin q) (j : Fin N → ℕ)
    (z : Fin N → Fin N → ℤ) (i : Fin N) :
    ((j i : ℚ) / 2 ^ d).den ∣
      2 ^ (ReaderLat3G.encInput k N q A (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z).length := by
  have hdvd : ((j i : ℚ) / 2 ^ d).den ∣ 2 ^ d := by
    have h := Rat.den_dvd (j i : ℤ) ((2 : ℤ) ^ d)
    rw [Rat.divInt_eq_div] at h
    push_cast at h
    exact_mod_cast h
  obtain ⟨e, -, hde⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hlen : (Nat.digits 2 ((j i : ℚ) / 2 ^ d).den).length ≤
      (ReaderLat3G.encInput k N q A (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z).length := by
    calc _ ≤ (ReaderLat3G.encNat ((j i : ℚ) / 2 ^ d).den).length := i_digits_length_le _
      _ ≤ (ReaderLat3G.encRat ((j i : ℚ) / 2 ^ d)).length := by
          unfold ReaderLat3G.encRat; simp
      _ ≤ ((List.finRange N).flatMap
            fun i => ReaderLat3G.encRat ((fun i => ((j i : ℕ) : ℚ) / 2 ^ d) i)).length :=
          i_length_le_flatMap (fun i => ReaderLat3G.encRat ((fun i => ((j i : ℕ) : ℚ) / 2 ^ d) i))
            (List.mem_finRange i)
      _ ≤ _ := by unfold ReaderLat3G.encInput; simp only [List.length_append]; omega
  have hlt := Nat.lt_base_pow_length_digits (b := 2) (m := ((j i : ℚ) / 2 ^ d).den) (by norm_num)
  rw [hde] at hlt hlen ⊢
  have he : e < (Nat.digits 2 (2 ^ e)).length := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
  exact Nat.pow_dvd_pow 2 (by omega)

end G3

#print axioms G3.inversion_congr
#print axioms G3.fracVec_samplesG
#print axioms G3.den_dvd_two_pow_length
