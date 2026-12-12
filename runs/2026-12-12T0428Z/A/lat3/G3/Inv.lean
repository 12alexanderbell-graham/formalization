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

theorem inversion_congr (M : Invert.LinearAlgebra) {N k q p p' : ℕ}
    (x : Samples (ZMod q) (ZMod (2 ^ p)) N k) (x' : Samples (ZMod q) (ZMod (2 ^ p')) N k)
    (z : Invert.Family N) (h1 : x.1 = x'.1) (h2 : fracVec x.2 = fracVec x'.2) :
    M.inversion x z = M.inversion x' z := by
  unfold Invert.LinearAlgebra.inversion
  rw [h1, h2]

/-- With `P` digits, a rational `0 ≤ b < 1` whose denominator divides `2^P` is written exactly. -/
theorem fracVec_samplesG {k N q : ℕ} (P : ℕ) (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ)
    (hb : ∀ i, 0 ≤ b i ∧ b i < 1) (hd : ∀ i, (b i).den ∣ 2 ^ P) :
    fracVec (samplesG P A b).2 = b := by
  sorry

/-- A truncated `b_i = j/2^d` in reader G's word: its denominator divides `2^|w|`. -/
theorem den_dvd_two_pow_length {k N q : ℕ} (d : ℕ) (A : Fin k → Fin N → Fin q) (j : Fin N → ℕ)
    (z : Fin N → Fin N → ℤ) (i : Fin N) :
    ((j i : ℚ) / 2 ^ d).den ∣
      2 ^ (ReaderLat3G.encInput k N q A (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z).length := by
  sorry

end G3

#print axioms G3.inversion_congr
#print axioms G3.fracVec_samplesG
#print axioms G3.den_dvd_two_pow_length
