import Rev4.RevDefs2
import Rev4.CoinLaw
import Rev4.Sim
import Rev4.Tau
import Rev4.Compose
import QL.Consistency.Turing.Promise

/-! # A5 paper 4, reverse direction for reader A: a reader-A adversary is a frozen PPT adversary
(run 2026-12-11T1228Z)

Assembly of the coin law (`coin_law`), the simulator (`sim`) and the prefix-code translator (`tau`) with Anthropic's
kernel-checked `QL.ppt_iff_turing` and `QL.fp_iff_turing`. The two translation statements `StrFP k` and
`StrCoinsFP k` (Anthropic's string of `(1^n, view)` to reader A's string, in polynomial time) are hypotheses here.

Route: the machine is `simOut Adv P ∘ tau ∘ g₁` (`g₁` the machine of `StrCoinsFP k`), composed with
`TM2Compose.Poly'.compPoly`; the output map is `detAcc Adv (readerStr v) (P(|readerStr v|))`; the law is `coin_law`
with `L = polyIn c (1^n, v)`, where `c` bounds `P(Q(m))` by `(m + 1)^c` and `Q(m)` bounds `|readerStr v|` through the
output length of the machine of `StrFP k` (`TM2Compose.output_length_le`). -/

namespace Rev4

open ReaderLat4A

/-- A polynomial with natural coefficients is at most `(m + 1)^c` for `m ≥ 1`. -/
theorem poly_le_pow (R : Polynomial ℕ) : ∃ c : ℕ, ∀ m : ℕ, 1 ≤ m → R.eval m ≤ (m + 1) ^ c := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b + 1, fun m hm => ?_⟩
    rw [Polynomial.eval_add, pow_succ]
    have h1 : (m + 1) ^ a ≤ (m + 1) ^ (max a b) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : (m + 1) ^ b ≤ (m + 1) ^ (max a b) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h3 := ha m hm
    have h4 := hb m hm
    nlinarith
  | monomial n a =>
    refine ⟨a + n, fun m hm => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    have h1 : a ≤ (m + 1) ^ a := (Nat.lt_pow_self (by omega : 1 < m + 1)).le
    have h2 : m ^ n ≤ (m + 1) ^ n := Nat.pow_le_pow_left (by omega) n
    exact Nat.mul_le_mul h1 h2

/-- A bit list is no longer than Anthropic's string of it. -/
theorem length_le_bitsOf (l : List Bool) : l.length ≤ (QL.bitsOf l).length := by
  show l.length ≤ (QL.enc l).prefixCode.length
  rw [TauM.prefixCode_enc_list]
  induction l with
  | nil => simp
  | cons b l ih => simp [TauM.code]; omega

/-- Anthropic's string of a pair is not empty. -/
theorem bitsOf_pair_pos {α β : Type} [QL.Enc α] [QL.Enc β] (a : α) (b : β) :
    1 ≤ (QL.bitsOf (a, b)).length := by
  show 1 ≤ (true :: ((QL.enc a).prefixCode ++ (QL.enc b).prefixCode)).length
  simp

/-- `|readerStr v|` is polynomial in the length of Anthropic's string of `(1^n, v)`. -/
theorem readerStr_bound (k : ℕ → ℕ) (h1 : StrFP k) : ∃ Q : Polynomial ℕ, ∀ (n : ℕ) (v : View k n),
    (readerStr v).length ≤ Q.eval (QL.bitsOf (QL.unary n, v)).length := by
  obtain ⟨g, ⟨M⟩, hg⟩ := QL.fp_iff_turing.1 h1
  refine ⟨Polynomial.X + M.time * Polynomial.C (TM2Compose.pushConst M.tm), fun n v => ?_⟩
  have hp := (hg ⟨n, v⟩).length_le
  have ho := TM2Compose.output_length_le M.tm _ _ _ (M.outputsFun (QL.bitsOf (QL.unary n, v)))
  have hl := length_le_bitsOf (readerStr v)
  simp only [List.length_map, id_eq, List.length_cons] at ho hp
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  linarith

/-- The right side of `QL.ppt_iff_turing` for the frozen adversary of a reader-A adversary. -/
theorem advA_turing (k : ℕ → ℕ) (h1 : StrFP k) (h2 : StrCoinsFP k) (Adv : POTM) (hAdv : PolyTime Adv) :
    ∃ (g : List Bool → List Bool) (c : ℕ) (f : ∀ _ : (Σ n, View k n), List Bool → Bool),
      Crypto.Complexity.TM2.PolyTimeStr g ∧
      ∀ i : (Σ n, View k n),
        (∀ r : List Bool, r.length = QL.Cryptography.polyIn c (QL.unary i.1, i.2) →
          true :: QL.bitsOf (f i r) <+: g (QL.bitsOf ((QL.unary i.1, i.2), r))) ∧
        Bridge4.advA (fun w => outProb Adv noOracle w true) i.2 =
          (QL.Cryptography.coins (QL.Cryptography.polyIn c (QL.unary i.1, i.2))).map (f i) := by
  obtain ⟨P, hP⟩ := hAdv
  obtain ⟨Q, hQ⟩ := readerStr_bound k h1
  obtain ⟨c, hc⟩ := poly_le_pow (P.comp Q)
  obtain ⟨g₁, ⟨M₁⟩, hg₁⟩ := QL.fp_iff_turing.1 h2
  obtain ⟨Mτ⟩ := tau_poly
  obtain ⟨Ms⟩ := sim Adv P hP
  refine ⟨simOut Adv P ∘ tau ∘ g₁, c,
    fun i r => detAcc Adv (readerStr i.2) (P.eval (readerStr i.2).length) r,
    ⟨TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly M₁ Mτ) Ms⟩, fun i => ⟨fun r _ => ?_, ?_⟩⟩
  · obtain ⟨junk, hj⟩ := hg₁ (i, r)
    have e : (simOut Adv P ∘ tau ∘ g₁) (QL.bitsOf ((QL.unary i.1, i.2), r)) =
        true :: QL.bitsOf (detAcc Adv (readerStr i.2) (P.eval (readerStr i.2).length) r) := by
      have e1 : tau (g₁ (QL.bitsOf ((QL.unary i.1, i.2), r))) = selfDelim (readerStr i.2) ++ r := by
        rw [← tau_spec (readerStr i.2) r junk]
        exact congrArg tau hj.symm
      show simOut Adv P (tau (g₁ (QL.bitsOf ((QL.unary i.1, i.2), r)))) = _
      rw [e1, simOut, splitSD_selfDelim, outBits_eq]
    rw [e]
  · have hL : P.eval (readerStr i.2).length ≤ QL.Cryptography.polyIn c (QL.unary i.1, i.2) :=
      calc P.eval (readerStr i.2).length
          ≤ P.eval (Q.eval (QL.bitsOf (QL.unary i.1, i.2)).length) := eval_mono_nat P (hQ i.1 i.2)
        _ = (P.comp Q).eval (QL.bitsOf (QL.unary i.1, i.2)).length := (Polynomial.eval_comp ..).symm
        _ ≤ ((QL.bitsOf (QL.unary i.1, i.2)).length + 1) ^ c := hc _ (bitsOf_pair_pos _ _)
    exact coin_law Adv (readerStr i.2) _ _ (hP _) hL

theorem advA_ppt (k : ℕ → ℕ) (h1 : StrFP k) (h2 : StrCoinsFP k) (Adv : POTM) (hAdv : PolyTime Adv) :
    QL.Cryptography.PPTInParameter (X := View k) (Y := fun _ => Bool)
      (fun n v => Bridge4.advA (fun w => outProb Adv noOracle w true) v) := by
  obtain ⟨g, c, f, hg, h⟩ := advA_turing k h1 h2 Adv hAdv
  exact QL.ppt_iff_turing.2 ⟨g, c, f, hg, h⟩

end Rev4

#print axioms Rev4.advA_ppt
