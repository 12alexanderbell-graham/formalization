import B4.CoinLawB
import B4.SimB
import B4.StrFPB
import Rev4.RevAssembly
import Closure.Bridge4Regev

/-! # A5 paper 4, reverse direction for reader B: a reader-B adversary is a frozen PPT adversary
(run 2026-12-11T1828Z)

Run 1228Z's `Rev4.advA_turing`/`advA_ppt` (`RevAssembly.lean`) for reader B's machine and reader B's word: the
machine is `simOutB A.M A.a A.e ∘ tau ∘ g₁` (`g₁` the machine of `StrCoinsFPB k`, `Rev4.tau` the prefix-code
translator of run 1228Z, `simB` the simulator, W2), composed with `TM2Compose.Poly'.compPoly`; the output map is
`detAccB A.M w (A.a |w|^A.e)` with `w` reader B's word of the view; the law is `coin_lawB` (W1) with
`L = polyIn c (1^n, v)`, where `c` bounds `A.a (Q m)^A.e` by `(m + 1)^c` and `Q` bounds `|readerStrB v|` through the
output length of the machine of `StrFPB k`. `winsB_iff`: the frozen winning condition of `Bridge4.advB` is reader B's
advantage condition (`Bridge4.regev_B`, run 0228Z). -/

namespace B4

open ReaderLat4B Rev4

/-- Reader B's word of a view. -/
def wordB {k : ℕ → ℕ} {n : ℕ} (v : View k n) : List Sym :=
  encRegev n (k n) (QL.P04.sampleCount (k n) n) (k n * n) (fun i j => (v.1.1 i j).val)
    (fun i => (v.1.2 i).val) (fun j => (v.2.1 j).val) (v.2.2).val

theorem readerStrB_eq {k : ℕ → ℕ} {n : ℕ} (v : View k n) : readerStrB v = wordBits (wordB v) := rfl

/-- `|readerStrB v|` is polynomial in the length of Anthropic's string of `(1^n, v)`. -/
theorem readerStrB_bound (k : ℕ → ℕ) (h1 : StrFPB k) : ∃ Q : Polynomial ℕ, ∀ (n : ℕ) (v : View k n),
    (readerStrB v).length ≤ Q.eval (QL.bitsOf (QL.unary n, v)).length := by
  obtain ⟨g, ⟨M⟩, hg⟩ := QL.fp_iff_turing.1 h1
  refine ⟨Polynomial.X + M.time * Polynomial.C (TM2Compose.pushConst M.tm), fun n v => ?_⟩
  have hp := (hg ⟨n, v⟩).length_le
  have ho := TM2Compose.output_length_le M.tm _ _ _ (M.outputsFun (QL.bitsOf (QL.unary n, v)))
  have hl := length_le_bitsOf (readerStrB v)
  simp only [List.length_map, id_eq, List.length_cons] at ho hp
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  linarith

/-- The right side of `QL.ppt_iff_turing` for the frozen adversary of a reader-B adversary. -/
theorem advB_turing (k : ℕ → ℕ) (h1 : StrFPB k) (h2 : StrCoinsFPB k) (A : PPTAdversary) :
    ∃ (g : List Bool → List Bool) (c : ℕ) (f : ∀ _ : (Σ n, View k n), List Bool → Bool),
      Crypto.Complexity.TM2.PolyTimeStr g ∧
      ∀ i : (Σ n, View k n),
        (∀ r : List Bool, r.length = QL.Cryptography.polyIn c (QL.unary i.1, i.2) →
          true :: QL.bitsOf (f i r) <+: g (QL.bitsOf ((QL.unary i.1, i.2), r))) ∧
        Bridge4.advB i.1 (k i.1) A.acc i.2 =
          (QL.Cryptography.coins (QL.Cryptography.polyIn c (QL.unary i.1, i.2))).map (f i) := by
  obtain ⟨Q, hQ⟩ := readerStrB_bound k h1
  obtain ⟨c, hc⟩ := poly_le_pow (Polynomial.C A.a * Q ^ A.e)
  obtain ⟨g₁, ⟨M₁⟩, hg₁⟩ := QL.fp_iff_turing.1 h2
  obtain ⟨Mτ⟩ := tau_poly
  obtain ⟨Ms⟩ := simB A.M A.a A.e A.clock
  refine ⟨simOutB A.M A.a A.e ∘ tau ∘ g₁, c,
    fun i r => detAccB A.M (wordB i.2) (A.a * (wordB i.2).length ^ A.e) r,
    ⟨TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly M₁ Mτ) Ms⟩, fun i => ⟨fun r _ => ?_, ?_⟩⟩
  · obtain ⟨junk, hj⟩ := hg₁ (i, r)
    have e1 : tau (g₁ (QL.bitsOf ((QL.unary i.1, i.2), r))) = ReaderLat4A.selfDelim (readerStrB i.2) ++ r := by
      rw [← tau_spec (readerStrB i.2) r junk]
      exact congrArg tau hj.symm
    have e : (simOutB A.M A.a A.e ∘ tau ∘ g₁) (QL.bitsOf ((QL.unary i.1, i.2), r)) =
        true :: QL.bitsOf (detAccB A.M (wordB i.2) (A.a * (wordB i.2).length ^ A.e) r) := by
      show simOutB A.M A.a A.e (tau (g₁ (QL.bitsOf ((QL.unary i.1, i.2), r)))) = _
      rw [e1, simOutB, splitSD_selfDelim, readerStrB_eq, bitsWord_wordBits, outBits_eq]
    rw [e]
  · have hL : A.a * (wordB i.2).length ^ A.e ≤ QL.Cryptography.polyIn c (QL.unary i.1, i.2) := by
      have hw : (wordB i.2).length ≤ Q.eval (QL.bitsOf (QL.unary i.1, i.2)).length := by
        have h3 := hQ i.1 i.2
        rw [readerStrB_eq, wordBits_length] at h3
        omega
      calc A.a * (wordB i.2).length ^ A.e
          ≤ A.a * (Q.eval (QL.bitsOf (QL.unary i.1, i.2)).length) ^ A.e :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
        _ = (Polynomial.C A.a * Q ^ A.e).eval (QL.bitsOf (QL.unary i.1, i.2)).length := by
            simp [Polynomial.eval_mul, Polynomial.eval_pow]
        _ ≤ ((QL.bitsOf (QL.unary i.1, i.2)).length + 1) ^ c := hc _ (bitsOf_pair_pos _ _)
    exact coin_lawB A.M (wordB i.2) _ _ (A.clock _) hL

theorem advB_ppt (k : ℕ → ℕ) (h1 : StrFPB k) (h2 : StrCoinsFPB k) (A : PPTAdversary) :
    QL.Cryptography.PPTInParameter (X := View k) (Y := fun _ => Bool)
      (fun n v => Bridge4.advB n (k n) A.acc v) := by
  obtain ⟨g, c, f, hg, h⟩ := advB_turing k h1 h2 A
  exact QL.ppt_iff_turing.2 ⟨g, c, f, hg, h⟩

theorem advB_ppt_const (k : ℕ) (A : PPTAdversary) :
    QL.Cryptography.PPTInParameter (X := View (fun _ => k)) (Y := fun _ => Bool)
      (fun n v => Bridge4.advB n k A.acc v) :=
  advB_ppt (fun _ => k) (strFPB_const k) (strCoinsFPB_const k) A

theorem advB_ppt_largest (c₀ : ℕ) (A : PPTAdversary) :
    QL.Cryptography.PPTInParameter (X := View (QL.P04.largestExponent c₀)) (Y := fun _ => Bool)
      (fun n v => Bridge4.advB n (QL.P04.largestExponent c₀ n) A.acc v) :=
  advB_ppt _ (strFPB_largest c₀) (strCoinsFPB_largest c₀) A

end B4

#print axioms B4.advB_ppt_const
#print axioms B4.advB_ppt_largest
