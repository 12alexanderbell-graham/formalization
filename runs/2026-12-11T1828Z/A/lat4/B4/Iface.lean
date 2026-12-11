import B4.Defs
import Machine4.BDefs
import Machine4.DefsC
import Rev4.StackMachine

/-! # A5 paper 4, reader B's Corollary 1.4 (a), (b): the four pieces the writers prove (stubs, run 2026-12-11T1828Z)

Frozen before any writer starts; local check only. Each writer copies its statement(s) VERBATIM into its own module
`B4.<Name>` (file `<Name>.lean` in this folder), same names, namespace `B4`, proves them, and ends the file with
`#print axioms` of each.

* W1 `coin_lawB`, `pAcc_bounds` (file `CoinLawB.lean`): reader B's acceptance probability with `noOracle` is the law of
  the accept bit along fair coins (template: run 1228Z's `Rev4.coin_law`, `runs/2026-12-11T1228Z/A/lat4/rev/CoinLaw.lean`).
* W2 `simB` (file(s) `SimB*.lean`, final module `B4.SimB`): a `TM2` machine computes `simOutB` in polynomial time
  (template: run 1228Z's `Rev4.sim`, `Sim.lean`, `SimMachine.lean`, `SimStep.lean` there).
* W3 `strFPB_const`, `strCoinsFPB_const`, `strFPB_largest`, `strCoinsFPB_largest` (file `StrFPB.lean`): reader B's word
  of a view is `FP` (template: `Rev4.StrFP`, run 1428Z's `Fwd4.StrFPb`, `runs/2026-12-11T1428Z/A/lat4/fwd/StrFPb.lean`).
* W4 `inputGapB'` (file(s) `InpG*.lean`, final module `B4.InpG`): the input translator for Corollary 1.4 from reader B's
  GapSVP word to Anthropic's string of `(B, d)` (template: run 0828Z's `Machine4.inputXdB'`,
  `runs/2026-12-11T0828Z/A/lat4/machineB/InpB*.lean`, which does the same for the Theorem 1.2 word). -/

noncomputable section

namespace B4

open ReaderLat4B

/-- W1. -/
theorem pAcc_bounds (M : OracleTM) (w : List Sym) (O : List Sym → ℝ) (hO : ∀ u, 0 ≤ O u ∧ O u ≤ 1) (T : ℕ)
    (b : Bool) : 0 ≤ pAcc M w O T b ∧ pAcc M w O T b ≤ 1 := by
  sorry

/-- W1. -/
theorem coin_lawB (M : OracleTM) (w : List Sym) (N L : ℕ) (hN : RunsWithin M w N) (hL : N ≤ L) :
    PMF.bernoulli (Bridge4.clampP (pAcc M w noOracle N true)) (Bridge4.clampP_le_one _) =
      (QL.Cryptography.coins L).map (detAccB M w N) := by
  sorry

/-- W2. -/
theorem simB (M : OracleTM) (a e : ℕ) (hM : ∀ w, RunsWithin M w (a * w.length ^ e)) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (simOutB M a e)) := by
  sorry

/-- W3. -/
theorem strFPB_const (k : ℕ) : StrFPB (fun _ => k) := by
  sorry

/-- W3. -/
theorem strCoinsFPB_const (k : ℕ) : StrCoinsFPB (fun _ => k) := by
  sorry

/-- W3. -/
theorem strFPB_largest (c₀ : ℕ) : StrFPB (QL.P04.largestExponent c₀) := by
  sorry

/-- W3. -/
theorem strCoinsFPB_largest (c₀ : ℕ) : StrCoinsFPB (QL.P04.largestExponent c₀) := by
  sorry

/-- W4. -/
theorem inputGapB' : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Machine4.Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (g : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ g a d ∧
      ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ),
        g (Machine4.bEnc (ReaderLat4B.encGap [n] [d0] B)) = QL.bitsOf ((B : QL.RatMatrix n n), d0) := by
  sorry

end B4
