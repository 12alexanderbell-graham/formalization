import Rev4.CoinLaw
import Closure.Bridge4Regev
import Closure.Bridge4Lambda

/-! # A5 paper 4, reader A: the frozen winning condition of a reader-A adversary is reader A's (run 2026-12-11T1228Z)

From the hostile referee's witness (`referee/RefWitness.lean`), with run 0228Z's bridges `Bridge4.regev_A` and
`Bridge4.noiseRate_A` imported instead of assumed: for `n ≥ 2`, the frozen `Wins n (advA …)` of
`QL.P04.EncryptionFromGapSVP` (advantage at least `n^(-c)`) is reader A's `indcpaAdvantage … ≥ n^(-c)`. -/

namespace Rev4

open ReaderLat4A QL.P04

theorem outProb_bounds (M : POTM) (O : StatelessOracle) (w : List Bool) (b : Bool) :
    0 ≤ outProb M O w b ∧ outProb M O w b ≤ 1 := by
  have bdd : BddAbove (Set.range fun N => haltProb M O w b N (initCfg M)) :=
    ⟨1, by rintro _ ⟨N, rfl⟩; exact haltProb_le_one _ _ _ _ _ _⟩
  exact ⟨(haltProb_nonneg M O w b 0 _).trans (le_ciSup bdd 0),
    ciSup_le fun N => haltProb_le_one _ _ _ _ _ _⟩

theorem noiseRate_pos (k n : ℕ) (hn : 2 ≤ n) : 0 < noiseRate k n := by
  unfold noiseRate sampleCount
  have h1 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have h2 : (0 : ℝ) < ((k * n + 1) * n + 2 * n : ℕ) := by exact_mod_cast (by positivity : 0 < (k * n + 1) * n + 2 * n)
  have : (0 : ℝ) < (Nat.clog 2 n : ℝ) := by exact_mod_cast h1
  positivity

theorem wins_iff (c : ℝ) (k n : ℕ) (hn : 2 ≤ n) (Adv : POTM) :
    ((n : ℝ) ^ (-c) ≤ cpaAdvantage (noiseRate k n)
        (Bridge4.advA (n' := k * n) (m := sampleCount k n) (q := 2 ^ n)
          (fun w => outProb Adv noOracle w true))) ↔
      indcpaAdvantage (k * n) (cor14m k n) (2 ^ n) (cor14alpha k n) Adv ≥ (n : ℝ) ^ (-c) := by
  rw [Bridge4.regev_A _ (noiseRate_pos k n hn) _ (fun w => outProb_bounds Adv noOracle w true), Bridge4.noiseRate_A]
  rfl

end Rev4

#print axioms Rev4.wins_iff
