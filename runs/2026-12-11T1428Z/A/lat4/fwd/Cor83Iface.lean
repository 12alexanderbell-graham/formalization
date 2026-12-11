import Fwd4.Compose4
import Fwd4.Defs83
import Closure.Bridge4Lambda
import Closure.Bridge4Lwe

/-! Stub of writer W5 (run 2026-12-11T1428Z, frozen before the writer starts). Local check only: the writer copies the
statement verbatim into its own module `Fwd4.Cor83` (same name `Fwd4.cor83_A`), proves it, and ends with an
`example … : type_of% (reading_cor_8_3 c c' hc hc' c₀ hc₀) := cor83_A …` check and `#print axioms`.

Blind reader A's Corollary 8.3 (`runs/2026-12-11T0028Z/A/lat4/A/reading.lean:443`, statement below verbatim after the
hypotheses) from Anthropic's `moduli_turing` (its exact type `Fwd4ModuliTuring`, `Defs83.lean`), this run's
`anth_to_potm_gapq` (`Compose4.lean`: Anthropic oracle TM → reader-A `POTM` with `PolyTime`, input and oracle
translated), and writer W4's `fp_nat_of_ptc`/`fp_rat_of_ptc` (their types as hypotheses `hN`, `hR`). -/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

theorem cor83_A (hmod : QL.P04.End.Fwd4ModuliTuring)
    (hN : ∀ q : ℕ → ℕ, PolyTimeComputable (fun n => encNat (q n)) → QL.FP QL.unary q)
    (hR : ∀ b : ℕ → ℚ, PolyTimeComputable (fun n => encRat (b n)) → QL.FP QL.unary b)
    (c c' : ℝ) (hc : 0 < c) (hc' : 0 ≤ c') (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    ∃ C : ℝ, ∀ (q' m' : ℕ → ℕ) (β : ℕ → ℝ) (β2 : ℕ → ℚ),
      (∀ᶠ n in Filter.atTop,
        1 ≤ q' n ∧ q' n ≤ 2 ^ n ∧ 1 ≤ m' n ∧ (m' n : ℝ) ≤ (n : ℝ) ^ c' ∧
        β n ^ 2 = ((β2 n : ℚ) : ℝ) ∧ (n : ℝ) ^ (-c) ≤ β n ∧ β n < 1 ∧
        β n * q' n ≥ 2 * Real.sqrt ((n : ℝ) * ((kOf c₀ n * n + 3) * n : ℕ))) →
      PolyTimeComputable (fun n => encNat (q' n)) →
      PolyTimeComputable (fun n => encNat (m' n)) →
      PolyTimeComputable (fun n => encRat (β2 n)) →
      ∃ M : POTM, PolyTime M ∧
        ∀ᶠ n in Filter.atTop, ∀ O : StatelessOracle,
          lweAdvantage ((kOf c₀ n * n + 3) * n) (m' n) (q' n) (β n) O ≥ (n : ℝ) ^ (-c') →
            SolvesGapSVP M O n (C * n * Real.log n ^ ((3 : ℝ) / 2 + (1 + c) / (c₀ : ℝ))) := by
  sorry

end Fwd4
