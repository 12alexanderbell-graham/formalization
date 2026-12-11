import Fwd4.Cor83
import Fwd4.Ptc

/-! Referee witness (REFEREE83). `QL.P04.End.ref83_mt` is a stand-in with the signature of Anthropic's
`moduli_turing` copied character for character from `Papers.lean:212`, with the same namespace and opens (proof
`sorry`: it only stands in for the real constant, which needs `QL.Consistency.Turing.Papers`, not built here).
Checks: (a) the closure term of `ClosureCor83A.lean`, with this constant in place of `moduli_turing`, elaborates
against `type_of% @ReaderLat4A.reading_cor_8_3`; (b) the stand-in's type is defeq to `Fwd4ModuliTuring` both ways
(`@` and eta-expanded with the implicit binders). -/

namespace QL

open Common Real
open Euclid (successiveMinimum dual flatness minNormalizedDet)

namespace P04.End

theorem ref83_mt {c : ℝ} (c' : ℝ) {c₀ : ℕ} (hc : 0 < c) (h₀ : 1 ≤ c₀) :
    ∃ (C : ℝ) (n₀ : ℕ), TuringModuli c c' c₀ n₀ fun n => C * n * log n ^ (3 / 2 + (1 + c) / c₀ : ℝ) := by
  sorry

example : Fwd4ModuliTuring := @ref83_mt
example (h : Fwd4ModuliTuring) : ∀ {c : ℝ} (c' : ℝ) {c₀ : ℕ} (hc : 0 < c) (h₀ : 1 ≤ c₀),
    ∃ (C : ℝ) (n₀ : ℕ), TuringModuli c c' c₀ n₀ fun n => C * n * log n ^ (3 / 2 + (1 + c) / c₀ : ℝ) := @h
-- the exponent really is real division and `log` is `Real.log`
example : Fwd4ModuliTuring = ∀ {c : ℝ} (c' : ℝ) {c₀ : ℕ} (_ : 0 < c) (_ : 1 ≤ c₀),
    ∃ (C : ℝ) (n₀ : ℕ), TuringModuli c c' c₀ n₀ fun n =>
      C * (n : ℝ) * Real.log (n : ℝ) ^ ((3 : ℝ) / 2 + (1 + c) / (c₀ : ℝ)) := rfl

end P04.End

end QL

theorem ref83_closure : type_of% @ReaderLat4A.reading_cor_8_3 :=
  fun c c' hc hc' c₀ hc₀ => Fwd4.cor83_A (@QL.P04.End.ref83_mt) Fwd4.fp_nat_of_ptc Fwd4.fp_rat_of_ptc
    c c' hc hc' c₀ hc₀

-- the frozen reading is unchanged in the compiled environment
example : type_of% @ReaderLat4A.reading_cor_8_3 = ∀ (c c' : ℝ) (hc : 0 < c) (hc' : 0 ≤ c') (c₀ : ℕ) (hc₀ : 1 ≤ c₀),
    ∃ C : ℝ, ∀ (q' m' : ℕ → ℕ) (β : ℕ → ℝ) (β2 : ℕ → ℚ),
      (∀ᶠ n in Filter.atTop,
        1 ≤ q' n ∧ q' n ≤ 2 ^ n ∧ 1 ≤ m' n ∧ (m' n : ℝ) ≤ (n : ℝ) ^ c' ∧
        β n ^ 2 = ((β2 n : ℚ) : ℝ) ∧ (n : ℝ) ^ (-c) ≤ β n ∧ β n < 1 ∧
        β n * q' n ≥ 2 * Real.sqrt ((n : ℝ) * ((ReaderLat4A.kOf c₀ n * n + 3) * n : ℕ))) →
      ReaderLat4A.PolyTimeComputable (fun n => ReaderLat4A.encNat (q' n)) →
      ReaderLat4A.PolyTimeComputable (fun n => ReaderLat4A.encNat (m' n)) →
      ReaderLat4A.PolyTimeComputable (fun n => ReaderLat4A.encRat (β2 n)) →
      ∃ M : ReaderLat4A.POTM, ReaderLat4A.PolyTime M ∧
        ∀ᶠ n in Filter.atTop, ∀ O : ReaderLat4A.StatelessOracle,
          ReaderLat4A.lweAdvantage ((ReaderLat4A.kOf c₀ n * n + 3) * n) (m' n) (q' n) (β n) O ≥ (n : ℝ) ^ (-c') →
            ReaderLat4A.SolvesGapSVP M O n (C * n * Real.log n ^ ((3 : ℝ) / 2 + (1 + c) / (c₀ : ℝ))) := rfl

#print axioms ref83_closure
