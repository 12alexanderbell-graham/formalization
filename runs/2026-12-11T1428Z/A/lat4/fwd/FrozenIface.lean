import Fwd4.FwdDefs

/-! Stub of writer W3 (run 2026-12-11T1428Z, frozen before the writer starts). Local check only: the writer copies the
statement verbatim into its own module `Fwd4.Frozen` (same name `Fwd4.turing_of_algorithm`), proves it, and ends with
an `example : <type> := turing_of_algorithm`-style check and `#print axioms`.

From the frozen Corollary 1.4 (a)'s algorithm (an oracle-free `PolyOracleProgram` with `PolynomialOnBases` that solves
GapSVP with the empty test) to an Anthropic oracle Turing machine, by Anthropic's own `exists_tests` (taken as the
hypothesis `hex`, its exact type; `hfp` is `(QL.Poly.const 0).fp`, as in Anthropic's `moduli_turing`): the machine
halts in time on every independent basis and `d > 0` (`TuringHalts`), and whenever the algorithm solves GapSVP in rank
`n` within `γ`, the machine run for `τ ≥ (|y| + 2)^e` steps on the string of `y = (basis, d)`, with ANY string oracle
whose answers are short (the test's query type is empty, so every such oracle is admissible), outputs the string of
`true` with probability at least 2/3 on YES instances and the string of `false` with probability at least 2/3 on NO
instances. -/

noncomputable section

namespace Fwd4

open QL QL.Common QL.P04

theorem turing_of_algorithm (hex : Fwd4ExistsTests)
    (hfp : FP (fun i : (Σ n, RatMatrix n n × ℚ) => i.2) (fun _ => 0))
    (algorithm : PolyOracleProgram) (hpoly : PolynomialOnBases algorithm) :
    ∃ (kk : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring kk Q) (e : ℕ), QL.P04.End.TuringHalts M e ∧
      ∀ (n : ℕ) (γ : ℝ), QL.P04.SolvesGapSVP algorithm n γ (Query := Empty) nofun →
        ∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 → ∀ τ : ℕ, (bitSize y + 2) ^ e ≤ τ →
          ∀ K : StringOracle, K.Short OracleTuring.testBits →
            (Euclid.successiveMinimum (latticeOf y.1) 1 ≤ y.2 →
              (2 : ℝ) / 3 ≤ (((M.law τ (bitsOf y) K).map (·.1)) (some (bitsOf true))).toReal) ∧
            (γ * y.2 < Euclid.successiveMinimum (latticeOf y.1) 1 →
              (2 : ℝ) / 3 ≤ (((M.law τ (bitsOf y) K).map (·.1)) (some (bitsOf false))).toReal) := by
  sorry

end Fwd4
