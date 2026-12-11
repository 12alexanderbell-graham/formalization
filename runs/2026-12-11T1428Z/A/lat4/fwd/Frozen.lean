import Fwd4.FwdDefs

/-! Writer W3 (run 2026-12-11T1428Z): `Fwd4.turing_of_algorithm`, from the frozen Corollary 1.4 (a)'s algorithm to an
Anthropic oracle Turing machine, by Anthropic's `exists_tests` (the hypothesis `hex`, its exact type). -/

noncomputable section

namespace Fwd4

open QL QL.Common QL.P04

/-- The stateless oracle on the empty query type: its class is `asOracle nofun`. -/
def emptyOracle : RandomFunction Empty fun _ => Bool := fun q => q.elim

theorem emptyOracle_spec : emptyOracle.spec = asOracle (nofun : Empty → PMF Bool) := by
  funext q; exact q.elim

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
  obtain ⟨k, Q, finite, M, e, tests⟩ := hex algorithm hfp
  refine ⟨k, Q, finite, M, e, fun n y basis pos τ late => (tests ⟨n, y⟩).2.2 (hpoly n y.1 y.2 basis pos) τ ?_,
    fun n γ solves y basis pos τ late K short => ?_⟩
  · exact_mod_cast (zero_add (bitSize y)).symm ▸ late
  have runs := solves y.1 y.2 basis pos
  rw [← emptyOracle_spec] at runs
  have tested := (tests ⟨n, y⟩).1 emptyOracle _ runs τ (by exact_mod_cast (zero_add (bitSize y)).symm ▸ late)
  have obeys : K.Obeys OracleTuring.testBits emptyOracle.spec := ⟨short, fun _ q => q.elim⟩
  obtain ⟨μ, ⟨yes, no⟩, law⟩ := tested.output K obeys
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := yes h
    rw [law true]
    simpa [PMF.prob, PMF.toOuterMeasure_apply_singleton] using this
  · have := no h
    rw [law false]
    simpa [PMF.prob, PMF.toOuterMeasure_apply_singleton] using this

example : type_of% @turing_of_algorithm := turing_of_algorithm

end Fwd4

#print axioms Fwd4.turing_of_algorithm
