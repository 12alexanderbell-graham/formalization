import Closure.Variance
import OAI.Combinatorics.SharpThreshold.Main
/-! O85 Theorem 1.2 (`thm:variance`) closed outright from OpenAI's own library theorem
`OAI.Problem313.variance_influence_bound` (lean/OAI/Combinatorics/SharpThreshold/Main.lean:24), which no
comparator challenge states (run 2026-12-09T2228Z). The replay line names it as a verified target, so its
axioms are checked; `ClosureVariance.closure_X` carries it to each blind reading. -/
namespace ClosureVarianceFinal

theorem closure_A_final : type_of% @ReaderVA.reading_variance :=
  ClosureVariance.closure_A OAI.Problem313.variance_influence_bound

theorem closure_B_final : type_of% @ReaderVB.reading_variance :=
  ClosureVariance.closure_B OAI.Problem313.variance_influence_bound

theorem closure_C_final : type_of% @ReaderVC.reading_variance :=
  ClosureVariance.closure_C OAI.Problem313.variance_influence_bound

end ClosureVarianceFinal
