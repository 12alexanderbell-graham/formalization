import Fwd4.Cor14aA
import QL.Consistency.Turing.Oracle
import QL.Close.Short.FP

/-! Local check (run 2026-12-11T1428Z), not in the manifest: the hypotheses of `Fwd4.cor14a_A` other than the frozen
corollary (which needs Anthropic's whole `QL.Papers.P04`, built only by the replay) and `advA_ppt_const` (run 1228Z's,
which needs `QL.Consistency.Turing.Promise`) are discharged by Anthropic's theorems. -/

example : QL.Fwd4ExistsTests := fun P => P.exists_tests

example : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0) := (QL.Poly.const 0).fp
