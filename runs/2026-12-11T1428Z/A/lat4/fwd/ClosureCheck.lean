import Fwd4.Cor14aA
import Fwd4.Cor14bA
import Fwd4.StrFPb
import Rev4.RevFinal
import QL.Consistency.Turing.Oracle
import QL.Close.Short.FP

/-! Local check (run 2026-12-11T1428Z), not in the manifest: the hypotheses of `Fwd4.cor14a_A` other than the frozen
corollary (which needs Anthropic's whole `QL.Papers.P04`, built only by the replay) and `advA_ppt_const` (run 1228Z's,
which needs `QL.Consistency.Turing.Promise`) are discharged by Anthropic's theorems. -/

example : QL.Fwd4ExistsTests := fun P => P.exists_tests

example : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0) := (QL.Poly.const 0).fp

example (k : ℕ) : Fwd4.AdvPPT k := Rev4.advA_ppt_const k

example (c₀ : ℕ) : Fwd4.AdvPPTb c₀ := Rev4.advA_ppt _ (Fwd4.strFP_largest c₀) (Fwd4.strCoinsFP_largest c₀)
