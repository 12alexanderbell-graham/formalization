import B4.Cor14aB
import B4.Cor14bB
import B4.RevB
import QL.Consistency.Turing.Oracle
import QL.Close.Short.FP

/-! Local check (run 2026-12-11T1828Z), not in the manifest: every hypothesis of `B4.cor14a_B` and `B4.cor14b_B` but
the frozen corollaries (Anthropic's whole `QL.Papers.P04`, built only by the replay) is discharged by Anthropic's
theorems or ours, with the exact terms of `ClosureCor14aB.lean`/`ClosureCor14bB.lean`. -/

example : QL.Fwd4ExistsTests := fun P => P.exists_tests

example : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0) := (QL.Poly.const 0).fp

example (k : ℕ) : B4.AdvPPTB k := B4.advB_ppt_const k

example (c₀ : ℕ) : B4.AdvPPTBb c₀ := B4.advB_ppt_largest c₀

example (hcor : QL.P04.Corollary_1_4a) : type_of% @ReaderLat4B.reading_cor_1_4a :=
  fun c hc k hk => B4.cor14a_B hcor (fun P => P.exists_tests) (QL.Poly.const 0).fp c hc k hk (B4.advB_ppt_const k)

example (hcor : QL.P04.Corollary_1_4b) : type_of% @ReaderLat4B.reading_cor_1_4b :=
  fun c hc c₀ hc₀ => B4.cor14b_B hcor (fun P => P.exists_tests) (QL.Poly.const 0).fp c hc c₀ hc₀
    (B4.advB_ppt_largest c₀)
