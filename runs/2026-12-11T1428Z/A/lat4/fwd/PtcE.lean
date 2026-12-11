import Rev4.StrFP
import QL.Consistency.Turing.Basic

/-! W4 (run 2026-12-11T1428Z), part E: from `1^n`, reader A's `encNat n` and a clock of `(n + 2)^c` bits, by
Anthropic's `Poly` combinators. -/

namespace Fwd4.PtcE

open QL

theorem fp_clock (c : ℕ) :
    FP unary (fun n => (ReaderLat4A.encNat n, List.replicate ((n + 2) ^ c) true)) := by
  have input := Poly.given (x := fun n : ℕ => unary n)
  have hn : PolyU (Ctx.given (fun n : ℕ => unary n)) fun n => n := .of_unary input
  have hc : PolyU _ fun n => (n + 2) ^ c := Poly.un_pow (Poly.un_add hn (Poly.un_const 2)) c
  exact ((Rev4.StrFPProof.poly_encNat hn.toPoly).mk (Poly.list_replicate hc (QL.Poly.const true))).fp

end Fwd4.PtcE
