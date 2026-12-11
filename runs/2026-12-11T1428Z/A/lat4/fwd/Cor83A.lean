import QL.Close.Short.ToPoly
import QL.Data.Number.Nat

/-! # Corollary 8.3 for reader A (writer W5, run 2026-12-11T1428Z): the frozen numbers in polynomial time

`fp_triple`: from `FP unary q'`, `FP unary m'`, `FP unary b` (writer W4's `fp_nat_of_ptc`/`fp_rat_of_ptc`), the triple
`(max (q' n) 1, m' n, b n)` that Anthropic's `TuringModuli` asks for, by Anthropic's `Poly` combinators. -/

namespace Fwd4

open QL

theorem fp_triple (q m : ℕ → ℕ) (b : ℕ → ℚ) (hq : FP unary q) (hm : FP unary m) (hb : FP unary b) :
    FP unary (fun n => (max (q n) 1, m n, b n)) :=
  ((hq.poly.nat_max (Poly.const 1)).mk (hm.poly.mk hb.poly)).fp

end Fwd4

#print axioms Fwd4.fp_triple
