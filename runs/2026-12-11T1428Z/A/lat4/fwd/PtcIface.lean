import Readings.Lat4A
import QLStatement.P04.Turing

/-! Stub of writer W4 (run 2026-12-11T1428Z, frozen before the writer starts). Local check only: the writer copies the
statements verbatim into its own module `Fwd4.Ptc` (same names), proves them, ends with `#print axioms` of each.

Reader A's "computed from `n` in polynomial time" (`PolyTimeComputable`: a `POTM` given `encNat n` writes the value's
encoding on its work tape within `P(n)` steps on every path) implies Anthropic's `FP unary` (a polynomial-time
computation from `1^n`), for natural numbers and for rationals in reader A's encodings. -/

namespace Fwd4

open ReaderLat4A

theorem fp_nat_of_ptc (q : ℕ → ℕ) (h : PolyTimeComputable (fun n => encNat (q n))) : QL.FP QL.unary q := by
  sorry

theorem fp_rat_of_ptc (b : ℕ → ℚ) (h : PolyTimeComputable (fun n => encRat (b n))) : QL.FP QL.unary b := by
  sorry

end Fwd4
