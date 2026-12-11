import QLStatement.P04.Turing
import Readings.Lat4A

/-!
# A5 paper 4: reader A's Theorem 1.2 from Anthropic's `main_turing` (stub, run 2026-12-11T0428Z)

`MainTuringStmt c` is the type of `QL.P04.End.main_turing c false` (proof/QL/Consistency/Turing/Papers.lean:131),
copied verbatim and elaborated in the same namespace and `open`s, so that the closure module can later apply it to
Anthropic's kernel-checked theorem (`fun c => main_turing c false`; that module is built only by the replay).
Writer T (glue) proves `thm12A_of_main`.
-/

namespace QL

open Common Real
open Euclid (successiveMinimum dual flatness minNormalizedDet)

namespace P04.End

/-- The statement of `main_turing c false`, verbatim. -/
def MainTuringStmt (c : ℝ) : Prop :=
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (C : ℕ), ∀ x : Numbers, x.Basic → x.Bounded c →
      x.TuringDecides M (x.n * log x.n ^ x.k) C (fun L d => successiveMinimum L 1 ≤ d)
        (fun L d => C * √x.n * x.factor (lnLead false x.n + √(x.k * log (log x.n))) * d < successiveMinimum L 1)
        (2 / 3) (2 / 3)

end P04.End

end QL

