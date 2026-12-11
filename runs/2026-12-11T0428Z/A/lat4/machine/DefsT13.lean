import QLStatement.P04.Turing

/-!
# A5 paper 4: the statement of Anthropic's `easy_turing c false` (Theorem 1.3 on oracle Turing machines), verbatim
(`proof/QL/Consistency/Turing/Papers.lean:145`), elaborated in the same namespace and `open`s (run 2026-12-11T0428Z).
-/

namespace QL

open Common Real
open Euclid (successiveMinimum dual flatness minNormalizedDet)

namespace P04.End

/-- The statement of `easy_turing c false`, verbatim. -/
def EasyTuringStmt (c : ℝ) : Prop :=
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (C : ℕ), ∀ x : Numbers, x.Basic → x.Bounded c →
      x.TuringDecides M (x.n ^ x.k) C (fun L d => minNormalizedDet L ≤ d)
        (fun L d => C * x.factor (lnLead false x.n + √(x.k * log x.n)) * d < minNormalizedDet L) (2 / 3) (2 / 3)

end P04.End

end QL
