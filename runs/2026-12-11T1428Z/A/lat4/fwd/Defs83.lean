import QLStatement.P04.Turing

/-!
# A5 paper 4, Corollary 8.3 forward direction: the statement of Anthropic's `moduli_turing` (run 2026-12-11T1428Z)

`QL.P04.End.Fwd4ModuliTuring` is the type of Anthropic's public theorem `QL.P04.End.moduli_turing`
(`proof/QL/Consistency/Turing/Papers.lean:212` at 6bb031d), Corollary 8.3 on probabilistic oracle Turing machines,
copied verbatim with the file's namespace and opens. Our modules take it as a hypothesis; the closure module supplies
`fun c' hc h₀ => moduli_turing c' hc h₀`, which checks the copy.
-/

public section

namespace QL

open Common Real
open Euclid (successiveMinimum dual flatness minNormalizedDet)

namespace P04.End

/-- The type of `QL.P04.End.moduli_turing`, verbatim. -/
def Fwd4ModuliTuring : Prop :=
  ∀ {c : ℝ} (c' : ℝ) {c₀ : ℕ} (_hc : 0 < c) (_h₀ : 1 ≤ c₀),
    ∃ (C : ℝ) (n₀ : ℕ), TuringModuli c c' c₀ n₀ fun n => C * n * log n ^ (3 / 2 + (1 + c) / c₀ : ℝ)

end P04.End

end QL
