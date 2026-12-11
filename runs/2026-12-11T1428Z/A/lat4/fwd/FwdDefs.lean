import QLStatement.P04.Turing
import PaperDefs.P04
import QLStatement.Base.Tie.Run.NonAdaptive

/-!
# A5 paper 4, Corollary 1.4 forward direction: the statement of Anthropic's `exists_tests` (run 2026-12-11T1428Z)

`QL.Fwd4ExistsTests` is the type of Anthropic's public theorem `QL.Common.PolyOracleProgram.exists_tests`
(`proof/QL/Consistency/Turing/Oracle.lean:786` at 6bb031d), copied verbatim with its section variables and the
file's namespace and opens. Our modules take it as a hypothesis; the closure module (built by the replay, which
builds Anthropic's `QL.Consistency.Turing.Oracle`) supplies `exists_tests` itself, which checks that the copy
elaborates to the same type.
-/

public section

namespace QL

open Common Cryptography Crypto
open scoped ENNReal

/-- The type of `QL.Common.PolyOracleProgram.exists_tests`, verbatim. -/
def Fwd4ExistsTests : Prop :=
  ∀ {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (P : PolyOracleProgram) {u : ι → ℕ} {x : ∀ i, α i}
    (_told : FP x u),
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (c : ℕ), ∀ i,
      (∀ {I γ : Type} [Enc I] [Enc γ] (𝒪 : RandomFunction I fun _ => Bool) (Φ : PMF (Option γ) → Prop),
        P.Runs (u i) (x i) 𝒪.spec ⊤ ⊤ Φ → M.Tests c (u i) (x i) 𝒪 Φ) ∧
      (P.Halts (u i) (x i) → P.NonAdaptive (u i) (x i) →
        ∀ τ : ℕ, (u i + bitSize (x i) + 2 : ℝ) ^ c ≤ τ → M.NonAdaptive τ (bitsOf (x i)) OracleTuring.testBits) ∧
      (P.Halts (u i) (x i) → ∀ τ : ℕ, (u i + bitSize (x i) + 2 : ℝ) ^ c ≤ τ →
        ¬(M.party τ (bitsOf (x i))).CanReturn (fun _ (a : BitSequence) => a.length ≤ OracleTuring.testBits) none)

end QL
