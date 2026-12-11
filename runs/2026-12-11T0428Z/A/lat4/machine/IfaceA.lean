import Machine4.Model
import QLStatement.Base.Model.Turing

/-!
# A5 paper 4, machine closures: Anthropic's oracle Turing machine as a `ZTM` (stub, run 2026-12-11T0428Z)

Frozen before the writer starts. Writer A copies the statement verbatim into its own module (same name, namespace
`Machine4`) and proves it; helper definitions and lemmas are free.

`stageA`: for every Anthropic `OracleTuring k Q` (finite `Q`) there is a `ZTM` over a finite alphabet that, on the
input string `xs` (Anthropic's input string itself, on the ZTM's input tape), accepts with exactly the probability
that Anthropic's machine, with `τ` coins drawn up front and the oracle `Kof O`, outputs the string of `true`, rejects
at least as often as it outputs the string of `false`, and halts within `a (τ + |xs| + 1)²` steps on every path,
whenever Anthropic's machine halts within `τ` steps on every coin string and every answer of at most 3 bits.

`Kof O`: the string oracle whose answer to any string `s` (whatever the history) is the string of `true` with
probability `O.prob s` and the string of `false` otherwise. The ZTM puts Anthropic's query string itself on its query
tape (no translation here; the translation to reader A's encoding is a later, separate step).
-/

noncomputable section

namespace Machine4

open ReaderLat4A

/-- A real number clamped into `[0, 1]`. -/
def clampP (x : ℝ) : NNReal := min (Real.toNNReal x) 1

theorem clampP_le_one (x : ℝ) : clampP x ≤ 1 := min_le_right _ _

/-- Anthropic's string oracle from a stateless oracle on strings. -/
def Kof (O : StatelessOracle) : QL.StringOracle :=
  fun _ s => (PMF.bernoulli (clampP (O.prob s)) (clampP_le_one _)).map fun b => QL.bitsOf b

/-- Writer A. -/
theorem stageA {k : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring k Q) :
    ∃ (Γ : Type) (_ : Fintype Γ) (M' : ZTM Γ) (a : ℕ), ∀ (xs : List Bool) (τ : ℕ),
      ¬ (M.party τ xs).CanReturn (fun _ (s : List Bool) => s.length ≤ QL.OracleTuring.testBits) none →
      (∀ O : StatelessOracle,
        M'.outProb O xs true = (((M.law τ xs (Kof O)).map (·.1)) (some (QL.bitsOf true))).toReal ∧
        (((M.law τ xs (Kof O)).map (·.1)) (some (QL.bitsOf false))).toReal ≤ M'.outProb O xs false) ∧
      M'.haltsWithin xs (a * (τ + xs.length + 1) ^ 2) M'.initCfg := by
  sorry

end Machine4
