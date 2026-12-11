import Machine4.Model

/-! Stub of writer W1 (run 2026-12-11T1428Z, frozen before the writer starts). Local check only: the writer copies
the statement verbatim into its own module `Fwd4.Clock` (same name `Fwd4.ntm_clock`), proves it, and ends with
`example : <type> := ntm_clock`-style check and `#print axioms`.

A clock for `Machine4.NTM`: reader A's `PolyTime` asks for halting on EVERY input string, but Anthropic's frozen
algorithm halts in polynomial time only on well-formed instances (independent basis, `d > 0`). The clocked machine
halts on every input within a polynomial of `|x|`, and has the same output law as `M` on every input on which `M`
itself halts within `A (|x| + 1)^D` steps on every path. -/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

theorem ntm_clock {Γ : Type} [Fintype Γ] (M : NTM Γ) (A D : ℕ) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : NTM Γ') (b e : ℕ), ∀ x : List Bool,
      M'.haltsWithin x (b * (x.length + 1) ^ e) M'.initCfg ∧
      (M.haltsWithin x (A * (x.length + 1) ^ D) M.initCfg →
        ∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb O x out) := by
  sorry

end Fwd4
