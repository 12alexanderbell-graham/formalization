import Machine4.DefsA

/-! Stub of writer A (frozen at ee7433ea; the definitions moved to `DefsA.lean` unchanged). Local check only. -/

noncomputable section

namespace Machine4

open ReaderLat4A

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
