import F3.Defs

/-! # R1: reader F's input word, parsed into the frozen decoder's input (run 2026-12-11T2228Z). Statement fixed. -/

namespace F3

open QL QL.Common QL.P03

theorem fp_readerF (secret : C3.SecretFn) (hsec : C3.SecretFP secret) :
    ∃ F : List Bool → List Bool, FP (fun s : List Bool => s) F ∧
      ∀ (N k q t : ℕ) (A : Matrix (Fin k) (Fin N) (ZMod q)) (j : Fin N → ℕ) (z : Fin N → Fin N → ℤ),
        1 ≤ k → 1 ≤ N → 2 ≤ q → (∀ i, j i < 2 ^ t) →
        F (ReaderLat3F.inputWord A (fun i => digitsOf t (j i)) z) =
          ReaderLat3F.encSecret (secret (samplesF t A j, fun i l => (z i l : ℚ))) := by
  sorry

end F3
