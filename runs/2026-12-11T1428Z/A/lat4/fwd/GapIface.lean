import Machine4.DefsC

/-! Stub of writer W2 (run 2026-12-11T1428Z, frozen before the writer starts). Local check only: the writer copies the
statement verbatim into its own module `Fwd4.Gap` (same name `Fwd4.inputGap'`), proves it, and ends with an
`example : <type> := inputGap'`-style check and `#print axioms`.

The input translator for Corollary 1.4: reader A's GapSVP input `gapInput B d = encNat n ++ encBasis B ++ encRat d`
(basis as ROWS) into Anthropic's string of `(Bᵀ, d) : RatMatrix n n × ℚ` (basis as COLUMNS), by a `Machine4.Spec`
stack machine that halts on every input string in polynomial time. The model is run 0428Z's `Machine4.inputXd'`
(`runs/2026-12-11T0428Z/A/lat4/machine/InputXd*.lean`), which does the same for `thmInput` and the 6-tuple of numbers
in front. -/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

theorem inputGap' : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (g : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ g a d ∧
      ∀ (n : ℕ) (B : Fin n → Fin n → ℚ) (d0 : ℚ),
        g (gapInput B d0) = QL.bitsOf ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d0) := by
  sorry

end Fwd4
