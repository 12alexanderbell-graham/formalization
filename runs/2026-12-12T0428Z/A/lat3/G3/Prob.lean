import G3.Defs

/-! # Q: reader G's failure probability in reader A's sum form (run 2026-12-12T0428Z). Statement fixed.

Reader G's `failProb` sums over the matrix `A` (uniform), over `z ∼ κ A`, and takes the product-Gaussian measure of the
set of error vectors on which `f` misses. Run 2026-12-11T1028Z's `Bridge3.failA` (reader A's form) sums over the
columns `a`, over the truncated integers `j : Fin N → Fin (2^d)` with the product of the one-dimensional measures
`ReaderLat3A.nu1 α {e | ⌊fract (innerModQ (a i) s + e) 2^d⌋₊ = j i}`, then over `z`. Here they are equal for `α > 0`:
`ReaderLat3G.nu α = ReaderLat3A.nu1 α` (both are the density `α⁻¹ exp(-π x²/α²)`), `bVal d A s e i = j_i / 2^d`
(`fract` of `(Σ a s)/q + e` equals `fract` of `((Σ a s) mod q)/q + e`), and the set of error vectors splits into the
boxes `{e | ∀ i, ⌊…⌋₊ = j i}` (`Measure.pi_pi`). -/

namespace G3

open QL QL.Common QL.P03 MeasureTheory

theorem failProb_eq {k N q : ℕ} (hq : 2 ≤ q) (d : ℕ) (α : ℝ) (hα : 0 < α) (s : Fin k → Fin q)
    (κ : (Fin k → Fin N → Fin q) → PMF (Fin N → Fin N → ℤ)) (f : List Bool → List Bool) :
    ReaderLat3G.failProb d α s κ f =
      Bridge3.failA k N q d α s (fun a => κ (rowsG a)) (fun a j z =>
        if f (ReaderLat3G.encInput k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z) = ReaderLat3G.encSecret s
        then 0 else 1) := by
  sorry

end G3

#print axioms G3.failProb_eq
