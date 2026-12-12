import G3.Defs
import Closure.Bridge3Final

/-! # S: reader G's SIVP solutions are frozen SIVP solutions (run 2026-12-12T0428Z). Statement fixed.

Route: reader A's form (`ReaderLat3A.IsSIVPSolution (qaryPerp (colsOf A')) γ`, `lambdaLast` an `sInf` over real
families of the lattice) is equivalent to the frozen `IsSIVP` by run 2026-12-11T1028Z's `Bridge3Final.sivpKernel_A`;
reader G's form (`ReaderLat3G.IsSIVPSolution`: integer vectors, `ZMOD q` kernel condition, and `‖z_i‖ ≤ γ r` for every
`r` that bounds some independent family of the lattice) gives reader A's: the set in `lambdaLast` is nonempty (`z`
itself) and every real family of `qaryPerp` is a family of integer vectors (`le_csInf`, `γ > 0`). -/

namespace G3

open QL QL.Common QL.P03

theorem sivp_G {k N q : ℕ} (hq : 2 ≤ q) (A : Fin k → Fin N → Fin q) (γ : ℝ) (hγ : 1 ≤ γ)
    (z : Fin N → Fin N → ℤ) (h : ReaderLat3G.IsSIVPSolution γ A z) :
    IsSIVP γ (kernelLattice (Matrix.of fun r i => (((A r i : Fin q) : ℕ) : ZMod q))) (zQ z) := by
  sorry

end G3

#print axioms G3.sivp_G
