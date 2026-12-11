import Rev4.RevDefs
import Rev4.StackMachine

/-! # A5 paper 4, reverse direction for reader A: the two theorems the writers prove (stubs, run 2026-12-11T1228Z)

`coin_law`: a reader-A machine that halts within `N` steps on every path accepts (with `noOracle`) with the
probability that the run along `L ≥ N` fair coins accepts: as laws on `Bool`, `Bridge4.advA`'s Bernoulli law is the
image of `L` fair coins.
`sim`: a reader-A machine that halts within `P(|x|)` steps on every input and every path is simulated, along the coins
that follow its input, by a polynomial-time `TM2` machine (`StackMachine.computable`). -/

namespace Rev4

open ReaderLat4A

theorem coin_law (M : POTM) (x : List Bool) (N L : ℕ) (hN : haltsWithin M x N (initCfg M)) (hL : N ≤ L) :
    PMF.bernoulli (Bridge4.clampP (outProb M noOracle x true)) (Bridge4.clampP_le_one _) =
      (QL.Cryptography.coins L).map (detAcc M x N) := by
  sorry

theorem sim (M : POTM) (P : Polynomial ℕ) (hP : ∀ x, haltsWithin M x (P.eval x.length) (initCfg M)) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (simOut M P)) := by
  sorry

end Rev4
