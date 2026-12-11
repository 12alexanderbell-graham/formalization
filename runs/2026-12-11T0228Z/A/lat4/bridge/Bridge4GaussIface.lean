import Closure.Bridge4Defs

/-! Stub (development only): the rounded Gaussian error law of the frozen LWE, modulo `q`, against the readers'
weights. Proved in `Bridge4.Gauss` with the same statements. -/

open QL QL.Common

namespace Bridge4

theorem gauss_A (q : ℕ) [NeZero q] (s : ℝ) (hs : 0 < s) (t : ZMod q) :
    (((floorLaw s (1 / 2)).map fun z : ℤ => (z : ZMod q)) t).toReal = ReaderLat4A.roundedGaussMod q s t.val := by
  sorry

theorem gauss_B (q : ℕ) [NeZero q] (s : ℝ) (hs : 0 < s) (t : ZMod q) :
    (((floorLaw s (1 / 2)).map fun z : ℤ => (z : ZMod q)) t).toReal = ReaderLat4B.errWeight q s t.val := by
  sorry

end Bridge4
