import C3.Defs
import Readings.Lat3F

/-! # A5 paper 3, Theorem C for blind reader F: shared definitions (run 2026-12-11T2228Z)

Fixed before any writer starts; writers do not change this file. Reader F (`runs/2026-12-11T2228Z/A/lat3/readerF/`,
namespace `ReaderLat3F`) writes each truncated `b_i` as exactly `t` binary digits, so its input is at least as long as
the frozen decoder's (`Enc (ZMod (2 ^ t))` writes the modulus), the gap that stopped readers A and B. -/

namespace F3

open QL QL.Common QL.P03

/-- The `t` binary digits of `j`, most significant first (reader F's `truncDigits` on `j / 2^t`). -/
def digitsOf (t j : ℕ) : List Bool := List.ofFn fun l : Fin t => Nat.testBit j (t - 1 - (l : ℕ))

/-- The columns `a_i` of reader F's matrix `A ∈ Z_q^{k×N}`. -/
def colsF {N k q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) : Fin N → Fin k → ZMod q := fun i r => A r i

/-- Reader F's data as frozen samples: the rows `a_i` (columns of `A`) and the truncated `b_i` as `j_i ∈ ZMod (2^t)`. -/
def samplesF {N k q : ℕ} (t : ℕ) (A : Matrix (Fin k) (Fin N) (ZMod q)) (j : Fin N → ℕ) :
    Samples (ZMod q) (ZMod (2 ^ t)) N k :=
  (Matrix.of fun i r => A r i, fun i => (j i : ZMod (2 ^ t)))

end F3
