import C3.Defs
import Readings.Lat3G
import PaperDetails.P03

/-! # A5 paper 3, Theorem C for blind reader G: shared definitions (run 2026-12-12T0428Z)

Fixed before any writer starts; writers do not change this file. Reader G (`runs/2026-12-11T2228Z/A/lat3/readerG/`,
namespace `ReaderLat3G`) gives the algorithm the truncated `b_i` as rationals in lowest terms, so the number `d` of
digits is not in its input. The closure goes through Anthropic's frozen `QL.P03.Theorem_C_detailed`, whose decoder is
the named inversion algorithm `M.inversion`; it reads the samples only through `x.1` and `fracVec x.2` (the `b_i` as
rationals), so it may be run at any number `P` of digits for which the `b_i` are exact. The closure runs it at
`P = |w|`, the length of reader G's input word. -/

namespace G3

open QL QL.Common QL.P03

/-- Reader G's matrix `A ∈ Z_q^{k×N}` (`A r i`, row `r < k`, column `i < N`) from its columns `a i r`. -/
def rowsG {k N q : ℕ} (a : Fin N → Fin k → Fin q) : Fin k → Fin N → Fin q := fun r i => a i r

/-- The frozen samples handed to the frozen decoder: the rows `a_i` (columns of reader G's `A`), and each `b_i` written
with `P` binary digits, `⌊b_i 2^P⌋` modulo `2^P`. -/
def samplesG {k N q : ℕ} (P : ℕ) (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ) :
    Samples (ZMod q) (ZMod (2 ^ P)) N k :=
  (Matrix.of fun i r => (((A r i : Fin q) : ℕ) : ZMod q), fun i => ((⌊b i * 2 ^ P⌋.toNat : ℕ) : ZMod (2 ^ P)))

/-- Reader G's integer vectors `z_i` as the frozen rational vectors. -/
def zQ {N : ℕ} (z : Fin N → Fin N → ℤ) : Fin N → RatVector N := fun i l => (z i l : ℚ)

/-- Reader G's output code of a frozen secret `s ∈ ℤ_q^k`: `encNat` of each representative (as `encSecret`). -/
def encSecretZ {k q : ℕ} (s : Fin k → ZMod q) : List Bool :=
  (List.finRange k).flatMap fun j => ReaderLat3G.encNat (s j).val

end G3
