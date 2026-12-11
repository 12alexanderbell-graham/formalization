import Readings.Lat4A
import Rev4.Tau

/-!
# A5 paper 4, Corollary 8.3 for reader A: shared definitions (run 2026-12-11T1628Z, auditor)

Reader A's Corollary 8.3 (`ReaderLat4A.reading_cor_8_3`) asks for the parameters `q'`, `m'`, `β²` to be computed from
`n` in polynomial time by a reader-A machine (`PolyTimeComputable`: on input `encNat n` the machine writes the value on
its work tape within `P(n)` steps on every path). Anthropic's kernel-checked `QL.P04.End.moduli_turing` asks for them
to be `QL.FP QL.unary`. Anthropic's `QL.fp_iff_turing` reduces `FP` to a Mathlib `TM2` machine that writes
`true :: bitsOf (value)` from `bitsOf (input)`. This file defines the string function such a machine computes from a
reader-A machine:
* `detCfg`: reader A's machine run for at most `N` steps along the coins `false, false, …`, every query answered
  `false` (any path will do: `outputsWithin` makes the output the same on every path);
* `runOut M P w`: with `n` the number of `true`s in `w` (Anthropic's string of `unary n` has exactly `n`), run `M` on
  `encNat n` for `P(n)` steps and write `true` followed by Anthropic's prefix code (`Rev4.TauM.code`) of the bit string
  on the work tape (`tapeContent`).
-/

namespace Cor83

open ReaderLat4A

/-- Reader A's machine from `c`, for at most `N` steps, along the coins `false`, every query answered `false`; it
stops at a halting state. -/
def detCfg (M : POTM) (x : List Bool) : ℕ → Cfg M → Cfg M
  | 0, c => c
  | N + 1, c =>
    match M.kind c.q with
    | .accept => c
    | .reject => c
    | .compute => detCfg M x N (stepCompute M x c)
    | .flip => detCfg M x N { c with q := M.onFlip c.q false }
    | .query => detCfg M x N { c with q := M.onAnswer c.q false }

/-- The string function of the simulation: `n` = number of `true`s of `w`; run `M` on `encNat n` for `P(n)` steps
(`detCfg`) and write `true` followed by Anthropic's prefix code of the work tape's bit string. -/
def runOut (M : POTM) (P : Polynomial ℕ) (w : List Bool) : List Bool :=
  true :: Rev4.TauM.code
    (tapeContent (detCfg M (encNat (w.count true)) (P.eval (w.count true)) (initCfg M)).work)

end Cor83
