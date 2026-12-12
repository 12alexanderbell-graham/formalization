import G3.Defs
import QL.Close.Short.FP
import QL.Close.Short.ToPoly
import QL.Data.Basic.Loop
import QL.Data.Basic.List
import QL.Data.Basic.Unary
import QL.Data.Basic.Enc
import QL.Data.Index.List
import QL.Data.Index.Fun
import QL.Data.Number.Nat
import QL.Data.Number.Int
import QL.Data.Number.Rat
import QL.Data.Number.Fin
import QL.Data.Number.Binary
import QL.Data.Ring.ZMod
import QL.Num.Bits.Basic

/-! # P: reader G's input word, parsed into the frozen decoder's input (run 2026-12-12T0428Z). Statement fixed.

Reader G's word (`ReaderLat3G.encInput`): `encNat k`, `encNat N`, `encNat q`, the entries `A r i` (row `r < k` outer,
column `i < N` inner) by `encNat`, the `b_i` by `encRat` (`encInt num`, then `encNat den`), the `z_i` entries by
`encInt` (`i` outer). `encNat n` writes each binary digit of `n` (little endian) as two bits (`1 ↦ 0,1`, `0 ↦ 0,0`),
then the separator `1,0`; `encInt` puts a sign symbol (`0,1` negative, `0,0` otherwise) before `encNat |z|`.
The parser builds the frozen decoder's input with `P = |w|` digits: the residue of `b_i` is `⌊b_i 2^P⌋`, which for
`b_i = num/den ≥ 0` is `num · 2^P / den` (natural division). Dimensions are clamped on other words as needed
(model: run 2026-12-11T2228Z's `F3.r1_parse`). -/

namespace G3

open QL QL.Common QL.P03

theorem fp_readerG (secret : C3.SecretFn) (hsec : C3.SecretFP secret) :
    ∃ F : List Bool → List Bool, FP (fun s : List Bool => s) F ∧
      ∀ (k N q : ℕ) (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ) (z : Fin N → Fin N → ℤ),
        1 ≤ k → 1 ≤ N → 2 ≤ q → (∀ i, 0 ≤ b i) →
        F (ReaderLat3G.encInput k N q A b z) =
          encSecretZ (secret (samplesG (ReaderLat3G.encInput k N q A b z).length A b, zQ z)) := by
  sorry

end G3

#print axioms G3.fp_readerG
