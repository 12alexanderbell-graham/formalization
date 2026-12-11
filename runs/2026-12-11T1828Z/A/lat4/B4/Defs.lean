import Readings.Lat4B
import Closure.Bridge4Defs
import Rev4.RevDefs2

/-! # A5 paper 4, reader B's Corollary 1.4: shared definitions (run 2026-12-11T1828Z)

Frozen before any writer starts; writers do not change this file.

Reader B's adversaries (`ReaderLat4B.PPTAdversary`) are its own oracle Turing machines (`ReaderLat4B.OracleTM`: two-way
input, work and query tapes over `Sym`, indexed by `ℤ`; `flip` reads a fair coin; `ask` gets one answer from the oracle,
then blanks the query tape) with a clock `a · |w|^e` valid on every word. Their acceptance probability is `pAcc` with
`noOracle` (every query accepted with probability 0, i.e. answered `false`). To turn one into a frozen
`PPTInParameter` adversary (as run 1228Z did for reader A, `Rev4.advA_ppt`), a `TM2` machine has to compute the
accept bit from the view's string and the coins. Defined here:

* `symBits`, `wordBits`, `bitsWord`: reader B's words as bit strings (three bits a symbol) and back;
* `detRunB`, `detAccB`: reader B's machine run along one list of coins (a `flip` reads the next coin, `false` once the
  list is used up), every `ask` answered `false`;
* `simOutB`: the string function the `TM2` machine has to compute (reader A's self-delimited string of the word's
  bits, then the coins; output `true :: QL.bitsOf (accept bit)`, as `Rev4.simOut`);
* `readerStrB`, `StrFPB`, `StrCoinsFPB`: reader B's word of a frozen view (`Bridge4.advB`), as bits, and the two `FP`
  statements a closure needs (as `Rev4.StrFP`, `Rev4.StrCoinsFP`). -/

namespace B4

open ReaderLat4B

/-- Three bits a symbol. -/
def symBits : Sym → List Bool
  | .zero => [false, false, false]
  | .one => [false, false, true]
  | .sep => [false, true, false]
  | .neg => [false, true, true]
  | .blank => [true, false, false]

/-- Decode three bits (codes that are not used decode to `blank`). -/
def sym3 : Bool → Bool → Bool → Sym
  | false, false, false => .zero
  | false, false, true => .one
  | false, true, false => .sep
  | false, true, true => .neg
  | _, _, _ => .blank

def wordBits (w : List Sym) : List Bool := w.flatMap symBits

/-- Decode groups of three bits; an incomplete last group is dropped. -/
def bitsWord : List Bool → List Sym
  | a :: b :: c :: l => sym3 a b c :: bitsWord l
  | _ => []

theorem bitsWord_wordBits (w : List Sym) : bitsWord (wordBits w) = w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [wordBits, symBits, bitsWord, sym3] at ih ⊢ <;> exact ih

theorem wordBits_length (w : List Sym) : (wordBits w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have h : (symBits s).length = 3 := by cases s <;> rfl
    rw [wordBits, List.flatMap_cons, List.length_append, h, ← wordBits, ih, List.length_cons]
    ring

/-- Reader B's machine on word `w`, run for at most `N` steps from `c` along the coin list `r`: a `flip` reads the head
of `r` (`false` when `r` is empty) and continues on its tail; an `ask` gets the answer `false`. The result is the output
if the machine halts within `N` steps (in the sense of `ReaderLat4B.haltsBy`), else `none`. -/
noncomputable def detRunB (M : OracleTM) (w : List Sym) : ℕ → List Bool → Cfg M.Q → Option Bool
  | 0, _, c => match next M w c with
      | .halted b => some b
      | _ => none
  | N + 1, r, c => match next M w c with
      | .halted b => some b
      | .det c' => detRunB M w N r c'
      | .coin g => detRunB M w N r.tail (g (r.headD false))
      | .ask _ g => detRunB M w N r (g false)

/-- The accept bit of the run from the start along the coins `r` (`false` if it does not halt within `N` steps). -/
noncomputable def detAccB (M : OracleTM) (w : List Sym) (N : ℕ) (r : List Bool) : Bool :=
  (detRunB M w N r (initCfg M)).getD false

/-- The string function of the simulation: read reader A's self-delimited string `s` (`Rev4.splitSD`), decode it to a
word `w`, run `M` on `w` along the coins that follow for `a · |w|^e` steps, and write `true` and the accept bit. -/
noncomputable def simOutB (M : OracleTM) (a e : ℕ) (x : List Bool) : List Bool :=
  Rev4.outBits (detAccB M (bitsWord (Rev4.splitSD x).1) (a * (bitsWord (Rev4.splitSD x).1).length ^ e)
    (Rev4.splitSD x).2)

/-- Reader B's word of a frozen view (as `Bridge4.advB` hands it to the acceptance function), as bits. -/
def readerStrB {k : ℕ → ℕ} {n : ℕ} (v : Rev4.View k n) : List Bool :=
  wordBits (encRegev n (k n) (QL.P04.sampleCount (k n) n) (k n * n) (fun i j => (v.1.1 i j).val)
    (fun i => (v.1.2 i).val) (fun j => (v.2.1 j).val) (v.2.2).val)

/-- From Anthropic's string of `1^n` and the view, reader B's word of the view as bits. -/
def StrFPB (k : ℕ → ℕ) : Prop :=
  QL.FP (fun p : (Σ n, Rev4.View k n) => (QL.unary p.1, p.2)) fun p => readerStrB p.2

/-- The same, with a list of coins carried along. -/
def StrCoinsFPB (k : ℕ → ℕ) : Prop :=
  QL.FP (fun p : (Σ n, Rev4.View k n) × List Bool => ((QL.unary p.1.1, p.1.2), p.2)) fun p =>
    (readerStrB p.1.2, p.2)

end B4
