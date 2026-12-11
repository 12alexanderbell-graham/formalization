import Readings.Lat4A
import Closure.Bridge4Defs

/-! # A5 paper 4, reverse direction for reader A: shared definitions (run 2026-12-11T1228Z, auditor)

Corollary 1.4 (a), (b) of the frozen statement (`QL.P04.EncryptionFromGapSVP`) quantify over adversaries that are
`Cryptography.PPTInParameter` (Anthropic's word machine reading a random tape); reader A quantifies over its own
probabilistic oracle Turing machines (`ReaderLat4A.POTM`, `PolyTime`). A closure has to turn a reader-A adversary
into a frozen one. Anthropic's kernel-checked `QL.ppt_iff_turing` reduces `PPT` to Mathlib's `TM2` machines computing
the output from the input and the random tape, and `Bridge4.advA` (run 2026-12-11T0228Z) is the frozen adversary
whose acceptance probability is a reader's acceptance function. What is left, defined here:

* `detRun`: reader A's machine run along one list of coins (a `flip` reads the next coin, `false` once the list is
  used up), every query answered `false` (the oracle `noOracle` rejects every query with probability one);
* `splitSD`, `outBits`, `simOut`: the string function a `TM2` machine has to compute: the input is reader A's
  self-delimited string of `x` followed by the coins; the output is `true` followed by Anthropic's string of the
  accept bit (`true :: QL.bitsOf b`). -/

namespace Rev4

open ReaderLat4A

/-- The output of a halting state. -/
def haltOut : Kind → Option Bool
  | .accept => some true
  | .reject => some false
  | _ => none

/-- Reader A's machine on input `x`, run for at most `N` steps from `c` along the coin list `r`: a `flip` reads the
head of `r` (`false` when `r` is empty) and continues on its tail; a `query` gets the answer `false`. The result is the
output if the machine halts within `N` steps, else `none`. -/
def detRun (M : POTM) (x : List Bool) : ℕ → List Bool → Cfg M → Option Bool
  | 0, _, c => haltOut (M.kind c.q)
  | N + 1, r, c =>
    match M.kind c.q with
    | .accept => some true
    | .reject => some false
    | .compute => detRun M x N r (stepCompute M x c)
    | .flip => detRun M x N r.tail { c with q := M.onFlip c.q (r.headD false) }
    | .query => detRun M x N r { c with q := M.onAnswer c.q false }

/-- The accept bit of the run from the start along the coins `r` (`false` if it does not halt within `N` steps). -/
def detAcc (M : POTM) (x : List Bool) (N : ℕ) (r : List Bool) : Bool := (detRun M x N r (initCfg M)).getD false

/-- Reads reader A's self-delimited string (`selfDelim`): pairs `true, b` give the bits, `false, false` ends it; the
rest of the input is returned as the second component. A malformed input ends the string with nothing left over. -/
def splitSD : List Bool → List Bool × List Bool
  | true :: b :: w => ((b :: (splitSD w).1), (splitSD w).2)
  | false :: false :: w => ([], w)
  | _ => ([], [])

/-- `true` followed by Anthropic's string of a bit (`bitsOf false = [false]`, `bitsOf true = [true, false, false]`). -/
def outBits (b : Bool) : List Bool := if b then [true, true, false, false] else [true, false]

/-- The string function of the simulation: run `M` on the self-delimited `x` along the coins that follow it, for
`P(|x|)` steps, and write the accept bit. -/
def simOut (M : POTM) (P : Polynomial ℕ) (w : List Bool) : List Bool :=
  outBits (detAcc M (splitSD w).1 (P.eval (splitSD w).1.length) (splitSD w).2)

lemma outBits_eq (b : Bool) : outBits b = true :: QL.bitsOf b := by cases b <;> rfl

lemma splitSD_selfDelim (x r : List Bool) : splitSD (selfDelim x ++ r) = (x, r) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [selfDelim, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at ih ⊢
    simp only [splitSD, ih]

end Rev4
