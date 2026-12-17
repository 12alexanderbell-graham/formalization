# O51 (shortest common superstring), readers A and B: closed from OpenAI's frozen statement (run 2026-12-17T2227Z)

**Result.** `SuperstringAB.A.closure_A_reading : type_of% @ReaderA.readingSuperstring` and
`SuperstringAB.B.closure_B_reading : type_of% @ReaderB.reading_superstring`, from the frozen `OAI.Superstring.main`,
compiled at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b, clone 3344da5; `compile_closure.sh` with `PIN`, exit 0).
`#print axioms`: `[propext, sorryAx, Classical.choice, Quot.sound]`; `SorryWalkAB.lean`: the only `sorry` source
reachable from either closure is `OAI.Superstring.main` (planted control `ctlSorry` found). With run 2026-12-17T2027Z's
reader C closure, all three blind readings of O51's Theorem 1.1 are now derivable from OpenAI's frozen statement
(local; the replay decides).

## The blocker and the general fix

Run 2026-12-17T2027Z left A and B open: their machines read and write `EncSym` (A) and Mathlib's `Γ'` (B), and every
TM2 tool of 2026-12-04 has `Bool` stacks, while `TM2ComputableInPolyTime` needs `tm.Γ tm.k₀ ≃` the reader's alphabet.
General tool `runs/2026-12-17T2227Z/tm2/AlphaTransducer.lean` (standard axioms):

* `StackMachineD`: run 2026-12-04T0228Z's pure-step stack machines with a dependent alphabet `Γ : K → Type` per stack
  (finite, decidable); the branch on a popped symbol is a decision chain over the finite symbol set; one TM2 step per
  machine step;
* `LetterTransducer.machine`: any finite-state transducer `α → List β` (finite `α`, `β`) as
  `TM2ComputableInPolyTime id id (runT δ fin q₀)`, linear time;
* `TM2Reencode.reencode`: a machine for `g` on codes with `g (ea a) = eb (f a)` is a machine for `f` under `ea`, `eb`.

## How (`CloseAB.lean`, module `Closure.SuperstringAB`)

Symbol maps: A `a ↦ encodeNat a`, B `n ↦ encodeNat (n + 1)` (OpenAI's symbols are bit lists). Decoders: A
`decodeNat (canonAux false s)`, B `decodeNat (canonAux true s) - 1`, where `canonAux` appends a `true` after a final
`false` (B: also to the empty list), so a two-state streaming transducer can write the reader's code of the decoded
symbol, and `canonAux` is the identity on symbol codes (`canonAux_encodePosNum`). Each reader: input translator
(4 states), frozen machine, output translator (5-6 states), composed by `TM2Compose.Poly'.compPoly`; superstrings and
the optimum transfer through any symbol map with a left inverse (`superstring_transfer`, `opt_le_of`).
