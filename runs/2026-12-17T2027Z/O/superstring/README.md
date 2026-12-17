# O51 (shortest common superstring), reader C: closed from OpenAI's frozen statement (run 2026-12-17T2027Z)

**Result.** `SuperstringC.closure_C_reading_superstring : type_of% @ReaderC.reading_superstring`, from the frozen
`OAI.Superstring.main`, no named facts, compiled at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b, clone 3344da5).
O51's blocker (filed 2026-11-27: "composition of polynomial-time TM2 machines, absent from Mathlib") had been fixed
generally on 2026-12-04 and the row was never re-tried; reader C's translators and glue took about 30 minutes, 531 lines.

`#print axioms`: `[propext, sorryAx, Classical.choice, Quot.sound]` for the closure; `transIn`, `transOut`: the
standard three only. `SorryWalk.lean`: the only `sorry` source reachable from the closure is `OAI.Superstring.main`
(the frozen challenge, replaced by OpenAI's proof in the replay); planted control `ctlSorry` found.

## How

Reader C codes a symbol label `n ∈ ℕ` as `encNat n` (`1^L 0 bits(n)`, `L = |bits n|`), a string as `true` before
each symbol, a family with `false` after each string; OpenAI codes symbols as bit lists with prefix markers. Symbol
map `n ↦ Nat.bits n`, decoder `valOf` (little-endian value; `valOf (Nat.bits n) = n`, and `Nat.bits (valOf s)` is
`s` without trailing `false`s, `bits_valOf`).

| file | module | content |
|---|---|---|
| `GlueC.lean` | `Closure.SuperstringGlueC` | `closure_C_of_trans`: frozen machine composed with two translators (`TM2Compose.Poly'.compPoly`), superstrings and `OPT` transferred (`superstring_transfer`, `opt_le`) |
| `TransInC.lean` | `Closure.SuperstringTransInC` | `transIn`: reader C's input code → `encodeInstance`, a one-counter transducer (`StackMachines.counterTransducer`, 3 states) |
| `TransOutC.lean` | `Closure.SuperstringTransOutC` | `transOut`: `encodeWord` → reader C's `encSyms`, a five-stack machine (`StackMachine.Spec`, 7 states) that buffers each symbol to write its length first; `computableEnc` (`StackMachine.computable` for inputs of the form `ea a`) |
| `CloseC.lean` | `Closure.SuperstringCloseC` | `closure_C_reading_superstring` |
| `SorryWalk.lean` | (check file) | sorry sources with a planted control |

Manifest line O-superstring now carries the readings, the 2026-12-04 TM2 tools and these four modules.

## Left

Readers A (`EncSym`: three-letter alphabet) and B (Mathlib's `Γ'`) state the machine's input alphabet as other
than `Bool`; the tools are over `Bool`. Each needs a first stage with that input alphabet (a TM2 machine whose
input stack holds `EncSym`/`Γ'` and writes a `Bool` code), then the same route. Not started.
