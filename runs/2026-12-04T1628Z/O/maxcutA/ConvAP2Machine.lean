import Closure.MaxCutBConvMachine

/-!
# O155 reader A, pass 2 of the edge-list converter: tokens to reader A's edge list (the machine)

Input (valid case, `MaxCutAP1.p1Out G`): `encB n.bits` (the frame of `n`), then per row `i` a marker `false` and one
token `[true, adj i j]` per `j ≥ i`, then a final `false` when `n > 0`. Output (valid case):
`ReaderA.encSGraph (toS G) = encNat n ++ encList (fun e => encNat e.1 ++ encNat e.2) (edgesOf G)`.

Stacks (`Fin 9`): 0 input, 1 `B` (the bits of `n`: fuel source), 2 `Bt` (`B` while it is being copied), 3 `F` (fuel),
4 `I` (row counter), 5 `J` (column counter), 6 `T` (temporary), 7 `O` (output, reversed), 8 output.
Counters are exact LSB-first binary (`Nat.bits`), least significant bit on top.

**Why fuel.** An edge costs `O(log n)` output symbols, so no potential linear in the input bounds the time.
After **every** symbol popped from the input the machine refills the fuel stack: it moves `B` to `Bt` pushing three
fuel symbols per bit, then moves `Bt` back (`r1`, `r2`). Every loop that walks a counter pops one fuel symbol per
step (`…F` states; empty fuel aborts to the drain). So on every word the work between two input symbols is linear in
`|B|`, paid for by a potential quadratic in the input (`|in| · (|in| + |B| + |Bt|)`), and counters cannot grow
without fuel. On a valid input `|B| = |n.bits|` and the counters stay `≤ n`, so the fuel (three per bit per input
symbol, at least two input symbols per token) always suffices and the machine never aborts.

Phases: header `h`/`hb` (copy the frame of `n` to the output and its bits to `B`); `rk` between tokens; `mk` after a
`false` (row marker, or the terminator when the input ends); row start `rs` (increment `I` unless first row, clear `J`,
copy `I` to `J`); `dx` skips the diagonal token's bit; `tx` reads a token's bit; `ed` emits the edge
`true :: encNat I ++ encNat J`; `jF`/`jW`/`jR` increment `J`. Drain `dr 0 … dr 6`, then `fl` flips `O` onto stack 8.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MaxCutAP2

/-- Where to go after a refill. -/
inductive Ct
  | h | hb | rk (fst : Bool) | mk (fst : Bool) | rs (fst : Bool) | dx | tx | ed | ij
  deriving DecidableEq, Fintype

inductive CQ
  | r1 (c : Ct) | r2 (c : Ct)
  | h | hb | rk (fst : Bool) | mk (fst : Bool) | dx | tx
  | iIF | iIW | iIR | cj | cpF | cpW | cpR
  | eIF | eIW | eIR | eJF | eJW | eJR
  | jF | jW | jR
  | dr (j : Fin 7) | fl
  deriving DecidableEq, Fintype

/-- `l` pushed on stack `k`. -/
def P (k : Fin 9) (l : List Bool) : Fin 9 → List Bool := fun j => if j = k then l else []
/-- `l` on `k`, `m` on `k'`. -/
def P2 (k : Fin 9) (l : List Bool) (k' : Fin 9) (m : List Bool) : Fin 9 → List Bool :=
  fun j => if j = k then l else if j = k' then m else []
def P0 : Fin 9 → List Bool := fun _ => []

/-- The state a continuation starts in (row start: increment `I` unless this is the first row). -/
def go : Ct → CQ
  | .h => .h
  | .hb => .hb
  | .rk f => .rk f
  | .mk f => .mk f
  | .rs f => if f then .cj else .iIF
  | .dx => .dx
  | .tx => .tx
  | .ed => .eIF
  | .ij => .jF

def nextDr (j : Fin 7) : CQ := if h : j.val + 1 < 7 then .dr ⟨j.val + 1, h⟩ else .fl

/-- Fuel pushed per bit of `B` moved during a refill. -/
def fuel : List Bool := [true, true, true]

def spec : Spec (Fin 9) CQ where
  rd q := match q with
    | .r1 _ => some 1
    | .r2 _ => some 2
    | .h | .hb | .rk _ | .mk _ | .dx | .tx => some 0
    | .iIF | .cpF | .eIF | .eJF | .jF => some 3
    | .iIW | .cpW | .eIW => some 4
    | .cj | .eJW | .jW => some 5
    | .iIR | .cpR | .eIR | .eJR | .jR => some 6
    | .dr j => some ⟨j.val, by omega⟩
    | .fl => some 7
  δ q o := match q, o with
    -- refill: `B` to `Bt` with fuel, then back
    | .r1 c, some b => some (.r1 c, P2 2 [b] 3 fuel)
    | .r1 c, none => some (.r2 c, P0)
    | .r2 c, some b => some (.r2 c, P 1 [b])
    | .r2 c, none => some (go c, P0)
    -- header: the frame of `n`
    | .h, some true => some (.r1 .hb, P0)
    | .h, some false => some (.r1 (.rk true), P 7 [false])
    | .h, none => some (.dr 0, P0)
    | .hb, some b => some (.r1 .h, P2 1 [b] 7 [b, true])
    | .hb, none => some (.dr 0, P0)
    -- between tokens
    | .rk _, some true => some (.r1 .tx, P0)
    | .rk f, some false => some (.r1 (.mk f), P0)
    | .rk _, none => some (.dr 0, P 7 [false])
    -- after a `false`: terminator (input ends) or row marker (a token follows)
    | .mk _, none => some (.dr 0, P 7 [false])
    | .mk f, some true => some (.r1 (.rs f), P0)
    | .mk _, some false => some (.dr 0, P0)
    -- the diagonal token's bit is skipped; then `J` is incremented
    | .dx, some _ => some (.r1 .ij, P0)
    | .dx, none => some (.dr 0, P0)
    -- a token's bit: an edge, or nothing; then `J` is incremented
    | .tx, some true => some (.r1 .ed, P 7 [true])
    | .tx, some false => some (.r1 .ij, P0)
    | .tx, none => some (.dr 0, P0)
    -- increment `I` (fuel per bit), restore the carried bits from `T`
    | .iIF, some _ => some (.iIW, P0)
    | .iIF, none => some (.dr 0, P0)
    | .iIW, some true => some (.iIF, P 6 [false])
    | .iIW, some false => some (.iIR, P 4 [true])
    | .iIW, none => some (.iIR, P 4 [true])
    | .iIR, some b => some (.iIR, P 4 [b])
    | .iIR, none => some (.cj, P0)
    -- clear `J`, then copy `I` to `J` through `T`
    | .cj, some _ => some (.cj, P0)
    | .cj, none => some (.cpF, P0)
    | .cpF, some _ => some (.cpW, P0)
    | .cpF, none => some (.dr 0, P0)
    | .cpW, some b => some (.cpF, P 6 [b])
    | .cpW, none => some (.cpR, P0)
    | .cpR, some b => some (.cpR, P2 4 [b] 5 [b])
    | .cpR, none => some (.dx, P0)
    -- emit `encNat I`, restore `I`; emit `encNat J`, restore `J`
    | .eIF, some _ => some (.eIW, P0)
    | .eIF, none => some (.dr 0, P0)
    | .eIW, some b => some (.eIF, P2 6 [b] 7 [b, true])
    | .eIW, none => some (.eIR, P 7 [false])
    | .eIR, some b => some (.eIR, P 4 [b])
    | .eIR, none => some (.eJF, P0)
    | .eJF, some _ => some (.eJW, P0)
    | .eJF, none => some (.dr 0, P0)
    | .eJW, some b => some (.eJF, P2 6 [b] 7 [b, true])
    | .eJW, none => some (.eJR, P 7 [false])
    | .eJR, some b => some (.eJR, P 5 [b])
    | .eJR, none => some (.jF, P0)
    -- increment `J`
    | .jF, some _ => some (.jW, P0)
    | .jF, none => some (.dr 0, P0)
    | .jW, some true => some (.jF, P 6 [false])
    | .jW, some false => some (.jR, P 5 [true])
    | .jW, none => some (.jR, P 5 [true])
    | .jR, some b => some (.jR, P 5 [b])
    | .jR, none => some (.rk false, P0)
    -- drain stacks 0 … 6, then flip `O` onto the output stack
    | .dr j, some _ => some (.dr j, P0)
    | .dr j, none => some (nextDr j, P0)
    | .fl, some b => some (.fl, P 8 [b])
    | .fl, none => none

def init (w : List Bool) : Cfg (Fin 9) CQ := .run .h (Function.update (fun _ => []) 0 w)

end MaxCutAP2
