import Closure.StackMachine

/-!
# O155 reader B, DFVS: frozen gap-instance word to reader B's digraph word (the machine; run 2026-12-04T2028Z)

Input (valid case): OpenAI's `GapInstance.bits I = natBits k ++ Digraph.bits G`, every number UNARY
(`natBits x = true^x ++ [false]`): `k`, then `n`, the names `0, 1, …, n-1`, the arc count `m`, then each arc's two
endpoints. Output (valid case): reader B's `encDigraph (toD G)` = `encNat n` (the binary digits of `n`, least
significant first, each doubled, then `[true, false]`) and the full `n × n` table, row-major, the bit of `(i, j)`
being `decide ((i, j) ∈ G.arcs)` (looplessness makes the diagonal `false` with no special case); followed, when the
parameter `wk` is `true`, by `encNat k` (the `ConvGK` variant).

Design (one machine, parameter `wk`): no arithmetic on names. The names are skipped (there are `n` of them); a cell
`(i, j)` is decided by scanning the arc records left on the input stack and comparing each record `true^a false
true^b false` with the unary counters `I = true^i`, `J = true^j` (the counters are restored from `T` after each
comparison and the scanned bits from `E'` after each cell). Binary is produced only for `n` and `k`, by repeated
halving of a unary stack (`hS`, `h0`, `h1`, `hm`).

Stacks (`Fin 14`): 0 input, then the arc records; 1 `N` (unary `n`, consumed by the halving); 2 `Nh` (halving
temp); 3 `Kk` (unary `k`); 4 `Rr` (rows to do); 5 `Cn` (unary `n`, the column template); 6 `Sk` (names to skip);
7 `Cc` (columns to do in this row); 8 `I`; 9 `J`; 10 `T` (counter restore); 11 `E'` (scanned arc bits);
12 `O` (output, reversed); 13 output.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

/-- Which unary number the halving loop is turning into binary: `false` for `n`, `true` for `k` (a `Bool`, since
the `Fintype` deriving handler fails on a bare enumeration at OpenAI's pin). -/
abbrev Ph := Bool

inductive DQ
  | kR | nR
  | hS (p : Ph) | h0 (p : Ph) | h1 (p : Ph) | hm (p : Ph)
  | skS | skR | mS
  | rowS | cp1 | cp2 | colS | jC
  | aS (fd : Bool) | aR (fd eq : Bool) | aT (fd eq : Bool) | aE (fd eq : Bool) | aM (fd eq : Bool)
  | bS (fd eq : Bool) | bR (fd eq : Bool) | bT (fd eq : Bool) | bE (fd eq : Bool) | bM (fd eq : Bool)
  | ce (fd : Bool)
  | fin
  | dr (j : Fin 12) | fl
  deriving DecidableEq, Fintype

/-- `l` pushed on stack `k`. -/
def P (k : Fin 14) (l : List Bool) : Fin 14 → List Bool := fun j => if j = k then l else []
/-- `l` on `k`, `m` on `k'`. -/
def P2 (k : Fin 14) (l : List Bool) (k' : Fin 14) (m : List Bool) : Fin 14 → List Bool :=
  fun j => if j = k then l else if j = k' then m else []
/-- `true` on each of the stacks 1, 4, 5, 6 (reading `n`). -/
def P4 : Fin 14 → List Bool := fun j => if j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 6 then [true] else []
def P0 : Fin 14 → List Bool := fun _ => []

/-- The stack the halving loop reads. -/
def src : Ph → Fin 14
  | false => 1
  | true => 3

/-- After the binary of `n`: skip the names; after the binary of `k`: drain. -/
def after : Ph → DQ
  | false => .skS
  | true => .dr 0

def nextDr (j : Fin 12) : DQ := if h : j.val + 1 < 12 then .dr ⟨j.val + 1, h⟩ else .fl

def spec (wk : Bool) : Spec (Fin 14) DQ where
  rd q := match q with
    | .kR | .nR | .skR | .mS | .aS _ | .aR _ _ | .bS _ _ | .bR _ _ => some 0
    | .hS p | .h0 p | .h1 p => some (src p)
    | .hm _ => some 2
    | .skS => some 6
    | .rowS => some 4
    | .cp1 => some 5
    | .cp2 | .aM _ _ | .bM _ _ => some 10
    | .colS => some 7
    | .jC | .bT _ _ | .bE _ _ => some 9
    | .aT _ _ | .aE _ _ => some 8
    | .ce _ => some 11
    | .fin => none
    | .dr j => some ⟨j.val, by omega⟩
    | .fl => some 12
  δ q o := match q, o with
    -- the frame of `k` (kept in unary on `Kk` when `wk`)
    | .kR, some true => some (.kR, if wk then P 3 [true] else P0)
    | .kR, some false => some (.nR, P0)
    | .kR, none => some (.dr 0, P0)
    -- the frame of `n`, onto `N`, `Rr`, `Cn`, `Sk`
    | .nR, some true => some (.nR, P4)
    | .nR, some false => some (.hS false, P0)
    | .nR, none => some (.dr 0, P0)
    -- binary by halving: emit the parity bit doubled, keep the half on `Nh`, move it back, repeat
    | .hS p, none => some (after p, P 12 [false, true])
    | .hS p, some _ => some (.h1 p, P0)
    | .h0 p, none => some (.hm p, P 12 [false, false])
    | .h0 p, some _ => some (.h1 p, P0)
    | .h1 p, none => some (.hm p, P 12 [true, true])
    | .h1 p, some _ => some (.h0 p, P 2 [true])
    | .hm p, some b => some (.hm p, P (src p) [b])
    | .hm p, none => some (.hS p, P0)
    -- skip the `n` names, then the frame of `m`
    | .skS, some _ => some (.skR, P0)
    | .skS, none => some (.mS, P0)
    | .skR, some true => some (.skR, P0)
    | .skR, some false => some (.skS, P0)
    | .skR, none => some (.dr 0, P0)
    | .mS, some true => some (.mS, P0)
    | .mS, some false => some (.rowS, P0)
    | .mS, none => some (.dr 0, P0)
    -- a row: copy the column template `Cn` to `Cc` (through `T`)
    | .rowS, some _ => some (.cp1, P0)
    | .rowS, none => some (.fin, P0)
    | .cp1, some b => some (.cp1, P 10 [b])
    | .cp1, none => some (.cp2, P0)
    | .cp2, some b => some (.cp2, P2 5 [b] 7 [b])
    | .cp2, none => some (.colS, P0)
    -- a column: decide the cell `(i, j)`; at the end of the row clear `J` and increment `I`
    | .colS, some _ => some (.aS false, P0)
    | .colS, none => some (.jC, P0)
    | .jC, some _ => some (.jC, P0)
    | .jC, none => some (.rowS, P 8 [true])
    -- an arc record: its first endpoint against `I`
    | .aS fd, some true => some (.aT fd true, P 11 [true])
    | .aS fd, some false => some (.aE fd true, P 11 [false])
    | .aS fd, none => some (.ce fd, P0)
    | .aR fd eq, some true => some (.aT fd eq, P 11 [true])
    | .aR fd eq, some false => some (.aE fd eq, P 11 [false])
    | .aR fd _, none => some (.aE fd false, P0)
    | .aT fd eq, some b => some (.aR fd eq, P 10 [b])
    | .aT fd _, none => some (.aR fd false, P0)
    | .aE fd _, some b => some (.aE fd false, P 10 [b])
    | .aE fd eq, none => some (.aM fd eq, P0)
    | .aM fd eq, some b => some (.aM fd eq, P 8 [b])
    | .aM fd eq, none => some (.bS fd eq, P0)
    -- its second endpoint against `J`
    | .bS fd eq, some true => some (.bT fd eq, P 11 [true])
    | .bS fd eq, some false => some (.bE fd eq, P 11 [false])
    | .bS fd _, none => some (.bE fd false, P0)
    | .bR fd eq, some true => some (.bT fd eq, P 11 [true])
    | .bR fd eq, some false => some (.bE fd eq, P 11 [false])
    | .bR fd _, none => some (.bE fd false, P0)
    | .bT fd eq, some b => some (.bR fd eq, P 10 [b])
    | .bT fd _, none => some (.bR fd false, P0)
    | .bE fd _, some b => some (.bE fd false, P 10 [b])
    | .bE fd eq, none => some (.bM fd eq, P0)
    | .bM fd eq, some b => some (.bM fd eq, P 9 [b])
    | .bM fd eq, none => some (.aS (fd || eq), P0)
    -- end of the cell: restore the arc records, emit the bit, next column
    | .ce fd, some b => some (.ce fd, P 0 [b])
    | .ce fd, none => some (.colS, P2 12 [fd] 9 [true])
    -- the table done: `encNat k` if `wk`, then drain stacks 0 … 11 and flip `O`
    | .fin, _ => some (if wk then .hS true else .dr 0, P0)
    | .dr j, some _ => some (.dr j, P0)
    | .dr j, none => some (nextDr j, P0)
    | .fl, some b => some (.fl, P 13 [b])
    | .fl, none => none

def init (w : List Bool) : Cfg (Fin 14) DQ := .run .kR (Function.update (fun _ => []) 0 w)

end DFConv
