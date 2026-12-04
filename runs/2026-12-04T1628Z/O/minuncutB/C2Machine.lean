import Closure.MaxCutBConvMachine

/-!
# O155 reader B, Min-2CNF-Deletion: the graph-to-2CNF converter (the machine)

Input (valid case): reader B's `encGraph G ++ encNat k` = `encNat n` (doubled bits `[b, b]`, LSB first, then
`[true, false]`), the bits `adj i j` for `i < j` row-major, then `encNat k`. Output (valid case):
`encCNF2 (cnfOf G) ++ encNat k`: per edge `(i, j)` the literals `(i, +) (j, +) (i, -) (j, -)`, then `encNat k`.

Stacks (`Fin 12`): 0 input, 1 `B` (fuel source: one symbol per bit of `n`), 2 `Bt`, 3 `F` (fuel), 4 `I`, 5 `J`
(counters, exact LSB-first `Nat.bits`, least significant bit on top), 6 `T`, 7 `N` (the bits of `n`, LSB on top),
8 `T2`, 9 `H` (the bits of `n` as read, reversed into `N`), 10 `O` (output, reversed), 11 output.

Fuel as in reader A's pass 2 (`runs/2026-12-04T1628Z/O/maxcutA/ConvAP2Machine.lean`): after every input symbol
popped (header, table) the machine pushes ten fuel symbols per bit of `B` and ten more; every counter step pops one.
Rows: `J` runs from `i + 1`; after each table bit `J` is incremented and compared with `N`: equal ends the row
(`I` incremented, `J := I + 1`, compared again: equal means no row is left, so the rest of the input is `encNat k`,
copied by `ck`). `n = 0` is caught by `z0` (empty `N`).
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MinUncut2CNF

/-- Where to go after a refill. -/
inductive Ct
  | h | h2 (a : Bool) | rv | ed | nx
  deriving DecidableEq, Fintype

inductive CQ
  | r1 (c : Ct) | r2 (c : Ct)
  | h | h2 (a : Bool) | rv | z0 | tk | ck
  | eF (p : Fin 4) | eW (p : Fin 4) | eR (p : Fin 4)
  | jF (md : Bool) | jW (md : Bool) | jR (md : Bool)
  | qF (md : Bool) | qJ (md : Bool) | qN (md : Bool) (a : Bool) | qE (md : Bool)
  | rT (md : Bool) (e : Bool) | rT2 (md : Bool) (e : Bool)
  | iIF | iIW | iIR | cj | cpF | cpW | cpR
  | dr (j : Fin 10) | fl
  deriving DecidableEq, Fintype

/-- `l` pushed on stack `k`. -/
def P (k : Fin 12) (l : List Bool) : Fin 12 → List Bool := fun j => if j = k then l else []
/-- `l` on `k`, `m` on `k'`. -/
def P2 (k : Fin 12) (l : List Bool) (k' : Fin 12) (m : List Bool) : Fin 12 → List Bool :=
  fun j => if j = k then l else if j = k' then m else []
def P0 : Fin 12 → List Bool := fun _ => []

/-- Fuel pushed per bit of `B` during a refill, and once per refill. -/
def fuel : List Bool := List.replicate 10 true

def go : Ct → CQ
  | .h => .h
  | .h2 a => .h2 a
  | .rv => .rv
  | .ed => .eF 0
  | .nx => .jF false

/-- The counter emitted in phase `p` (`I`, `J`, `I`, `J`). -/
def ctr (p : Fin 4) : Fin 12 := if p.val % 2 = 0 then 4 else 5

/-- After the emission of phase `p`: the next phase with its sign pushed, or the increment of `J`. -/
def eNext (p : Fin 4) : CQ × (Fin 12 → List Bool) :=
  if h : p.val + 1 < 4 then (.eF ⟨p.val + 1, h⟩, P 10 [decide (p.val + 1 < 2)]) else (.jF false, P0)

/-- After a comparison of `J` with `N` (mode `md`: `false` after a table bit, `true` at a row start). -/
def cNext : Bool → Bool → CQ
  | false, true => .iIF
  | true, true => .ck
  | _, false => .tk

def nextDr (j : Fin 10) : CQ := if h : j.val + 1 < 10 then .dr ⟨j.val + 1, h⟩ else .fl

def spec : Spec (Fin 12) CQ where
  rd q := match q with
    | .r1 _ => some 1
    | .r2 _ => some 2
    | .h | .h2 _ | .tk | .ck => some 0
    | .rv => some 9
    | .z0 => some 7
    | .eF _ | .jF _ | .qF _ | .iIF | .cpF => some 3
    | .eW p => some (ctr p)
    | .eR _ | .jR _ | .rT _ _ | .iIR | .cpR => some 6
    | .jW _ | .qJ _ | .cj => some 5
    | .qN _ _ | .qE _ => some 7
    | .rT2 _ _ => some 8
    | .iIW | .cpW => some 4
    | .dr j => some ⟨j.val, by omega⟩
    | .fl => some 10
  δ q o := match q, o with
    -- refill: `B` to `Bt` with fuel, then back, then ten more
    | .r1 c, some b => some (.r1 c, P2 2 [b] 3 fuel)
    | .r1 c, none => some (.r2 c, P0)
    | .r2 c, some b => some (.r2 c, P 1 [b])
    | .r2 c, none => some (go c, P 3 fuel)
    -- header: reader B's `encNat n`
    | .h, some a => some (.r1 (.h2 a), P0)
    | .h, none => some (.dr 0, P0)
    | .h2 true, some true => some (.r1 .h, P2 1 [true] 9 [true])
    | .h2 false, some false => some (.r1 .h, P2 1 [false] 9 [false])
    | .h2 true, some false => some (.r1 .rv, P0)
    | .h2 false, some true => some (.dr 0, P0)
    | .h2 _, none => some (.dr 0, P0)
    -- `H` reversed into `N`; `n = 0` test
    | .rv, some b => some (.rv, P 7 [b])
    | .rv, none => some (.z0, P0)
    | .z0, some b => some (.jF true, P 7 [b])
    | .z0, none => some (.ck, P0)
    -- a table bit
    | .tk, some true => some (.r1 .ed, P 10 [true])
    | .tk, some false => some (.r1 .nx, P0)
    | .tk, none => some (.dr 0, P0)
    -- copy the rest of the input (`encNat k`)
    | .ck, some b => some (.ck, P 10 [b])
    | .ck, none => some (.dr 0, P0)
    -- emit the counter of phase `p` (doubled bits, then `[true, false]`), restore it
    | .eF p, some _ => some (.eW p, P0)
    | .eF _, none => some (.dr 0, P0)
    | .eW p, some b => some (.eF p, P2 6 [b] 10 [b, b])
    | .eW p, none => some (.eR p, P 10 [false, true])
    | .eR p, some b => some (.eR p, P (ctr p) [b])
    | .eR p, none => some (eNext p)
    -- increment `J`
    | .jF md, some _ => some (.jW md, P0)
    | .jF _, none => some (.dr 0, P0)
    | .jW md, some true => some (.jF md, P 6 [false])
    | .jW md, some false => some (.jR md, P 5 [true])
    | .jW md, none => some (.jR md, P 5 [true])
    | .jR md, some b => some (.jR md, P 5 [b])
    | .jR md, none => some (.qF md, P0)
    -- compare `J` with `N`
    | .qF md, some _ => some (.qJ md, P0)
    | .qF _, none => some (.dr 0, P0)
    | .qJ md, some a => some (.qN md a, P 6 [a])
    | .qJ md, none => some (.qE md, P0)
    | .qN md a, some b => some (if a = b then .qF md else .rT md false, P 8 [b])
    | .qN md _, none => some (.rT md false, P0)
    | .qE md, some b => some (.rT md false, P 8 [b])
    | .qE md, none => some (.rT md true, P0)
    | .rT md e, some b => some (.rT md e, P 5 [b])
    | .rT md e, none => some (.rT2 md e, P0)
    | .rT2 md e, some b => some (.rT2 md e, P 7 [b])
    | .rT2 md e, none => some (cNext md e, P0)
    -- increment `I`
    | .iIF, some _ => some (.iIW, P0)
    | .iIF, none => some (.dr 0, P0)
    | .iIW, some true => some (.iIF, P 6 [false])
    | .iIW, some false => some (.iIR, P 4 [true])
    | .iIW, none => some (.iIR, P 4 [true])
    | .iIR, some b => some (.iIR, P 4 [b])
    | .iIR, none => some (.cj, P0)
    -- clear `J`, copy `I` to `J`, then increment `J` and compare (row start)
    | .cj, some _ => some (.cj, P0)
    | .cj, none => some (.cpF, P0)
    | .cpF, some _ => some (.cpW, P0)
    | .cpF, none => some (.dr 0, P0)
    | .cpW, some b => some (.cpF, P 6 [b])
    | .cpW, none => some (.cpR, P0)
    | .cpR, some b => some (.cpR, P2 4 [b] 5 [b])
    | .cpR, none => some (.jF true, P0)
    -- drain stacks 0 … 9, then flip `O` onto the output stack
    | .dr j, some _ => some (.dr j, P0)
    | .dr j, none => some (nextDr j, P0)
    | .fl, some b => some (.fl, P 11 [b])
    | .fl, none => none

def init (w : List Bool) : Cfg (Fin 12) CQ := .run .h (Function.update (fun _ => []) 0 w)

end MinUncut2CNF
