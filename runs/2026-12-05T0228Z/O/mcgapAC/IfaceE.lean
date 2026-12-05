import Closure.MCBIface

/-!
# O155 readers A and C, `reading_maxcut_gap`: the word-level interface of the edge-list generator (run 2026-12-05T0228Z)

Readers A and C encode a weighted graph as an EDGE LIST (loops and repeats allowed, weights summing to one).
Normalisation as for reader B (`MCB`, `IfaceMCB.lean`): `E` edges of the frozen table, `M = max s E`, `P = M - E`.
Their graph has `n + 1` vertices: every edge `u < v` of the table weighs `1/M`, and `P` loops `(n, n)` of weight
`1/M` sit on the extra vertex `n` (never cut; it also keeps `n = 0` well formed).

One pair stream serves both readers (flag `c`: `false` reader A, `true` reader C); the readers' counting machines
(`UGA.ubAComp`, `UGC.ubCComp`) turn ticks into their number codes:
* reader A: `encNat (n+1)`, then `encList` of the edges `true :: encNat u ++ encNat v ++ encRat (1/M)` (with
  `encRat (1/M) = encInt 1 ++ encNat M = false :: encNat 1 ++ encNat M`), then the list end `false`;
* reader C: `encNum (n+1)`, `encNum M` (the edge count `E + P`), then per edge `encNum u ++ encNum v ++ encRat (1/M)`
  (`encRat (1/M) = false :: encNum 1 ++ encNum M`).
-/

namespace MCB

open UGB

/-- The edges `u < v` of the table, row by row. -/
def edgesOf (n : ℕ) (tbl : List Bool) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u =>
    ((List.range n).filter (fun v => decide (u < v) && tbl.getD (u * n + v) false)).map fun v => (u, v)

/-- One edge `(u, v)` of weight `1/M` as a pair stream. -/
def entry (c : Bool) (M u v : ℕ) : List Bool :=
  (if c then [] else lits [true]) ++ tk u ++ tk v ++ lits [false] ++ tk 1 ++ tk M

/-- **The edge-list pair stream** of the normalised graph. -/
def streamE (c : Bool) (n s : ℕ) (tbl : List Bool) : List Bool :=
  tk (n + 1) ++ (if c then tk (Mv s tbl) else []) ++
    (edgesOf n tbl).flatMap (fun e => entry c (Mv s tbl) e.1 e.2) ++
    (List.replicate (Pv s tbl) (entry c (Mv s tbl) n n)).flatten ++
    (if c then [] else lits [false])

/-- The generator's function on the typed domain `Raw` (`IfaceMCB.lean`). -/
def Raw.outE (c : Bool) (r : Raw) : List Bool := streamE c r.n r.s r.tbl

end MCB
