import Closure.MaxCutBConvMachine

/-!
# O155 reader B, `reading_vc_gap`: edge list to upper-triangle adjacency (the machine)

Input (valid case): the frozen `VertexCover.ExplicitGraph.bits G` = the frames (`true b` pairs, then `false`) of
`n`, `0, 1, …, n-1`, `m = |edges|`, then each edge's two endpoints. Output (valid case): reader B's
`encGraph (toG G)` = `encNat n` (each bit of `n` doubled, LSB first, then `[true, false]`) and one bit per pair
`i < j` (row-major), `true` iff `(i, j)` is an edge.

No arithmetic on vertex numbers: the rows and columns are the input's own records `frame i.bits`, `i < n`, and an
edge `(x, y)` is found by comparing its record `frame x.bits ++ frame y.bits` with the key
`frame i.bits ++ frame j.bits` bit by bit (both are two-frame codes, so "the record is a prefix of the key" is
equality). The only arithmetic is the end of the list `0, …, n-1`: after each name `r` the machine compares the
digits of `r + 1`, computed on the fly with a carry, with the stored digits of `n`.

Stacks (`Fin 15`): 0 input, 1 `N` (digits of `n`, LSB on top), 2 `Nt` (popped digits of `N`), 3 `R` (the records
`0 … n-1`, as read, reversed), 4 `Rp` (rows, in order), 5 `Dn` (columns done in this row), 6 `A` (row record,
reversed), 7 `A2`, 8 `B` (column record, reversed), 9 `K` (key), 10 `Kt` (popped key), 11 `E` (edge records, in
order), 12 `E2` (scanned edge records), 13 `O` (output, reversed), 14 output.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

inductive VQ
  | hM | hD | nMv
  | rS | rN | rM (c eq : Bool) | rD (c eq : Bool) | rC (c eq o : Bool) | rCe (eq : Bool) | rE (eq : Bool) | rR (eq : Bool)
  | sM | sD | eMv | eMv2 | rRp
  | rowS | aM | aD | colS | bM | bD | kB | kA | kA2
  | sc (fi pos eq fd : Bool) | sk (fi pos eq fd e : Bool) | rk (fd : Bool) | scE (fd : Bool)
  | cK (fd : Bool) | cKt (fd : Bool)
  | rowE | cA
  | dr (j : Fin 13) | fl
  deriving DecidableEq, Fintype

/-- `l` pushed on stack `k`. -/
def P (k : Fin 15) (l : List Bool) : Fin 15 → List Bool := fun j => if j = k then l else []
/-- `l` on `k`, `m` on `k'`. -/
def P2 (k : Fin 15) (l : List Bool) (k' : Fin 15) (m : List Bool) : Fin 15 → List Bool :=
  fun j => if j = k then l else if j = k' then m else []
def P0 : Fin 15 → List Bool := fun _ => []

def nextDr (j : Fin 13) : VQ := if h : j.val + 1 < 13 then .dr ⟨j.val + 1, h⟩ else .fl

/-- After a scanned record bit `e` (frame `fi` of the record, `pos`: `false` marker, `true` digit). -/
def nxt (fi pos eq fd e : Bool) : VQ :=
  if pos then .sc fi false eq fd
  else if e then .sc fi true eq fd
  else if fi then .rk (fd || eq)
  else .sc true false eq fd

def spec : Spec (Fin 15) VQ where
  rd q := match q with
    | .hM | .hD | .rN | .rM _ _ | .rD _ _ | .sM | .sD | .eMv => some 0
    | .rS | .rC _ _ _ | .rCe _ | .rE _ => some 1
    | .nMv | .rR _ => some 2
    | .rRp => some 3
    | .rowS | .aM | .aD | .colS | .bM | .bD => some 4
    | .rowE => some 5
    | .kA | .cA => some 6
    | .kA2 => some 7
    | .kB => some 8
    | .sk _ _ _ _ _ | .cK _ => some 9
    | .rk _ | .cKt _ => some 10
    | .sc _ _ _ _ => some 11
    | .eMv2 | .scE _ => some 12
    | .dr j => some ⟨j.val, by omega⟩
    | .fl => some 13
  δ q o := match q, o with
    -- header: the frame of `n`; digits to `Nt` and doubled to the output
    | .hM, some true => some (.hD, P0)
    | .hM, some false => some (.nMv, P 13 [false, true])
    | .hM, none => some (.dr 0, P0)
    | .hD, some b => some (.hM, P2 2 [b] 13 [b, b])
    | .hD, none => some (.dr 0, P0)
    | .nMv, some b => some (.nMv, P 1 [b])
    | .nMv, none => some (.rS, P0)
    -- the names `0 … n-1` (none if `n = 0`)
    | .rS, some b => some (.rN, P 1 [b])
    | .rN, some true => some (.rD true true, P 3 [true])
    | .rN, some false => some (.rCe true, P 3 [false])
    | .rN, none => some (.dr 0, P0)
    | .rS, none => some (.sM, P0)
    | .rM c eq, some true => some (.rD c eq, P 3 [true])
    | .rM c eq, some false => some (if c then .rCe eq else .rE eq, P 3 [false])
    | .rM _ _, none => some (.dr 0, P0)
    | .rD c eq, some d => some (.rC (d && c) eq (xor d c), P 3 [d])
    | .rD _ _, none => some (.dr 0, P0)
    | .rC c eq o, some nb => some (.rM c (eq && (nb == o)), P 2 [nb])
    | .rC c _ _, none => some (.rM c false, P0)
    | .rCe eq, some nb => some (.rE (eq && nb), P 2 [nb])
    | .rCe _, none => some (.rE false, P0)
    | .rE _, some nb => some (.rR false, P 1 [nb])
    | .rE eq, none => some (.rR eq, P0)
    | .rR eq, some b => some (.rR eq, P 1 [b])
    | .rR eq, none => some (if eq then .sM else .rN, P0)
    -- skip the frame of `m`, keep the edge records
    | .sM, some true => some (.sD, P0)
    | .sM, some false => some (.eMv, P0)
    | .sM, none => some (.dr 0, P0)
    | .sD, some _ => some (.sM, P0)
    | .sD, none => some (.dr 0, P0)
    | .eMv, some b => some (.eMv, P 12 [b])
    | .eMv, none => some (.eMv2, P0)
    | .eMv2, some b => some (.eMv2, P 11 [b])
    | .eMv2, none => some (.rRp, P0)
    | .rRp, some b => some (.rRp, P 4 [b])
    | .rRp, none => some (.rowS, P0)
    -- a row: its record to `A`
    | .rowS, some true => some (.aD, P 6 [true])
    | .rowS, some false => some (.colS, P 6 [false])
    | .rowS, none => some (.dr 0, P0)
    | .aM, some true => some (.aD, P 6 [true])
    | .aM, some false => some (.colS, P 6 [false])
    | .aM, none => some (.dr 0, P0)
    | .aD, some d => some (.aM, P 6 [d])
    | .aD, none => some (.dr 0, P0)
    -- a column: its record to `B` and `Dn`
    | .colS, some true => some (.bD, P2 8 [true] 5 [true])
    | .colS, some false => some (.kB, P2 8 [false] 5 [false])
    | .colS, none => some (.rowE, P0)
    | .bM, some true => some (.bD, P2 8 [true] 5 [true])
    | .bM, some false => some (.kB, P2 8 [false] 5 [false])
    | .bM, none => some (.dr 0, P0)
    | .bD, some d => some (.bM, P2 8 [d] 5 [d])
    | .bD, none => some (.dr 0, P0)
    -- the key `frame a ++ frame b` on `K`
    | .kB, some b => some (.kB, P 9 [b])
    | .kB, none => some (.kA, P0)
    | .kA, some b => some (.kA, P2 9 [b] 7 [b])
    | .kA, none => some (.kA2, P0)
    | .kA2, some b => some (.kA2, P 6 [b])
    | .kA2, none => some (.sc false false true false, P0)
    -- scan the edge records against the key
    | .sc fi pos eq fd, some e => some (.sk fi pos eq fd e, P 12 [e])
    | .sc _ _ _ fd, none => some (.scE fd, P0)
    | .sk fi pos eq fd e, some k => some (nxt fi pos (eq && (k == e)) fd e, P 10 [k])
    | .sk fi pos _ fd e, none => some (nxt fi pos false fd e, P0)
    | .rk fd, some b => some (.rk fd, P 9 [b])
    | .rk fd, none => some (.sc false false true fd, P0)
    | .scE fd, some b => some (.scE fd, P 11 [b])
    | .scE fd, none => some (.cK fd, P0)
    | .cK fd, some _ => some (.cK fd, P0)
    | .cK fd, none => some (.cKt fd, P0)
    | .cKt fd, some _ => some (.cKt fd, P0)
    | .cKt fd, none => some (.colS, P 13 [fd])
    -- end of a row: the columns back to `Rp`, clear `A`
    | .rowE, some b => some (.rowE, P 4 [b])
    | .rowE, none => some (.cA, P0)
    | .cA, some _ => some (.cA, P0)
    | .cA, none => some (.rowS, P0)
    -- drain stacks 0 … 12, then flip `O` onto the output stack
    | .dr j, some _ => some (.dr j, P0)
    | .dr j, none => some (nextDr j, P0)
    | .fl, some b => some (.fl, P 14 [b])
    | .fl, none => none

def init (w : List Bool) : Cfg (Fin 15) VQ := .run .hM (Function.update (fun _ => []) 0 w)

end VCBConv
