import Closure.UGBDef

/-!
# O155 reader B, `reading_maxcut_gap`: the fixed word-level interface of the output converter (run 2026-12-05T0228Z)

OpenAI's library prints a `ScaledGraph`: `frame n.bits ++ frame s.bits ++ tbl`, `tbl` the `n × n` adjacency table
(row-major, symmetric, loopless), `s` the scale. Reader B wants a weighted graph of total weight `1`
(`ReaderB.WGraph`, `encWGraph`: `encNat n'`, then `encQ` of the weight of every pair `i ≤ j`, row by row).

Normalisation (no gcd needed): `E` = number of edges = half the `true` entries of `tbl` (`ecnt`), `M = max s E`
(`Mv`), `P = M - E` (`Pv`). Reader B's graph has `n' = n + P` vertices: every edge of the table gets weight `1/M`,
every new vertex `n, …, n'-1` a loop of weight `1/M`, every other pair `0`. Total `(E + P)/M = 1`; a padding loop is
never cut, so reader B's maximum cut is `maxCut / M`.

The converter is `UGB.ub 0 ∘ G` where `G` writes the *pair stream* `stream n s tbl` (every number in unary ticks,
`UGB.tk`) and `UGB.ub 0` (reader B's counting machine `UGB.ubComp`, run 2026-12-05T0028Z) turns ticks into
`ReaderB.encNat`. This file fixes `stream`; it imports no OpenAI module.
-/

namespace MCB

open UGB

/-- OpenAI's `frame` (restated, so the machine files need no OpenAI module). -/
def frm : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frm bs

/-- Number of edges read off a symmetric loopless table: half its `true` entries. -/
def ecnt (tbl : List Bool) : ℕ := tbl.count true / 2

/-- The common denominator `M = max s E`. -/
def Mv (s : ℕ) (tbl : List Bool) : ℕ := max s (ecnt tbl)

/-- The number of padding loops `P = M - E`. -/
def Pv (s : ℕ) (tbl : List Bool) : ℕ := Mv s tbl - ecnt tbl

/-- One weight as a pair stream: `true` is `1/M` (`encQ (1/M) = encNat 1 ++ encNat M`), `false` is `0`
(`encQ 0 = encNat 0 ++ encNat 1`). -/
def wt (M : ℕ) : Bool → List Bool
  | true => tk 1 ++ tk M
  | false => tk 0 ++ tk 1

/-- Pair `(i, j)`, `i ≤ j`, of the normalised graph: a table entry when `j < n`, else a padding loop iff `i = j`. -/
def cell (n : ℕ) (tbl : List Bool) (i j : ℕ) : Bool :=
  if j < n then tbl.getD (i * n + j) false else decide (i = j)

/-- **The pair stream** of the normalised graph: `n'` in ticks, then the weight of every pair `i ≤ j < n'`,
row by row. -/
def stream (n s : ℕ) (tbl : List Bool) : List Bool :=
  tk (n + Pv s tbl) ++
    (List.range (n + Pv s tbl)).flatMap fun i =>
      ((List.range (n + Pv s tbl)).filter (fun j => decide (i ≤ j))).flatMap fun j =>
        wt (Mv s tbl) (cell n tbl i j)

/-- The typed domain of the generator: a frozen graph word with a scale at most `n²` (true of every graph OpenAI's
reduction prints: `n = N p⁶ ≥ p⁶`, scale `p¹²`), so every unary count stays polynomial in the word. -/
structure Raw where
  n : ℕ
  s : ℕ
  tbl : List Bool
  len : tbl.length = n * n
  small : s ≤ n * n

/-- The frozen word of a `Raw`. -/
def Raw.enc (r : Raw) : List Bool := frm r.n.bits ++ frm r.s.bits ++ r.tbl

/-- The generator's function on the typed domain. -/
def Raw.out (r : Raw) : List Bool := stream r.n r.s r.tbl

end MCB
