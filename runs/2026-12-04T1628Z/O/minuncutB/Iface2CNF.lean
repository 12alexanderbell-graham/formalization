import Readings.ugames

/-!
# O155 reader B, `reading_minuncut_2cnf`: the fixed interfaces (run 2026-12-04T1628Z)

The Min-UnCut paper's corollary cor:min-2cnf-deletion has no Lean statement in OpenAI's release (an undisclosed
coverage gap, recorded in run 2026-12-04T0628Z: "derivable: each edge to two clauses, OPT_del = OPT_uncut"). Reader B
reads it as a gap reduction from 3SAT to Min-2CNF-Deletion. Closure plan: reader B's Min-UnCut reduction at
`K = ⌈C⌉₊ + 1` (closed in `MinUncutBBind`), followed by a polynomial-time converter from reader B's
`encGraph G ++ encNat k` to `encCNF2 (cnfOf G) ++ encNat k`, where every edge `{i, j}` (`i < j`) becomes the two
clauses `x_i ∨ x_j` and `¬x_i ∨ ¬x_j`: under an assignment an edge violates exactly one of its clauses iff its ends
are on the same side, so `optDel (cnfOf G) = optUncut G`.
-/

namespace MinUncut2CNF

/-- The two clauses of the edge `(i, j)`. -/
def edgeClauses (i j : ℕ) : List ReaderB.Clause2 := [((i, true), (j, true)), ((i, false), (j, false))]

/-- Every edge of reader B's graph, in `pairsLt` order, as two 2CNF clauses. -/
def cnfOf (G : ReaderB.Graph) : List ReaderB.Clause2 :=
  ((ReaderB.pairsLt G.n).filter fun p => G.adj p.1 p.2).flatMap fun p => edgeClauses p.1.val p.2.val

/-- **Converter interface**: reader B's graph-and-threshold word to the 2CNF-and-threshold word, polynomial on
every word. -/
structure Conv2 where
  F : List Bool → List Bool
  spec : ∀ (G : ReaderB.Graph) (k : ℕ),
    F (ReaderB.encGraph G ++ ReaderB.encNat k) = ReaderB.encCNF2 (cnfOf G) ++ ReaderB.encNat k
  comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

end MinUncut2CNF
