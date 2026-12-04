import Closure.MaxCutAIface

/-!
# O155 reader A: the frozen graph as reader A's edge list (`toS`), same vertices, same cuts

`edgesOf G`: the pairs `(u, v)` with `u < v` and `adj u v`, row by row (the order a machine reading the frozen
adjacency table meets them). `toS G` is a simple graph in reader A's sense (`valid`, `simple`), `toS_n`, and every
cut has the same size (`cut_eq`). `convOf` turns any polynomial-time machine for the edge list (`EdgeMachine`)
into `MaxCutA.ConvA`.

**Fidelity note (readers A and C, found here):** in this Mathlib `Sym2.mk : α → α → Sym2 α` is curried, so reader
A's `simple : (edges.map Sym2.mk).Nodup` (and reader C's `VGraph.WF`, and the UG readers' `Sym2.mk (e.1, e.2.1)`)
is the `Nodup` of a list of functions `fun b => s(e, b)`: it says the edges are distinct as ORDERED pairs, not as
unordered pairs. `edges_simple` proves the literal statement (and `toS` lists each unordered edge once anyway).

**Machine still to build (`EdgeMachine`).** One stack machine adapted from `MaxCutBConv` fails the linear
potential argument (`halts_of_potential`): an edge costs `O(log n)` output symbols, not a constant per table entry.
Suggested split: pass 1 = `MaxCutBConv` with the row walk changed to skip `i + 1` entries and emit a constant token
per entry (`[true, x]` for `j > i`, a row marker `[false]` at row end), header frame of `n` copied verbatim (reader
A's `encNat` is the frozen `nameBits`); pass 2 = a token-to-edge-list machine with two binary LSB-first counters
(`incL`, `bits_succ`), whose time is bounded by a direct count (quadratic), composed with `TM2Compose`.
-/

open OAI OAI.OptimalMaxCut

namespace MaxCutAConv

/-- The edges, row-major, `u < v`. -/
def edgePairs (G : Graph) : List (Fin G.vertices × Fin G.vertices) :=
  (List.finRange G.vertices ×ˢ List.finRange G.vertices).filter (fun p => decide (p.1 < p.2) && G.adj p.1 p.2)

def edgesOf (G : Graph) : List (ℕ × ℕ) := (edgePairs G).map (fun p => (p.1.val, p.2.val))

theorem mem_edgePairs {G : Graph} {p : Fin G.vertices × Fin G.vertices} :
    p ∈ edgePairs G ↔ p.1 < p.2 ∧ G.adj p.1 p.2 = true := by
  simp only [edgePairs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, h⟩⟩

theorem edgePairs_nodup (G : Graph) : (edgePairs G).Nodup :=
  ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _

theorem edges_valid (G : Graph) : ∀ e ∈ edgesOf G, e.1 < G.vertices ∧ e.2 < G.vertices ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  have := (mem_edgePairs.1 hp).1
  exact ⟨p.1.isLt, p.2.isLt, fun h => by
    have : (p.1 : ℕ) < p.2 := this
    simp only at h; omega⟩

theorem edges_simple (G : Graph) : ((edgesOf G).map Sym2.mk).Nodup := by
  rw [edgesOf, List.map_map]
  refine (edgePairs_nodup G).map_on ?_
  intro p hp q hq h
  have h1 := (mem_edgePairs.1 hp).1
  have h2 := (mem_edgePairs.1 hq).1
  -- in this Mathlib `Sym2.mk : α → α → Sym2 α` is curried: the list holds `fun b => s((u, v), b)`
  have h' := congrFun h ((0 : ℕ), (0 : ℕ))
  simp only [Function.comp, Sym2.eq_iff, Prod.mk.injEq] at h'
  have a1 : (p.1 : ℕ) < p.2 := h1
  have a2 : (q.1 : ℕ) < q.2 := h2
  rcases h' with ⟨⟨e1, e2⟩, -⟩ | ⟨⟨e1, e2⟩, -⟩
  · exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  · omega

/-- **The frozen graph as reader A's simple graph.** -/
def toS (G : Graph) : ReaderA.SGraph where
  n := G.vertices
  edges := edgesOf G
  valid := edges_valid G
  simple := edges_simple G

theorem toS_n (G : Graph) : (toS G).n = G.vertices := rfl

theorem countP_sum {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP p = (l.map fun a => if p a then 1 else 0).sum
  | [] => rfl
  | a :: l => by
    rw [List.countP_cons, List.map_cons, List.sum_cons, countP_sum p l]
    cases p a <;> simp <;> omega

/-- **Same cuts.** -/
theorem cut_eq (G : Graph) (S : Finset ℕ) :
    (toS G).cutSize S = G.cutSize (fun v => decide (v.val ∈ S)) := by
  simp only [ReaderA.SGraph.cutSize, toS, edgesOf, List.countP_map, Graph.cutSize, edgePairs,
    List.countP_filter]
  simp only [SProd.sprod, List.product]
  rw [List.countP_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp, List.countP_map]
  rw [countP_sum, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp]
  by_cases h1 : u < v <;> by_cases h2 : G.adj u v = true <;>
    by_cases h3 : (u.val ∈ S) <;> by_cases h4 : (v.val ∈ S) <;> simp [h1, h2, h3, h4]

/-- **The one missing piece**: a polynomial-time word function, total on every word, sending the frozen encoding
to reader A's edge list of `toS`. -/
structure EdgeMachine where
  F : List Bool → List Bool
  spec : ∀ G : ScaledGraph, F G.bits = ReaderA.encSGraph (toS G.graph)
  comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- **Any such machine gives reader A's converter interface** (`toS`, `n_eq`, `cut_eq` proved above). -/
def convOf (E : EdgeMachine) : MaxCutA.ConvA where
  toS := toS
  n_eq := toS_n
  cut_eq := cut_eq
  F := E.F
  spec := E.spec
  comp := E.comp
  fin := E.fin

end MaxCutAConv

#print axioms MaxCutAConv.toS
#print axioms MaxCutAConv.cut_eq
#print axioms MaxCutAConv.convOf
