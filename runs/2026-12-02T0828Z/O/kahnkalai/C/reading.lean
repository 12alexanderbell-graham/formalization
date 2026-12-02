import Mathlib

/-!
# Reader C, O98: the second Kahn-Kalai conjecture

Only the excerpt `kahnkalai/sources/excerpts.tex` was used.
The reading theorems carry `sorry`; all definitions are complete.
-/

open Finset

noncomputable section

namespace ReaderC

/-! ### Copies and the random graph `G(n,p)` as an explicit finite sum -/

section Graphs

/-- Ordinary copies: the number of subgraphs `S` of `G` isomorphic to `F`. A subgraph is a
`SimpleGraph.Subgraph` (vertex set and edge set). For a finite graph `G` the set of
subgraphs is finite, so `Set.ncard` is the true count. Additional edges between the chosen
vertices are allowed, since the isomorphism is onto the subgraph's own edges. -/
def copies {W V : Type} (G : SimpleGraph W) (F : SimpleGraph V) : ℕ :=
  Set.ncard {S : G.Subgraph | Nonempty (S.coe ≃g F)}

/-- The non-diagonal pairs `{i, j}` with `i ≠ j` in `[n] = Fin n`, i.e. the edges of `K_n`. -/
def edgeUniv (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

/-- The weight `p^{|E|} (1-p)^{|K_n| - |E|}` of an edge set `E` of `K_n` in `G(n,p)`.
`(edgeUniv n \ E).card` is used for the complement count, so no natural subtraction occurs. -/
def gnpWeight (n : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  p ^ E.card * (1 - p) ^ (edgeUniv n \ E).card

/-- Expectation of `g` over `G(n,p)`, as the explicit finite sum over all edge sets `E ⊆ K_n`
with the graph `G_E = fromEdgeSet E`. This is the probability measure written out. -/
def gnpExpect (n : ℕ) (p : ℝ) (g : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ E ∈ (edgeUniv n).powerset,
    gnpWeight n p E * g (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))

/-- `P(H ⊆ G(n,p))`, written as an expectation of the indicator that `G` contains a copy. -/
def probContain (n : ℕ) (p : ℝ) {V : Type} (H : SimpleGraph V) : ℝ :=
  gnpExpect n p (fun G => if 0 < copies G H then 1 else 0)

/-- `E N(G(n,p), F)`: the expected number of ordinary copies of `F`. -/
def expCount (n : ℕ) (p : ℝ) {V : Type} (F : SimpleGraph V) : ℝ :=
  gnpExpect n p (fun G => (copies G F : ℝ))

/-- `p_c(n,H) = inf {p ∈ [0,1] : P(N(G(n,p), H) > 0) ≥ 1/2}`.
The set is nonempty (`p = 1` belongs to it when `H` fits in `K_n`) and bounded below by `0`,
so `sInf` is a true infimum, not a junk value. -/
def pc (n : ℕ) {V : Type} (H : SimpleGraph V) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ≤ probContain n p H}

/-- `p_E(n,H) = inf {p ∈ [0,1] : E N(G(n,p), F) ≥ 1/2 for every subgraph F ⊆ H}`.
"Every subgraph" means every `F : H.Subgraph`, i.e. every vertex subset together with every
edge subset of `H` inside it, including the empty subgraph and the isolated vertices. Each
`F` is taken as the graph `F.coe` on its own vertex subtype. Non-emptiness and boundedness
below hold as for `pc`. -/
def pE (n : ℕ) {V : Type} (H : SimpleGraph V) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ F : H.Subgraph, (1 / 2 : ℝ) ≤ expCount n p F.coe}

/-- The number of edges `e(H)` of a finite graph, as `Nat.card` of its edge set. -/
def numEdges {V : Type} (H : SimpleGraph V) : ℕ :=
  Nat.card H.edgeSet

end Graphs

/-! ### Reading theorems -/

/-- The graph expectation threshold is at most the containment threshold (paragraph before
Theorem 1.1): `p_E(n,H) ≤ p_c(n,H)`. -/
theorem reading_pE_le_pc :
    ∀ (n : ℕ) {V : Type} [Fintype V] (H : SimpleGraph V),
      Fintype.card V ≤ n → 1 ≤ numEdges H →
        pE n H ≤ pc n H := by
  sorry

/-- Theorem 1.1, eq:stronger: for `n ≥ 2` and a finite simple graph `H` with `h = e(H) ≥ 1`
edges and at most `n` vertices,
`p_c(n,H) ≤ min {1, 2048 e^50 p_E(n,H) (1 + log_2 h)}`. -/
theorem reading_thm1_1_stronger :
    ∀ (n : ℕ), 2 ≤ n → ∀ {V : Type} [Fintype V] (H : SimpleGraph V),
      Fintype.card V ≤ n → 1 ≤ numEdges H →
        pc n H ≤
          min 1 (2048 * Real.exp 50 * pE n H *
            (1 + Real.logb 2 (numEdges H : ℝ))) := by
  sorry

/-- Theorem 1.1, "In particular": `p_c(n,H) ≤ 6144 e^50 p_E(n,H) log_2 n`. -/
theorem reading_thm1_1_in_particular :
    ∀ (n : ℕ), 2 ≤ n → ∀ {V : Type} [Fintype V] (H : SimpleGraph V),
      Fintype.card V ≤ n → 1 ≤ numEdges H →
        pc n H ≤ 6144 * Real.exp 50 * pE n H * Real.logb 2 (n : ℝ) := by
  sorry

end ReaderC

/-!
## Ambiguities and choices (Reader C, O98)

1. **Graphs.** Finite simple graphs are `SimpleGraph V` with `[Fintype V]` for the vertex type.
   `G(n,p)` is on `Fin n`, which plays the role of `[n] = {1, ..., n}`.
   `H` is any finite simple graph with `Fintype.card V ≤ n`, with `V` varying with `n`.
2. **Copies.** `N(G,F)` is `copies G F`: the number of subgraphs `S` of `G` with
   `S.coe ≃g F`. This counts ordinary copies (extra edges allowed). Finite `G` gives a finite
   set of subgraphs, so `Set.ncard` gives the count, not `0` for an infinite set.
3. **G(n,p).** Given as an explicit finite sum over edge sets `E` of `K_n` (the non-diagonal
   `Sym2` pairs in `Fin n`), weight `p^{|E|} (1-p)^{|K_n \ E|}`. The complement count uses
   `Finset` difference instead of natural subtraction.
4. **Probability and expectation.** `probContain` is the expectation of the indicator of
   `N(G,H) > 0`. `expCount` is the expectation of `N(G,F)`. Both are real numbers.
5. **p_c.** `sInf` over `{p ∈ [0,1] | one half ≤ P(...)}`. The set is nonempty (it contains `1`,
   since `H` has at most `n` vertices so it embeds in `K_n`, and then the probability is `1`) and
   bounded below by `0`, so `sInf` is the real infimum, not the empty-set junk value of `0`.
6. **p_E.** Same construction with "for every subgraph `F ⊆ H`". I take all `F : H.Subgraph`,
   including vertex subsets with no edges and the empty subgraph. The count is `expCount n p F.coe`,
   with `F.coe` the subgraph as a graph on its own vertex subtype. Non-emptiness: `p = 1`
   gives `expCount = copies` count, which is at least one for every subgraph `F` of `H`
   with at most `n` vertices. Bounded below by `0`.
7. **`e(H)`.** `numEdges H = Nat.card H.edgeSet`. `H` is finite, so this is the true number of
   edges (no junk from infinite cardinality).
8. **Theorem 1.1 hypotheses.** `n ≥ 2`, `e(H) ≥ 1` (`1 ≤ numEdges H`), and at most `n` vertices
   (`Fintype.card V ≤ n`). The `log_2 h` is `Real.logb 2 (h : ℝ)` with `h ≥ 1`, so it is
   well-defined.
9. **Constants.** `2048 * Real.exp 50` and `6144 * Real.exp 50`, with `min 1 (...)` for the
   stronger form. The "In particular" line is a separate theorem, with `log_2 n` as
   `Real.logb 2 n`.
10. **`p_E ≤ p_c`.** Separate theorem `reading_pE_le_pc`, as the paragraph before Theorem 1.1
    states it.
11. **Normalization remark.** The excerpt's remark that replacing "one half" by "one" changes the
    threshold by a factor between one and two is not formalized; it is commentary, not a claim.
-/
