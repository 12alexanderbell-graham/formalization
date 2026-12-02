import Mathlib

/-!
# Reader A: blind reading of O98, "The second Kahn–Kalai conjecture"

Ordinary copy counts `N(G, F)`, the binomial random graph `G(n, p)` written as explicit finite sums
over all graphs on `[n]`, the containment threshold `p_c(n, H)`, the graph expectation threshold
`p_E(n, H)`, the inequality `p_E ≤ p_c`, Theorem 1.1 and its "In particular".
-/

open Real

namespace ReaderA

/-- `N(G, F)`: the number of subgraphs of `G` (pairs of a vertex set and an edge set) that are
isomorphic to `F`.  Additional edges of `G` between the chosen vertices are allowed. The type of
subgraphs of a graph on `Fin n` is finite, so `Nat.card` is the true cardinality. -/
noncomputable def copyCount {n : ℕ} (G : SimpleGraph (Fin n)) {W : Type} (F : SimpleGraph W) : ℕ :=
  Nat.card {G' : G.Subgraph // Nonempty (F ≃g G'.coe)}

/-- `e(H)`, the number of edges of a finite simple graph (finite, so `Nat.card` is genuine). -/
noncomputable def numEdges {V : Type} (H : SimpleGraph V) : ℕ :=
  Nat.card H.edgeSet

/-- Probability that `G(n, p)` equals the graph `G` on `[n]`: each of the `n choose 2` possible
edges is present independently with probability `p`, so this is
`p ^ e(G) * (1 - p) ^ (number of non-edges of G)`. -/
noncomputable def gnpWeight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ Nat.card G.edgeSet * (1 - p) ^ Nat.card Gᶜ.edgeSet

/-- `P(N(G(n,p), F) > 0)` as a finite sum over all graphs on `[n]`. -/
noncomputable def probContains (n : ℕ) (p : ℝ) {W : Type} (F : SimpleGraph W) : ℝ :=
  ∑ G : SimpleGraph (Fin n), if 0 < copyCount G F then gnpWeight n p G else 0

/-- `E N(G(n,p), F)` as a finite sum over all graphs on `[n]`. -/
noncomputable def expCount (n : ℕ) (p : ℝ) {W : Type} (F : SimpleGraph W) : ℝ :=
  ∑ G : SimpleGraph (Fin n), gnpWeight n p G * (copyCount G F : ℝ)

/-- `p_c(n, H) = inf { p ∈ [0,1] : P(N(G(n,p), H) > 0) ≥ 1/2 }` (a set of reals bounded below by
`0`; it is nonempty, containing `p = 1`, whenever `H` has at most `n` vertices). -/
noncomputable def pc (n : ℕ) {V : Type} (H : SimpleGraph V) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ≤ probContains n p H}

/-- `p_E(n, H) = inf { p ∈ [0,1] : E N(G(n,p), F) ≥ 1/2 for every subgraph F ⊆ H }`, where `F`
ranges over all subgraphs of `H` (every vertex subset with every edge subset among them, including
the empty subgraph and subgraphs with isolated vertices), each viewed as a graph on its own
vertex set. -/
noncomputable def pE (n : ℕ) {V : Type} (H : SimpleGraph V) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ F : H.Subgraph, (1 / 2 : ℝ) ≤ expCount n p F.coe}

/-- "Thus `p_E(n,H) ≤ p_c(n,H)`", for a graph `H` with at least one edge and at most `n` vertices. -/
theorem reading_pE_le_pc (n : ℕ) {V : Type} [Fintype V] (H : SimpleGraph V)
    (hH : 1 ≤ numEdges H) (hV : Fintype.card V ≤ n) :
    pE n H ≤ pc n H := sorry

/-- Theorem 1.1, (eq:stronger): for `n ≥ 2` and `H` with `h = e(H) ≥ 1` edges and at most `n`
vertices, `p_c(n,H) ≤ min{1, 2048 e^50 p_E(n,H) (1 + log₂ h)}`. -/
theorem reading_thm_1_1 (n : ℕ) (hn : 2 ≤ n) {V : Type} [Fintype V] (H : SimpleGraph V)
    (hH : 1 ≤ numEdges H) (hV : Fintype.card V ≤ n) :
    pc n H ≤ min 1 (2048 * exp 50 * pE n H * (1 + logb 2 (numEdges H : ℝ))) := sorry

/-- Theorem 1.1, "In particular": `p_c(n,H) ≤ 6144 e^50 p_E(n,H) log₂ n`, same hypotheses. -/
theorem reading_thm_1_1_in_particular (n : ℕ) (hn : 2 ≤ n) {V : Type} [Fintype V]
    (H : SimpleGraph V) (hH : 1 ≤ numEdges H) (hV : Fintype.card V ≤ n) :
    pc n H ≤ 6144 * exp 50 * pE n H * logb 2 (n : ℝ) := sorry

end ReaderA

/-
Ambiguities and choices.

1. Graphs. A finite simple graph `H` is `SimpleGraph V` with `[Fintype V]`, `V : Type`; "at most
   n vertices" is `Fintype.card V ≤ n`; `e(H)` is `Nat.card H.edgeSet` (finite, so no junk).
   Graphs `G` on `[n] = {1,…,n}` are `SimpleGraph (Fin n)`; the vertex labels are `0,…,n-1`, a
   relabelling that changes no count or probability.

2. N(G, F) counts `G.Subgraph`s `G'` (a vertex set together with an edge set inside it) for which
   the graph `G'.coe` on `G'.verts` is isomorphic to `F`. This is "the number of subgraphs of G
   isomorphic to F", with extra edges of `G` among the chosen vertices allowed. Copies are counted
   as subgraphs, not as injective maps (no division by automorphisms). The count is a `Nat.card`
   of a finite type (Mathlib has `Finite G.Subgraph`), so it is never the infinite-type junk 0.

3. G(n, p) is written as explicit finite sums over all `2^(n choose 2)` graphs on `Fin n`, with
   weight `p^{e(G)} (1-p)^{e(Gᶜ)}`; the complement's edges are exactly the absent pairs, so the
   exponent is `(n choose 2) - e(G)` without natural-number subtraction. Only `p ∈ [0,1]` enters the
   thresholds. Probability of `N > 0` and the expectation are the corresponding finite sums.

4. Infima. `p_c` and `p_E` are `sInf` of subsets of `[0,1]`, so the sets are bounded below; they
   are nonempty (they contain `p = 1`: `K_n` contains every graph with at most `n` vertices) under
   the hypotheses of every theorem stated, so `sInf` is the genuine infimum (the paper notes they are
   attained). Outside those hypotheses (e.g. `H` with more than `n` vertices) the set for `p_c`
   would be empty and the value junk `0`; no theorem uses that case.

5. "Every subgraph F ⊆ H": all `H.Subgraph`s, i.e. every vertex subset of `H` with every subset of
   the edges inside it, including the empty subgraph and those with isolated vertices (their
   constraints hold automatically when `|V(H)| ≤ n`, since then `E N ≥ 1`). Each F is regarded as a
   graph on its own vertex set (`F.coe`) and its copies in `G(n,p)` are counted as in item 2.
   Constraint "≥ 1/2" is `(1/2 : ℝ) ≤ …`.

6. Theorem 1.1. `log₂ h` is `Real.logb 2 h` with `h = e(H) ≥ 1` (positive argument); `log₂ n` is
   `Real.logb 2 n` with `n ≥ 2`; `e^50` is `Real.exp 50`. The "In particular" is a separate theorem
   with the same hypotheses. The hypotheses of the `p_E ≤ p_c` statement follow the paragraph
   before it ("a graph H with at least one edge and at most n vertices"); `n ≥ 2` is not assumed
   there (it is forced by an edge on at most n vertices anyway).
-/
