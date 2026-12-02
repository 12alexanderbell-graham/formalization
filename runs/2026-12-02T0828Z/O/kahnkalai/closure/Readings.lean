import Mathlib

/-! Target O, run 2026-12-02T0828Z: readers A, B, C of kahnkalai, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0828Z/O/kahnkalai/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0828Z/O/kahnkalai/B/reading.lean

open Classical

noncomputable section
namespace ReaderB

/-- `N(G,F)`: number of subgraphs of `G` (vertex set and edge set) isomorphic to `F`. -/
def N {V W : Type} (G : SimpleGraph V) (F : SimpleGraph W) : ℕ :=
  Nat.card {s : G.Subgraph // Nonempty (s.coe ≃g F)}

/-- `N` is a count of a finite set when `V` is finite. -/
instance {V : Type} [Finite V] (G : SimpleGraph V) : Finite G.Subgraph := inferInstance

/-- Probability that `G(n,p)` equals the graph `G` on `Fin n`: `p^{e(G)} (1-p)^{#non-edges}`. -/
def weight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ G.edgeFinset.card * (1 - p) ^ Gᶜ.edgeFinset.card

/-- `P(N(G(n,p),H) > 0)` as an explicit finite sum over all graphs on `[n]`. -/
def probContains {W : Type} (n : ℕ) (p : ℝ) (H : SimpleGraph W) : ℝ :=
  ∑ G : SimpleGraph (Fin n), if 0 < N G H then weight n p G else 0

/-- `E N(G(n,p), F)` as an explicit finite sum. -/
def expCount {W : Type} (n : ℕ) (p : ℝ) (F : SimpleGraph W) : ℝ :=
  ∑ G : SimpleGraph (Fin n), weight n p G * (N G F : ℝ)

/-- `pc` is `p_c(n,H)`: the least `p ∈ [0,1]` with `P(N(G(n,p),H)>0) ≥ 1/2`. -/
def IsPc {W : Type} (n : ℕ) (H : SimpleGraph W) (pc : ℝ) : Prop :=
  IsLeast {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 1 / 2 ≤ probContains n p H} pc

/-- `pE` is `p_E(n,H)`: the least `p ∈ [0,1]` with `E N(G(n,p),F) ≥ 1/2` for every subgraph
`F ⊆ H` (all `F : H.Subgraph`, regarded as the graph `F.coe`). -/
def IsPE {W : Type} (n : ℕ) (H : SimpleGraph W) (pE : ℝ) : Prop :=
  IsLeast {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ F : H.Subgraph, 1 / 2 ≤ expCount n p F.coe} pE

/-- The excerpt's claim that both infima are attained (so `IsPc`, `IsPE` have witnesses). -/
theorem readingAttained {W : Type} [Fintype W] (n : ℕ) (H : SimpleGraph W)
    (hn : Fintype.card W ≤ n) (hH : 1 ≤ H.edgeFinset.card) :
    (∃ pc, IsPc n H pc) ∧ (∃ pE, IsPE n H pE) := sorry

/-- Single-edge constraint: `p_E(n,H) > 0`. -/
theorem readingPEpos {W : Type} [Fintype W] (n : ℕ) (H : SimpleGraph W)
    (hn : Fintype.card W ≤ n) (hH : 1 ≤ H.edgeFinset.card) (pE : ℝ) (h : IsPE n H pE) :
    0 < pE := sorry

/-- `p_E(n,H) ≤ p_c(n,H)`. -/
theorem readingPE_le_pc {W : Type} [Fintype W] (n : ℕ) (H : SimpleGraph W)
    (hn : Fintype.card W ≤ n) (hH : 1 ≤ H.edgeFinset.card) (pc pE : ℝ)
    (hc : IsPc n H pc) (hE : IsPE n H pE) : pE ≤ pc := sorry

/-- Theorem 1.1, (eq:stronger). `h = e(H)`; `log_2 h` is `Real.logb 2 h` (`h ≥ 1`). -/
theorem readingStronger (n : ℕ) (hn : 2 ≤ n) {W : Type} [Fintype W] (H : SimpleGraph W)
    (hW : Fintype.card W ≤ n) (hH : 1 ≤ H.edgeFinset.card) (pc pE : ℝ)
    (hc : IsPc n H pc) (hE : IsPE n H pE) :
    pc ≤ min 1 (2048 * Real.exp 1 ^ 50 * pE * (1 + Real.logb 2 (H.edgeFinset.card : ℝ))) :=
  sorry

/-- Theorem 1.1, "In particular". -/
theorem readingInParticular (n : ℕ) (hn : 2 ≤ n) {W : Type} [Fintype W] (H : SimpleGraph W)
    (hW : Fintype.card W ≤ n) (hH : 1 ≤ H.edgeFinset.card) (pc pE : ℝ)
    (hc : IsPc n H pc) (hE : IsPE n H pE) :
    pc ≤ 6144 * Real.exp 1 ^ 50 * pE * Real.logb 2 (n : ℝ) := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES (reader B)

1. Graphs: `SimpleGraph W` with `W : Type` and `Fintype W`, `Fintype.card W ≤ n` as "at most n
   vertices" (isolated vertices count). G ranges over `SimpleGraph (Fin n)`. `e(H)` is
   `H.edgeFinset.card` (classical decidability); `h ≥ 1` is `1 ≤ e(H)`.
2. N(G,F): `Nat.card` of `{s : G.Subgraph // Nonempty (s.coe ≃g F)}` (Subgraph = vertex subset plus
   edge subset, so isolated vertices matter and "additional edges between chosen vertices are
   allowed" since s need not be induced). The set is finite for finite V (instance checked by
   `Finite G.Subgraph`), so Nat.card is not a junk 0.
3. G(n,p): explicit finite sums over all graphs on `Fin n` with weight p^e (1-p)^(non-edges), the
   non-edges counted as `Gᶜ.edgeFinset.card` (no ℕ subtraction; Gᶜ has no loops). For p outside
   [0,1] weights are meaningless, but only p ∈ [0,1] is used. No measure theory/integrals used.
4. p_c, p_E: avoid sInf junk by `IsLeast` predicates; the theorems quantify over the least
   elements `pc`, `pE`. So they are vacuous if no least element exists; the excerpt asserts
   existence, recorded as `readingAttained` (sorry). `1/2` is real division of numerals (no 0 denominators).
5. "Every subgraph F ⊆ H": all `F : H.Subgraph` (any vertex subset of H, any edge subset), including
   the empty subgraph and edgeless ones with isolated vertices; the count uses `F.coe`. Edgeless
   ones have expected count ≥ 1/2 whenever the vertices fit in [n], so they don't change p_E when
   card W ≤ n; the choice of including isolated vertices in F follows from "subgraph".
6. Constants: `ee` = `Real.exp 1`; `ee^50 = Real.exp 1 ^ 50` (ℕ-power). `log_2 h` = `Real.logb 2 h` with
   h cast from ℕ, h ≥ 1; `log_2 n` likewise with n ≥ 2. min over reals. The "In particular"
   has the same hypotheses as eq:stronger (n ≥ 2, e(H) ≥ 1, ≤ n vertices).
7. The paper's "H may vary with n" is covered since n and H are both universally quantified.
-/

-- ===== reader C: runs/2026-12-02T0828Z/O/kahnkalai/C/reading.lean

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
