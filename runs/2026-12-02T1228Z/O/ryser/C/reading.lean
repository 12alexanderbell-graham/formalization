import Mathlib

/-!
Blind reading C of target O, family `ryser`: O108, counterexamples to Ryser's covering
conjecture (papers `covering.tex` and `balanced.tex`), including the monochromatic tree
cover corollaries.

Representation choices are listed in the comment block at the end of this file.
-/

namespace ReaderC

/-! ### Hypergraphs, covers, matchings -/

variable {α : Type} [DecidableEq α]

/-- The pairwise-disjointness of a family of edges. -/
def PairwiseDisj (M : Finset (Finset α)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

/-- `H` (with edge set `E`) is `r`-partite and `r`-uniform with disjoint parts `V_1, …, V_r`
(indexed by `Fin r`): the parts are pairwise disjoint, every edge has exactly one vertex in each
part, and every edge lies in the union of the parts. Empty parts are allowed (then there are no
edges at all). Isolated vertices are allowed: a vertex of a part may lie in no edge. -/
def IsRPartite (r : ℕ) (parts : Fin r → Finset α) (E : Finset (Finset α)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
  (∀ e ∈ E, ∀ i, (e ∩ parts i).card = 1) ∧
  (∀ e ∈ E, e ⊆ Finset.univ.biUnion parts) ∧
  (∀ e ∈ E, e.card = r)

/-- A vertex cover of `E`, as a set of vertices, meets every edge. -/
def IsVertexCover (E : Finset (Finset α)) (C : Finset α) : Prop :=
  ∀ e ∈ E, (e ∩ C).Nonempty

/-- `τ(H) = t` with vertex set `V`: the minimum size of a vertex cover contained in `V` is `t`.
The statement says the minimum exists and equals `t`, so no junk value of a minimum is used. -/
def HasCoveringNumber (V : Finset α) (E : Finset (Finset α)) (t : ℕ) : Prop :=
  (∃ C ∈ V.powerset, IsVertexCover E C ∧ C.card = t) ∧
  ∀ C ∈ V.powerset, IsVertexCover E C → t ≤ C.card

/-- `ν(H) = n`: the maximum number of pairwise disjoint edges is `n`. The statement says the
maximum exists and equals `n`. -/
def HasMatchingNumber (E : Finset (Finset α)) (n : ℕ) : Prop :=
  (∃ M ∈ E.powerset, PairwiseDisj M ∧ M.card = n) ∧
  ∀ M ∈ E.powerset, PairwiseDisj M → M.card ≤ n

/-- A hypergraph with at least one edge is intersecting when every two distinct edges meet. -/
def IsIntersecting (E : Finset (Finset α)) : Prop :=
  E.Nonempty ∧ ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).Nonempty

/-- Ryser's covering conjecture for all `r ≥ 2`: `τ(H) ≤ (r - 1) ν(H)` for every
`r`-partite `r`-uniform hypergraph. The subtraction `r - 1` is harmless because `r ≥ 2`. -/
def RyserConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (r : ℕ), 2 ≤ r →
    ∀ (parts : Fin r → Finset α) (E : Finset (Finset α)) (τ ν : ℕ),
      IsRPartite r parts E →
      HasCoveringNumber (Finset.univ.biUnion parts) E τ →
      HasMatchingNumber E ν →
      τ ≤ (r - 1) * ν

/-- Ryser's covering conjecture in its intersecting case: the same inequality, restricted to
intersecting hypergraphs. -/
def RyserIntersectingConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (r : ℕ), 2 ≤ r →
    ∀ (parts : Fin r → Finset α) (E : Finset (Finset α)) (τ ν : ℕ),
      IsRPartite r parts E → IsIntersecting E →
      HasCoveringNumber (Finset.univ.biUnion parts) E τ →
      HasMatchingNumber E ν →
      τ ≤ (r - 1) * ν

/-! ### Covering paper (`covering.tex`), Theorem 1.1 and "In particular" -/

/-- Theorem 1.1 of the covering paper: there is `s_0` such that for every prime `s ≥ s_0`
with `s ≡ 2 (mod 3)` there is `n_0(s) ≥ 3` such that for every odd `n ≥ n_0(s)`, with
`q = s^n`, there is a finite intersecting `(q+1)`-partite `(q+1)`-uniform hypergraph with
`τ(H) = q + 1`. -/
theorem reading_ryser_covering_thm11 :
    ∃ s0 : ℕ, ∀ s : ℕ, s.Prime → s0 ≤ s → s % 3 = 2 →
      ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, Odd n → n0 ≤ n →
        ∃ (α : Type) (_ : DecidableEq α) (parts : Fin (s ^ n + 1) → Finset α)
          (E : Finset (Finset α)),
          IsRPartite (s ^ n + 1) parts E ∧ IsIntersecting E ∧
          HasCoveringNumber (Finset.univ.biUnion parts) E (s ^ n + 1) := sorry

/-- The "In particular" sentence of the covering paper: the intersecting case of Ryser's
covering conjecture is false. -/
theorem reading_ryser_covering_in_particular : ¬ RyserIntersectingConjecture := sorry

/-! ### Balanced paper (`balanced.tex`), Theorem 1.1 -/

/-- Theorem 1.1 of the balanced paper: there is `q_0` such that for every prime `q ≥ q_0` there
is a finite intersecting `(q+1)`-partite `(q+1)`-uniform hypergraph `H` with
`|V_1| = ⋯ = |V_{q+1}| = q + 1`, `τ(H) = q + 1`, and every vertex belongs to an edge. -/
theorem reading_ryser_balanced_thm11 :
    ∃ q0 : ℕ, ∀ q : ℕ, q.Prime → q0 ≤ q →
      ∃ (α : Type) (_ : DecidableEq α) (parts : Fin (q + 1) → Finset α)
        (E : Finset (Finset α)),
        IsRPartite (q + 1) parts E ∧ IsIntersecting E ∧
        (∀ i, (parts i).card = q + 1) ∧
        HasCoveringNumber (Finset.univ.biUnion parts) E (q + 1) ∧
        ∀ v ∈ Finset.univ.biUnion parts, ∃ e ∈ E, v ∈ e := sorry

/-- The balanced paper's sentence "Since ν(H) = 1, this gives counterexamples": the balanced
hypergraphs have matching number one and covering number `q + 1 > (r-1) ν(H)`, so
Ryser's covering conjecture is false. -/
theorem reading_ryser_balanced_nu_one_counterexample :
    (∃ q0 : ℕ, ∀ q : ℕ, q.Prime → q0 ≤ q →
      ∃ (α : Type) (_ : DecidableEq α) (parts : Fin (q + 1) → Finset α)
        (E : Finset (Finset α)),
        IsRPartite (q + 1) parts E ∧ HasMatchingNumber E 1 ∧
        HasCoveringNumber (Finset.univ.biUnion parts) E (q + 1)) ∧
    ¬ RyserConjecture := sorry

/-! ### Monochromatic tree covers (corollaries of both papers) -/

/-- A colouring of the pairs of a finite vertex type `V` (the edges of the complete graph)
with `r` colours. Values on diagonal pairs `s(x, x)` are irrelevant. -/
abbrev Colouring (V : Type) (r : ℕ) : Type := Sym2 V → Fin r

/-- The colour-`i` graph of a colouring: `x` and `y` are adjacent when they are distinct and the
pair `{x, y}` has colour `i`. -/
def monoGraph {V : Type} {r : ℕ} (c : Colouring V r) (i : Fin r) : SimpleGraph V where
  Adj x y := x ≠ y ∧ c s(x, y) = i
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `S` carries a monochromatic tree of colour `i`: a spanning tree of `S` using only edges of
colour `i`. A singleton `S` is a tree. -/
def MonoTreeP {V : Type} {r : ℕ} (c : Colouring V r) (S : Finset V) (i : Fin r) : Prop :=
  ∃ T : SimpleGraph S, T.IsTree ∧ ∀ x y : S, T.Adj x y → c s(x.val, y.val) = i

/-- `S` carries a connected monochromatic subgraph of colour `i`. -/
def MonoConnP {V : Type} {r : ℕ} (c : Colouring V r) (S : Finset V) (i : Fin r) : Prop :=
  ∃ T : SimpleGraph S, T.Connected ∧ ∀ x y : S, T.Adj x y → c s(x.val, y.val) = i

/-- `S` is a maximal monochromatic component of colour `i`: it is the vertex set of a connected
component of the colour-`i` graph. -/
def MonoComponentP {V : Type} {r : ℕ} (c : Colouring V r) (S : Finset V) (i : Fin r) : Prop :=
  ∃ v : V, ∀ w : V, w ∈ S ↔ (monoGraph c i).Reachable v w

/-- `m` monochromatic sets (of the kind given by `P`, each with its colour) cover `V`. -/
def IsCoverBy {V : Type} {r : ℕ} (P : Finset V → Fin r → Prop) (m : ℕ) : Prop :=
  ∃ (S : Fin m → Finset V) (col : Fin m → Fin r),
    (∀ k, P (S k) (col k)) ∧ ∀ v : V, ∃ k, v ∈ S k

/-- The minimum number of monochromatic sets of the kind given by `P` needed to cover `V` is
exactly `m`: a cover with `m` sets exists, and no cover has fewer. -/
def MinCoverIs {V : Type} {r : ℕ} (P : Finset V → Fin r → Prop) (m : ℕ) : Prop :=
  IsCoverBy P m ∧ ∀ m' : ℕ, IsCoverBy P m' → m ≤ m'

/-- Covering-paper corollary (monochromatic tree covers): for every prime `s ≥ s_0` with
`s ≡ 2 (mod 3)` and every odd `n ≥ n_0(s)`, with `r = s^n + 1`, there is a finite complete graph
with an `r`-edge-colouring whose minimum number of monochromatic trees covering the vertices is
exactly `r`. The same minimum holds for connected monochromatic subgraphs and for maximal
monochromatic components. -/
theorem reading_ryser_covering_corollary :
    ∃ s0 : ℕ, ∀ s : ℕ, s.Prime → s0 ≤ s → s % 3 = 2 →
      ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, Odd n → n0 ≤ n →
        ∃ (V : Type) (_ : Fintype V) (c : Colouring V (s ^ n + 1)),
          MinCoverIs (MonoTreeP c) (s ^ n + 1) ∧
          MinCoverIs (MonoConnP c) (s ^ n + 1) ∧
          MinCoverIs (MonoComponentP c) (s ^ n + 1) := sorry

/-- Balanced-paper corollary (monochromatic tree covers): for every sufficiently large prime
`q` there is a finite complete graph with a `(q+1)`-edge-colouring whose vertices require exactly
`q + 1` monochromatic trees to cover. The same minimum holds for connected monochromatic
subgraphs. -/
theorem reading_ryser_balanced_corollary :
    ∃ q0 : ℕ, ∀ q : ℕ, q.Prime → q0 ≤ q →
      ∃ (V : Type) (_ : Fintype V) (c : Colouring V (q + 1)),
        MinCoverIs (MonoTreeP c) (q + 1) ∧
        MinCoverIs (MonoConnP c) (q + 1) := sorry

/- Comment block: ambiguities and choices

* Hypergraph: a finite hypergraph is a finite set `E : Finset (Finset α)` of edges, with
  its vertex set given as a `Finset α` or as the union of the parts. Both are finite by
  construction. `α` ranges over all types, with `DecidableEq α`.
* `r`-partite `r`-uniform (`IsRPartite`): parts `V_1, …, V_r` indexed by `Fin r`, pairwise
  disjoint; each edge has exactly one vertex in each part; each edge lies in the union of the
  parts; each edge has `r` vertices (uniformity, which follows from the other clauses but is
  stated for clarity).
* Empty parts are allowed: an empty part forces `E` to be empty (exactly one vertex from the
  empty part is impossible), so no junk edge arises. Isolated vertices are allowed: a vertex
  of a part lying in no edge is permitted. The balanced paper's "exactly `q+1` nonisolated
  vertices" is not separately formalized beyond "every vertex belongs to an edge" in
  `reading_ryser_balanced_thm11`, which is the text's own statement.
* Vertex cover: a set `C` meeting every edge. `τ(H)` is the minimum size of a vertex cover
  contained in the vertex set. `HasCoveringNumber V E t` says the minimum exists and equals
  `t` (no junk value of `sInf` on an empty set and no use of `Nat.find`).
* Matching number: `HasMatchingNumber E n` says the maximum number of pairwise disjoint
  edges is `n`, with the maximum attained and bounding all others. The empty matching is
  pairwise disjoint, so the family of matchings is never empty, and no junk `sSup` is used.
* Intersecting: "a nonempty hypergraph is intersecting when every two distinct edges meet"
  (`IsIntersecting`, requiring `E.Nonempty`).
* Ryser's covering conjecture (eq:ryser): `τ(H) ≤ (r-1) ν(H)` for all `r ≥ 2`. It is
  quantified over all types `α` and all `r`-partite hypergraphs (`RyserConjecture`). The
  intersecting case is `RyserIntersectingConjecture`. The natural-number subtraction `r - 1` is
  harmless because `r ≥ 2`.
* Covering-paper Theorem 1.1: `s_0` and `n_0(s) ≥ 3` are existentially quantified in the
  order of the text. `q = s^n` is written as `s ^ n + 1` for `q + 1`. "Odd `n`" means
  `Odd n`. The hypergraph is given over a finite type `α` with parts `Fin (s^n+1)`.
* Balanced-paper Theorem 1.1: `q_0` is existential, `q` is prime, the parts all have
  cardinality `q + 1`, `τ(H) = q + 1`, and every vertex lies in an edge.
* "Since ν(H) = 1, this gives counterexamples": split into the matching-number statement with
  `HasMatchingNumber E 1` for the balanced hypergraphs and the conclusion `¬ RyserConjecture`.
  The text's inference is the arithmetic `q + 1 > (r - 1) · 1` with `r = q + 1`.
* Colourings: `Colouring V r` is `Sym2 V → Fin r`, so every pair, including diagonal pairs
  `s(x,x)`, receives a colour, but diagonal pairs are never edges of the graph, so this is
  harmless. The "finite simple complete graph" is the vertex type `V` with `Fintype V`, and
  its edges are all pairs of distinct vertices.
* Monochromatic trees: a monochromatic tree of colour `i` is a set `S` of vertices with a
  spanning tree of `S` (as `SimpleGraph S`, using `IsTree`) whose edges all have colour `i`.
  Singleton trees are allowed: a one-vertex `S` is a tree. Overlapping trees are allowed, since
  the cover is a family `Fin m → Finset V` whose sets need not be disjoint.
* Monochromatic tree cover number: `MinCoverIs P m` means a cover by `m` sets of kind `P`
  exists, and no cover has fewer. This is the "minimum number covering the vertices", with no
  junk value.
* Connected monochromatic subgraphs: `MonoConnP` uses `SimpleGraph.Connected` on `S`. A singleton
  is connected.
* Maximal monochromatic components: `MonoComponentP` says `S` is the vertex set of a connected
  component of the colour-`i` graph `monoGraph c i`. The text's "maximal monochromatic
  components" is read as these.
* Missing from the excerpts: the body of the covering and balanced papers (only the
  abstracts, the introductions and the theorems and corollaries are given), and the
  text's "Gyárfás's conjecture" discussion, which is not a theorem and is not formalized.
-/

end ReaderC
