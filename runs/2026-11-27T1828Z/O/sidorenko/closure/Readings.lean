import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of sidorenko, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-11-27T1828Z/O/sidorenko/A/reading.lean

/-!
# Reader A: Sidorenko counterexample (O67), blind reading

Theorem 1.1, Corollary "Amplification and injective supersaturation" and Corollary
"Failure of the forcing conjecture", stated as literally as possible from the excerpt.
Graphs are `SimpleGraph` values used only as carriers of a symmetric loopless adjacency
relation; every graph quantity (edge set, homomorphism counts, densities, bipartiteness,
connectivity, cycles, graphons) is defined below from the text.
-/

namespace ReaderA

open MeasureTheory Filter Topology

/-! ## Graph quantities, as the introduction defines them -/

section Quantities

variable {V W : Type}

/-- The edge set `E(G)`: unordered pairs `{u, v}` with `u ~ v`. -/
def edges (G : SimpleGraph V) : Set (Sym2 V) :=
  {e | ∃ u v, G.Adj u v ∧ e = s(u, v)}

/-- `|E(G)|`. -/
noncomputable def numEdges (G : SimpleGraph V) : ℕ := Nat.card (edges G)

/-- `Hom(H,G)`: the number of all edge-preserving maps `V(H) → V(G)`, injective or not. -/
noncomputable def homCount (H : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card {f : V → W // ∀ a b, H.Adj a b → G.Adj (f a) (f b)}

/-- `Inj(H,G)`: the number of injective edge-preserving maps `V(H) → V(G)`. -/
noncomputable def injCount (H : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card {f : V → W // Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)}

/-- `t(H,G) = Hom(H,G) / |V(G)|^{|V(H)|}` (used only when `V(G)` is finite and nonempty). -/
noncomputable def tDens (H : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (homCount H G : ℝ) / (Nat.card W : ℝ) ^ (Nat.card V)

/-- `p(G) = 2|E(G)| / |V(G)|^2` (used only when `V(G)` is finite and nonempty). -/
noncomputable def pDens (G : SimpleGraph W) : ℝ :=
  2 * (numEdges G : ℝ) / (Nat.card W : ℝ) ^ 2

/-- Bipartite: the vertices split into two classes with no edge inside either class. -/
def IsBipartiteGraph (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S)

/-- Connected: nonempty, and any two vertices are joined by a chain of edges. -/
def IsConnectedGraph (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ u v, Relation.ReflTransGen G.Adj u v

/-- Contains a cycle: there are `n ≥ 3` distinct vertices `c 0, …, c (n-1)` with
`c i ~ c (i+1)` cyclically. -/
def ContainsCycle (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ c : Fin n → V, Function.Injective c ∧
    ∀ i : Fin n, G.Adj (c i) (c (finRotate n i))

end Quantities

/-! ## The table of faces, as data -/

/-- Column "Points" `(i₁, i₂, i₃)` of the table, row `j`. -/
def facePoints : Fin 22 → Fin 3 → Fin 13 :=
  ![![0, 1, 3], ![0, 1, 9], ![0, 2, 3], ![0, 2, 9], ![1, 3, 10], ![1, 7, 10],
    ![1, 7, 12], ![1, 9, 12], ![2, 3, 4], ![2, 4, 9], ![3, 4, 11], ![3, 10, 11],
    ![4, 8, 9], ![4, 8, 11], ![5, 6, 7], ![5, 6, 11], ![5, 7, 10], ![5, 10, 11],
    ![6, 7, 12], ![6, 8, 11], ![6, 8, 12], ![8, 9, 12]]

/-- Column "Opposite face" `(j₁₂, j₁₃, j₂₃)` of the table, row `j`. -/
def oppositeFace : Fin 22 → Fin 3 → Fin 22 :=
  ![![1, 2, 4], ![0, 3, 7], ![3, 0, 8], ![2, 1, 9], ![0, 5, 11], ![6, 4, 16],
    ![5, 7, 18], ![1, 6, 21], ![2, 9, 10], ![8, 3, 12], ![8, 11, 13], ![4, 10, 17],
    ![13, 9, 21], ![12, 10, 19], ![15, 16, 18], ![14, 17, 19], ![14, 17, 5], ![16, 15, 11],
    ![14, 20, 6], ![20, 15, 13], ![19, 18, 21], ![12, 20, 7]]

/-- Column "Bits" of the table, row `j`, bit positions read from left to right. -/
def faceBits : Fin 22 → Fin 3 → Fin 2 :=
  ![![0, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 0, 1], ![0, 0, 0],
    ![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![1, 0, 0], ![1, 1, 1], ![1, 0, 1],
    ![1, 0, 1], ![0, 1, 1], ![0, 0, 0], ![1, 1, 0], ![0, 1, 0], ![1, 1, 1],
    ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 1, 1]]

/-- The face `j` as a subset of `I = {0, …, 12}`. -/
def face (j : Fin 22) : Finset (Fin 13) := Finset.univ.image (facePoints j)

/-- The pair `{i_a, i_b}` indexed by column `k` of "Opposite face":
`k = 0 ↦ {i₁,i₂}`, `k = 1 ↦ {i₁,i₃}`, `k = 2 ↦ {i₂,i₃}`. -/
def facePair (j : Fin 22) : Fin 3 → Finset (Fin 13) :=
  ![{facePoints j 0, facePoints j 1}, {facePoints j 0, facePoints j 2},
    {facePoints j 1, facePoints j 2}]

/-- The incidence graph `H = (I ⊔ J, 𝒞)`, `𝒞 = {(i,j) : i ∈ j}`; the copies of `I` and `J`
are distinct (`Sum.inl` and `Sum.inr`). -/
def H : SimpleGraph (Fin 13 ⊕ Fin 22) where
  Adj a b := match a, b with
    | .inl i, .inr j => i ∈ face j
    | .inr j, .inl i => i ∈ face j
    | _, _ => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp_all⟩
  loopless := ⟨by
    intro a
    cases a <;> simp⟩

/-- The complete graph `K₂`. -/
def K2 : SimpleGraph (Fin 2) where
  Adj a b := a ≠ b
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Caption of the table: `j_ab` is the other face containing `{i_a, i_b}`. -/
theorem reading_table_caption :
    ∀ j : Fin 22, ∀ k : Fin 3,
      oppositeFace j k ≠ j ∧ facePair j k ⊆ face (oppositeFace j k) ∧
      ∀ j' : Fin 22, facePair j k ⊆ face j' → j' = j ∨ j' = oppositeFace j k := sorry

/-! ## Theorem 1.1 -/

/-- Theorem 1.1. `H` is the incidence graph of 22 triples on 13 points; it is bipartite with
35 vertices and 66 edges; and there is a finite simple undirected graph `G` (with `|V(G)| ≥ 1`)
with at least one edge such that `t(H,G) < p(G)^66`. -/
theorem reading_theorem_1_1 :
    (∀ j : Fin 22, (face j).card = 3) ∧
    IsBipartiteGraph H ∧
    Nat.card (Fin 13 ⊕ Fin 22) = 35 ∧
    numEdges H = 66 ∧
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      Nonempty V ∧ 1 ≤ numEdges G ∧ tDens H G < pDens G ^ 66 := sorry

/-! ## Corollary (Amplification and injective supersaturation) -/

/-- Corollary, part (i). -/
theorem reading_corollary_amplification_i :
    ∀ c : ℝ, 0 < c →
      ∃ (V : Type) (_ : Finite V) (F : SimpleGraph V),
        Nonempty V ∧ 0 < pDens F ∧ tDens H F < c * pDens F ^ 66 := sorry

/-- `d = |E(F)| / binom(n,2)` for a graph on `n` vertices. -/
noncomputable def edgeDensityBinom {n : ℕ} (F : SimpleGraph (Fin n)) : ℝ :=
  (numEdges F : ℝ) / (n.choose 2 : ℝ)

/-- Corollary, part (ii). The graphs `F_s` have vertex set `Fin (n s)`, so their order is
`n s`; `(n)_35` is the falling factorial `n.descFactorial 35`. -/
theorem reading_corollary_amplification_ii :
    ∃ pStar : ℝ, pStar ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ δStar : ℝ, 0 < δStar ∧
      ∃ (n : ℕ → ℕ) (F : (s : ℕ) → SimpleGraph (Fin (n s))),
        Tendsto n atTop atTop ∧
        Tendsto (fun s => edgeDensityBinom (F s)) atTop (𝓝 pStar) ∧
        ∀ᶠ s in atTop,
          (injCount H (F s) : ℝ) ≤
            (1 - δStar) * ((n s).descFactorial 35 : ℝ) * edgeDensityBinom (F s) ^ 66 := sorry

/-! ## Forcing -/

/-- `F` (with `m = |E(F)|` edges) is `p`-forcing: every sequence of finite simple graphs `G_n`
with `|V(G_n)| → ∞`, `p(G_n) → p`, `t(F,G_n) → p^m` is quasirandom of density `p`, i.e.
`t(J,G_n) → p^{|E(J)|}` for every fixed finite simple graph `J`. -/
def IsPForcing {V : Type} (F : SimpleGraph V) (p : ℝ) : Prop :=
  ∀ (N : ℕ → ℕ) (G : (n : ℕ) → SimpleGraph (Fin (N n))),
    Tendsto N atTop atTop →
    Tendsto (fun n => pDens (G n)) atTop (𝓝 p) →
    Tendsto (fun n => tDens F (G n)) atTop (𝓝 (p ^ numEdges F)) →
    ∀ (k : ℕ) (J : SimpleGraph (Fin k)),
      Tendsto (fun n => tDens J (G n)) atTop (𝓝 (p ^ numEdges J))

/-- `F` is forcing: `p`-forcing for every `p ∈ (0,1)`. -/
def IsForcing {V : Type} (F : SimpleGraph V) : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, IsPForcing F p

/-- A graphon on `[0,1]`: a measurable symmetric `[0,1]`-valued kernel; only its values on
`[0,1]²` matter. -/
structure Graphon where
  W : ℝ → ℝ → ℝ
  measurable : Measurable (Function.uncurry W)
  symm : ∀ x y, W x y = W y x
  mem_Icc : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1

/-- `t(F,W) = 𝔼 ∏_{uv ∈ E(F)} W(X_u, X_v)` with `X_v` independent uniform on `[0,1]`:
the integral over the cube `[0,1]^{V(F)}` (Lebesgue measure, total mass 1). -/
noncomputable def tGraphon {V : Type} [Fintype V] (F : SimpleGraph V) (W : Graphon) : ℝ :=
  ∫ x in Set.univ.pi (fun _ : V => Set.Icc (0 : ℝ) 1),
    ∏ᶠ e ∈ edges F, Sym2.lift ⟨fun u v => W.W (x u) (x v), fun _ _ => W.symm _ _⟩ e

/-- Nonconstant graphon: not almost-everywhere equal on `[0,1]²` to a constant. -/
def Graphon.Nonconstant (W : Graphon) : Prop :=
  ¬ ∃ c : ℝ, ∀ᵐ z ∂(volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)),
    W.W z.1 z.2 = c

/-- Corollary (Failure of the forcing conjecture). `H` is connected, bipartite, contains a
cycle; there are `p ∈ (0,1)` and a nonconstant graphon `W` with `t(K₂,W) = p`,
`t(H,W) = p^66`; consequently `H` is not `p`-forcing at this `p`, and not forcing. -/
theorem reading_corollary_forcing :
    IsConnectedGraph H ∧ IsBipartiteGraph H ∧ ContainsCycle H ∧
    (∃ p ∈ Set.Ioo (0 : ℝ) 1, ∃ W : Graphon,
      W.Nonconstant ∧ tGraphon K2 W = p ∧ tGraphon H W = p ^ 66 ∧ ¬ IsPForcing H p) ∧
    ¬ IsForcing H := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES

1. Graph carrier. "Finite simple undirected graph" is a `SimpleGraph V` (symmetric loopless
   relation) on a type `V` with `Finite V`. No Mathlib graph notion beyond the carrier is used:
   edges, Hom, Inj, t, p, bipartite, connected, cycle are defined above from the text.
   The host `G` in Theorem 1.1 and `F` in Corollary (i) are quantified over `V : Type` with
   `Finite V`; the sequences in Corollary (ii) and in the definition of p-forcing use vertex
   types `Fin (N n)` (every finite graph is isomorphic to one on `Fin n`, and all quantities
   are isomorphism invariant), and the test graphs `J` range over graphs on `Fin k`.

2. Edges. `E(G)` is the set of unordered pairs `s(u,v)` (Sym2) with `u ~ v`; `|E(G)|` is its
   `Nat.card`, finite because `V` is finite. Hom counts all maps `f : V(H) → V(G)` with
   `a ~ b → f a ~ f b`, including noninjective ones, as the text says; Inj adds injectivity.

3. Junk values. `t` and `p` divide by a power of `Nat.card V(G)`. The text assumes
   `|V(G)| ≥ 1`; every statement adds `Nonempty V` (with `Finite V` so `Nat.card` is the
   true cardinality), so no division by zero occurs for the hosts in Theorem 1.1 and
   Corollary (i). In Corollary (ii), `d_s = |E(F_s)| / binom(n_s, 2)` would be a junk zero
   when `n_s < 2`; since `n_s → ∞`, this happens for finitely many `s` only, and both
   `d_s → p_*` and the "sufficiently large s" inequality only concern a tail, so the junk
   values are irrelevant. Same for `t(·, G_n)`, `p(G_n)` with `|V(G_n)| = 0` in the definition
   of p-forcing (eventually `|V(G_n)| ≥ 1`). No ℕ subtraction: `(n)_35` is
   `Nat.descFactorial n 35`, a product, and `1 - δ_*` is real.

4. Theorem 1.1 content. Besides the existence of `G`, I include as conjuncts the stated facts
   that each face is a triple (card 3 as a subset of 13 points), that `H` is bipartite, has 35
   vertices (`Nat.card (Fin 13 ⊕ Fin 22)`) and 66 edges. "At least one edge" is
   `1 ≤ numEdges G`.

5. The table. All three columns are entered as data (`facePoints`, `oppositeFace`,
   `faceBits`). Bits are not used by any claim (the excerpt does not say what they mean).
   The caption "j_ab is the other face containing {i_a,i_b}" is stated separately as
   `reading_table_caption`, read as: `j_ab ≠ j`, the pair lies in `j_ab`, and `j`, `j_ab` are
   the only faces containing it. Column order `j₁₂, j₁₃, j₂₃` matches `k = 0, 1, 2`.

6. Incidence graph. Vertex type `Fin 13 ⊕ Fin 22`: the copies of I and J are distinct, as the
   text demands. `inl i ~ inr j` iff `i ∈ face j` (and symmetrically); no other adjacencies.

7. Corollary (ii): `p_* ∈ (0,1)`, `δ_* > 0`, `n_s → ∞` as natural numbers (`Tendsto n atTop
   atTop`), `d_s → p_*`, and `∀ᶠ s in atTop` for "all sufficiently large s". The index `s`
   ranges over ℕ.

8. Graphons. "A symmetric [0,1]-valued kernel on a probability space", identified with its
   step graphon on [0,1]: I take a graphon to be a measurable symmetric function
   `ℝ → ℝ → ℝ` with values in [0,1] everywhere; only values on [0,1]^2 enter. `t(F,W)` is the
   Lebesgue integral over the cube `[0,1]^{V(F)}` (which has measure 1, so this is the
   expectation over independent uniform samples) of the product over edges; the edge factor
   `W(x_u,x_v)` is well defined on unordered pairs by symmetry (`Sym2.lift`). The integrand
   is measurable and bounded by 1 on a set of finite measure, hence integrable: no junk
   integral. The `finprod` is over a finite set (V finite), so it is the genuine product.
   `t(K₂,W)` is then `∫∫_{[0,1]^2} W`, matching `t(K₂,W) = 𝔼 W`.

9. "Nonconstant graphon": read as not a.e. equal to a constant on [0,1]^2 (graphons are
   determined up to null sets; a pointwise reading would be trivially satisfiable by
   changing a constant graphon on a null set). This is the stronger of the two readings.

10. Forcing definitions: as in the text, with `m = |E(F)|`, `|V(G_n)| → ∞`, `p(G_n) → p`,
   `t(F,G_n) → p^m` implying `t(J,G_n) → p^{|E(J)|}` for all finite simple `J`. Forcing is
   p-forcing for all `p ∈ (0,1)`. The corollary states the existence of `p, W` and that `H`
   is not p-forcing for that same `p`, and not forcing; plus the stated facts that `H` is
   connected, bipartite and contains a cycle (a cycle: `n ≥ 3` distinct vertices cyclically
   adjacent).

11. The excerpt does not contain the proofs or the host graph; nothing about them is encoded.
-/

-- ===== reader B: runs/2026-11-27T1828Z/O/sidorenko/B/reading.lean

open MeasureTheory Filter Topology

namespace ReaderB

/-! ## The table of 22 faces on 13 points -/

/-- Face `j` of the table (columns `i₁ i₂ i₃`), as a three-element set of points `0..12`.
The columns "Opposite face" and "Bits" of the table are derived data and are not used. -/
def faces : Fin 22 → Finset (Fin 13) :=
  ![{0, 1, 3}, {0, 1, 9}, {0, 2, 3}, {0, 2, 9}, {1, 3, 10}, {1, 7, 10}, {1, 7, 12},
    {1, 9, 12}, {2, 3, 4}, {2, 4, 9}, {3, 4, 11}, {3, 10, 11}, {4, 8, 9}, {4, 8, 11},
    {5, 6, 7}, {5, 6, 11}, {5, 7, 10}, {5, 10, 11}, {6, 7, 12}, {6, 8, 11}, {6, 8, 12},
    {8, 9, 12}]

/-- The incidence graph `H` on the disjoint union `I ⊕ J` (points `inl i`, faces `inr j`):
`inl i` is adjacent to `inr j` exactly when `i ∈ faces j`. -/
def H : SimpleGraph (Fin 13 ⊕ Fin 22) :=
  SimpleGraph.fromRel fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ i ∈ faces j

/-! ## Densities on finite simple graphs -/

/-- `Hom(H,G)`: the number of all edge-preserving maps (non-injective ones included). -/
noncomputable def hom {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W) : ℕ :=
  Nat.card (A →g B)

/-- Number of injective edge-preserving maps, `Inj(H,F)`. -/
noncomputable def inj {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W) : ℕ :=
  Nat.card {f : A →g B // Function.Injective f}

/-- `t(H,G) = Hom(H,G) / |V(G)|^{|V(H)|}` (meaningful when `G` has a vertex). -/
noncomputable def tDens {V W : Type} [Fintype V] [Fintype W]
    (A : SimpleGraph V) (B : SimpleGraph W) : ℝ :=
  (hom A B : ℝ) / (Fintype.card W : ℝ) ^ Fintype.card V

/-- `p(G) = 2|E(G)| / |V(G)|^2` (meaningful when `G` has a vertex). -/
noncomputable def pDens {W : Type} [Fintype W] (B : SimpleGraph W) : ℝ :=
  2 * (Nat.card B.edgeSet : ℝ) / (Fintype.card W : ℝ) ^ 2

/-! ## Theorem 1.1 -/

theorem readingH_vertices : Nat.card (Fin 13 ⊕ Fin 22) = 35 := sorry

theorem readingH_edges : Nat.card H.edgeSet = 66 := sorry

theorem readingH_bipartite : H.Colorable 2 := sorry

/-- Theorem 1.1: `H` has 35 vertices and 66 edges, is bipartite, and there is a finite simple graph
`G` (on `Fin n`, `n ≥ 1`) with at least one edge and `t(H,G) < p(G)^66`. -/
theorem readingSidorenko :
    Nat.card (Fin 13 ⊕ Fin 22) = 35 ∧ Nat.card H.edgeSet = 66 ∧ H.Colorable 2 ∧
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n ∧ G.edgeSet.Nonempty ∧
      tDens H G < pDens G ^ 66 := sorry

/-- Corollary 1.2 (i): amplification. -/
theorem readingAmplification :
    ∀ c : ℝ, 0 < c → ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      0 < pDens F ∧ tDens H F < c * pDens F ^ 66 := sorry

/-- Corollary 1.2 (ii): injective supersaturation fails. `d_s = |E(F_s)| / C(n_s,2)`,
`(n)_35` is the falling factorial `Nat.descFactorial n 35`. -/
theorem readingInjective :
    ∃ (pStar δ : ℝ), pStar ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < δ ∧
      ∃ (n : ℕ → ℕ) (F : ∀ s, SimpleGraph (Fin (n s))),
        Tendsto n atTop atTop ∧
        Tendsto (fun s => (Nat.card (F s).edgeSet : ℝ) / (Nat.choose (n s) 2 : ℝ))
          atTop (𝓝 pStar) ∧
        ∀ᶠ s in atTop,
          (inj H (F s) : ℝ) ≤
            (1 - δ) * ((n s).descFactorial 35 : ℝ) *
              ((Nat.card (F s).edgeSet : ℝ) / (Nat.choose (n s) 2 : ℝ)) ^ 66 := sorry

/-! ## Graphons and forcing -/

/-- A graphon on the unit interval with Lebesgue measure: a measurable symmetric function
to `[0,1]`. (The finite probability kernel of the paper is identified with its step graphon.) -/
structure Graphon where
  toFun : unitInterval → unitInterval → ℝ
  measurable : Measurable fun q : unitInterval × unitInterval => toFun q.1 q.2
  symm : ∀ x y, toFun x y = toFun y x
  nonneg : ∀ x y, 0 ≤ toFun x y
  le_one : ∀ x y, toFun x y ≤ 1

/-- `t(F,W) = E ∏_{uv ∈ E(F)} W(X_u, X_v)` with independent uniform `X_v`. The product over
the finite edge set is a `finprod` (equal to the ordinary finite product); the integrand is a
bounded measurable function on a probability space, hence integrable, so `∫` has no junk value. -/
noncomputable def tKernel {V : Type} [Fintype V] (F : SimpleGraph V) (W : Graphon) : ℝ :=
  ∫ x : V → unitInterval,
    ∏ᶠ e ∈ F.edgeSet,
      Sym2.lift ⟨fun u v => W.toFun (x u) (x v), fun u v => W.symm _ _⟩ e
    ∂(Measure.pi fun _ : V => (volume : Measure unitInterval))

/-- `F` is `p`-forcing: every sequence of finite simple graphs `G_n` of order tending to infinity,
`p(G_n) → p`, `t(F,G_n) → p^{|E(F)|}` has `t(J,G_n) → p^{|E(J)|}` for every finite simple `J`. -/
def PForcing {V : Type} [Fintype V] (F : SimpleGraph V) (p : ℝ) : Prop :=
  ∀ (N : ℕ → ℕ) (G : ∀ n, SimpleGraph (Fin (N n))),
    Tendsto N atTop atTop →
    Tendsto (fun n => pDens (G n)) atTop (𝓝 p) →
    Tendsto (fun n => tDens F (G n)) atTop (𝓝 (p ^ Nat.card F.edgeSet)) →
    ∀ (k : ℕ) (J : SimpleGraph (Fin k)),
      Tendsto (fun n => tDens J (G n)) atTop (𝓝 (p ^ Nat.card J.edgeSet))

/-- `F` is forcing: `p`-forcing for every `p ∈ (0,1)`. -/
def Forcing {V : Type} [Fintype V] (F : SimpleGraph V) : Prop :=
  ∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 → PForcing F p

/-- Corollary 1.3: failure of the forcing conjecture. There are `p ∈ (0,1)` and a nonconstant
graphon `W` with `t(K_2,W) = p` and `t(H,W) = p^66`; consequently `H` is not `p`-forcing, not
forcing, though connected, bipartite and containing a cycle. -/
theorem readingForcing :
    ∃ p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∃ W : Graphon, (∃ a b c d, W.toFun a b ≠ W.toFun c d) ∧
        tKernel (⊤ : SimpleGraph (Fin 2)) W = p ∧ tKernel H W = p ^ 66) ∧
      ¬ PForcing H p ∧ ¬ Forcing H ∧
      H.Connected ∧ H.Colorable 2 ∧ ∃ (v : Fin 13 ⊕ Fin 22) (c : H.Walk v v), c.IsCycle := sorry

end ReaderB

/-!
Ambiguities and choices.

* Table: `faces` transcribes the columns i1,i2,i3 of all 22 rows (rows 0..21, points 0..12) as
  `Finset (Fin 13)`. "Opposite face" and "Bits" columns are consequences/auxiliary data and are not
  encoded. Note the table's last row prints opposite face "12 20 7", irrelevant here.
* `H`: `fromRel` on `Fin 13 ⊕ Fin 22` (disjoint union, so labels never collide). The relation is
  symmetrised and loops removed, which is harmless. Edges count corners `(i,j)`, `i ∈ j`: 22*3 = 66.
  Vertex count is stated as `Nat.card` of the vertex type (35); edge count as `Nat.card H.edgeSet`.
  I added bipartiteness (obvious from the incidence structure; the text says "this bipartite graph").
* Finite simple graph `G`: `SimpleGraph (Fin n)`. Every finite simple graph is isomorphic to one of
  these, and `t`, `p` are isomorphism invariants, so no loss. "At least one edge" is `G.edgeSet.Nonempty`,
  and `1 ≤ n` is stated as the text requires `|V(G)| ≥ 1` (it follows from an edge anyway).
* `Hom` counts all edge-preserving maps: `Nat.card (A →g B)` (SimpleGraph homomorphisms, no injectivity).
  The type is finite, so `Nat.card` is not a junk 0. `Inj` is `Nat.card` of injective ones.
* Division: `t`, `p` divide by a power of `|V(G)|`; it is zero only if `n = 0`. Theorem 1.1 and
  Corollary (i) exclude it (`1 ≤ n`, resp. `0 < pDens F`, which forces `n ≥ 1`). In (ii) and forcing
  statements the orders tend to infinity, so the division is by zero for only finitely many indices,
  which cannot affect limits; in (ii), `C(n_s,2) = 0` only for `n_s ≤ 1`, again finitely often, and the
  inequality is required only eventually. `1 - δ` is a real subtraction, not natural.
  `descFactorial n 35` is the natural-number falling factorial (n)_35 = n(n-1)...(n-34), with no
  truncated subtraction in the statement (it is 0 for n < 35, the correct value).
* Corollary (ii): `d_s` written inline as `Nat.card E / Nat.choose n 2` cast to reals. "Orders
  n_s → ∞": `Tendsto n atTop atTop`. "for all sufficiently large s": `∀ᶠ`. `Inj(H,F)` is the number of
  injective homomorphisms (= injective maps of vertices preserving edges, as in the text's
  "injective" counting; the text does not define Inj, this is the natural reading).
  The sequence is a single choice `n`, `F` (existential), `p_*, δ_*` fixed before.
* Graphon: I define a structure (measurable symmetric `[0,1]`-valued function on `[0,1]^2`,
  `unitInterval` with Lebesgue measure, a probability measure in Mathlib). The "finite probability
  kernel identified with its step graphon" is not formalised; the corollary only asserts existence
  of some nonconstant graphon, which is the form that implies the forcing failure. If the kernel
  were meant to be required to be a step function, this is weaker. "Nonconstant" is
  `∃ a b c d, W a b ≠ W c d` (everywhere, not almost-everywhere constant; stronger demand "not a.e.
  constant" would be the more faithful reading and I did not state it).
* `t(K_2,W)`: `K_2` is `⊤ : SimpleGraph (Fin 2)`; the text notes `t(K_2,W) = E W`.
  `tKernel` integrates over `V → unitInterval` with the product measure. Edge product via `finprod`
  over the finite edge set with `Sym2.lift` (well defined by symmetry of `W`).
  Integrability: the integrand is a product of finitely many measurable functions with values in
  `[0,1]`; the integral is then of an integrable function, no junk 0. I did not state this as a lemma.
* Forcing: `PForcing` follows the text: sequences indexed by `ℕ`, graphs `G n` on `Fin (N n)`,
  `p(G_n) → p`, `t(F,G_n) → p^m` with `m = |E(F)|`, conclusion for all finite simple `J` (on `Fin k`,
  all isomorphism types). The limit exponent is `Nat.card edgeSet`. `Forcing` quantifies over
  `p ∈ (0,1)`. The "consequently" part is `¬ PForcing H p ∧ ¬ Forcing H`, with `H` connected,
  bipartite (`Colorable 2`) and containing a cycle (`Walk.IsCycle` on a closed walk). The sentence
  "at this density" ties `p` to the same `p` as the graphon via a single existential.
* `p` density in `PForcing` uses `pDens` (so `|V|^2`, as in the text), not `C(n,2)` normalisation.
* No `ℕ` subtraction, `sSup`, `Real.log`, `rpow`, or `deriv` is used; the `∫` caveat is above.
-/

-- ===== reader C: runs/2026-11-27T1828Z/O/sidorenko/C/reading.lean

/-!
Blind reading of target O, item O67: a bipartite counterexample to Sidorenko's
conjecture, its amplification corollary, and the failure of the forcing
conjecture. Definitions are written from the excerpt; claims are `sorry`.
-/

open Filter Topology MeasureTheory
open scoped BigOperators
open Classical

namespace ReaderC

noncomputable section

/-! ### Homomorphism densities -/

/-- Hom(H,G): all maps V(H) -> V(G) preserving adjacency, noninjective ones included. -/
def homCount {VH VG : Type} (H : SimpleGraph VH) (G : SimpleGraph VG) : ℕ :=
  Nat.card {f : VH → VG // ∀ u v, H.Adj u v → G.Adj (f u) (f v)}

/-- Inj(H,G): injective adjacency-preserving maps. -/
def injHomCount {VH VG : Type} (H : SimpleGraph VH) (G : SimpleGraph VG) : ℕ :=
  Nat.card {f : VH → VG // Function.Injective f ∧ ∀ u v, H.Adj u v → G.Adj (f u) (f v)}

/-- |E(G)|. -/
def numEdges {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet

/-- t(H,G) = Hom(H,G) / |V(G)|^|V(H)|. -/
def tDens {VH VG : Type} (H : SimpleGraph VH) (G : SimpleGraph VG) : ℝ :=
  (homCount H G : ℝ) / ((Nat.card VG : ℝ) ^ Nat.card VH)

/-- p(G) = 2|E(G)| / |V(G)|^2. -/
def pDens {V : Type} (G : SimpleGraph V) : ℝ :=
  2 * (numEdges G : ℝ) / ((Nat.card V : ℝ) ^ 2)

/-- |E(F)| / binom(|V(F)|, 2), used for d_s. -/
def edgeDens {V : Type} (G : SimpleGraph V) : ℝ :=
  (numEdges G : ℝ) / ((Nat.card V).choose 2 : ℝ)

/-! ### The table of faces (Table tab:complex), entered as data -/

/-- Columns i_1, i_2, i_3 of the face table, row j = 0..21. -/
def facePts : Fin 22 → Fin 13 × Fin 13 × Fin 13 := ![
  (0, 1, 3), (0, 1, 9), (0, 2, 3), (0, 2, 9), (1, 3, 10), (1, 7, 10),
  (1, 7, 12), (1, 9, 12), (2, 3, 4), (2, 4, 9), (3, 4, 11), (3, 10, 11),
  (4, 8, 9), (4, 8, 11), (5, 6, 7), (5, 6, 11), (5, 7, 10), (5, 10, 11),
  (6, 7, 12), (6, 8, 11), (6, 8, 12), (8, 9, 12)]

/-- Columns j_12, j_13, j_23 (opposite faces), row j = 0..21. -/
def oppFaces : Fin 22 → Fin 22 × Fin 22 × Fin 22 := ![
  (1, 2, 4), (0, 3, 7), (3, 0, 8), (2, 1, 9), (0, 5, 11), (6, 4, 16),
  (5, 7, 18), (1, 6, 21), (2, 9, 10), (8, 3, 12), (8, 11, 13), (4, 10, 17),
  (13, 9, 21), (12, 10, 19), (15, 16, 18), (14, 17, 19), (14, 17, 5),
  (16, 15, 11), (14, 20, 6), (20, 15, 13), (19, 18, 21), (12, 20, 7)]

/-- The Bits column, row j = 0..21, read left to right. -/
def faceBits : Fin 22 → Fin 2 × Fin 2 × Fin 2 := ![
  (0, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 0, 1), (0, 0, 0),
  (1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 0, 0), (1, 1, 1), (1, 0, 1),
  (1, 0, 1), (0, 1, 1), (0, 0, 0), (1, 1, 0), (0, 1, 0), (1, 1, 1),
  (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 1)]

/-- Point i lies in face j. -/
def inc (i : Fin 13) (j : Fin 22) : Prop :=
  i = (facePts j).1 ∨ i = (facePts j).2.1 ∨ i = (facePts j).2.2

/-- The incidence graph H on I ⊔ J, with I = Fin 13 (left) and J = Fin 22 (right). -/
def incH : SimpleGraph (Fin 13 ⊕ Fin 22) :=
  SimpleGraph.fromRel fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ inc i j

/-! ### Forcing -/

/-- F is p-forcing: every sequence of finite graphs G_n with |V(G_n)| -> infinity,
p(G_n) -> p and t(F,G_n) -> p^m (m = |E(F)|) is quasirandom of density p, i.e.
t(J,G_n) -> p^|E(J)| for every finite graph J. -/
def IsPForcing {VF : Type} (F : SimpleGraph VF) (p : ℝ) : Prop :=
  ∀ (N : ℕ → ℕ) (G : (n : ℕ) → SimpleGraph (Fin (N n))),
    Tendsto (fun n => (N n : ℝ)) atTop atTop →
    Tendsto (fun n => pDens (G n)) atTop (𝓝 p) →
    Tendsto (fun n => tDens F (G n)) atTop (𝓝 (p ^ numEdges F)) →
    ∀ (VJ : Type) [Finite VJ] (J : SimpleGraph VJ),
      Tendsto (fun n => tDens J (G n)) atTop (𝓝 (p ^ numEdges J))

/-- F is forcing: p-forcing for every p in (0,1). -/
def IsForcing {VF : Type} (F : SimpleGraph VF) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → IsPForcing F p

/-! ### Graphons -/

/-- Measurability and [0,1]-range of a kernel W on Ω (symmetry is carried separately). -/
def IsGraphon {Ω : Type} [MeasurableSpace Ω] (W : Ω → Ω → ℝ) : Prop :=
  Measurable (fun q : Ω × Ω => W q.1 q.2) ∧ ∀ a b, W a b ∈ Set.Icc (0 : ℝ) 1

/-- t(F,W) = E prod over edges of W(X_u, X_v), with X_v i.i.d. from μ.
The product over edges uses Sym2.lift, well-defined because W is symmetric. -/
def graphonDens {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Ω → ℝ) (hW : ∀ a b, W a b = W b a) {V : Type} [Fintype V]
    (F : SimpleGraph V) : ℝ :=
  ∫ x : V → Ω, ∏ e ∈ F.edgeFinset,
      Sym2.lift ⟨fun u v => W (x u) (x v), fun u v => hW (x u) (x v)⟩ e
    ∂(Measure.pi fun _ : V => μ)

/-- The complete graph on two vertices. -/
def K2 : SimpleGraph (Fin 2) := ⊤

/-! ### Claims -/

/-- Theorem 1.1 of the excerpt. -/
theorem reading_thm_1_1 :
    Nat.card (Fin 13 ⊕ Fin 22) = 35 ∧
    Nat.card incH.edgeSet = 66 ∧
    incH.Colorable 2 ∧
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Nonempty V ∧ 0 < numEdges G ∧ tDens incH G < pDens G ^ 66 := by
  sorry

/-- Corollary (amplification and injective supersaturation), part (i). -/
theorem reading_cor_amplification_i :
    ∀ c : ℝ, 0 < c → ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      Nonempty V ∧ 0 < pDens F ∧ tDens incH F < c * pDens F ^ 66 := by
  sorry

/-- Corollary (amplification and injective supersaturation), part (ii). -/
theorem reading_cor_amplification_ii :
    ∃ (pStar δStar : ℝ) (n : ℕ → ℕ) (F : (s : ℕ) → SimpleGraph (Fin (n s))),
      0 < pStar ∧ pStar < 1 ∧ 0 < δStar ∧
      Tendsto (fun s => (n s : ℝ)) atTop atTop ∧
      Tendsto (fun s => edgeDens (F s)) atTop (𝓝 pStar) ∧
      ∀ᶠ s in atTop, (injHomCount incH (F s) : ℝ) ≤
        (1 - δStar) * ((n s).descFactorial 35 : ℝ) * edgeDens (F s) ^ 66 := by
  sorry

/-- Corollary (failure of the forcing conjecture): the graphon statement, the
non-p-forcing consequence at the same p, non-forcing, and the claimed
connectedness, bipartiteness and cycle of H. -/
theorem reading_cor_forcing :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (W : Ω → Ω → ℝ) (hW : ∀ a b, W a b = W b a),
        IsGraphon W ∧ (∃ a b a' b' : Ω, W a b ≠ W a' b') ∧
        graphonDens μ W hW K2 = p ∧ graphonDens μ W hW incH = p ^ 66) ∧
      ¬ IsPForcing incH p ∧
      ¬ IsForcing incH ∧
      incH.Connected ∧
      incH.Colorable 2 ∧
      (∃ v : Fin 13 ⊕ Fin 22, ∃ c : incH.Walk v v, c.IsCycle) := by
  sorry

end

end ReaderC

/-
Ambiguities and choices (reader C, O67):

1. Vertices of H: I ⊔ J is Fin 13 ⊕ Fin 22 (disjoint union, so 35 vertices). H is the
   incidence graph: inl i ~ inr j iff i is one of the three points of face j, built with
   SimpleGraph.fromRel (symmetric and loopless by construction).
2. The table is entered in full (points, opposite faces, bits). Only the points enter the
   claims; the opposite-face and bits data are recorded but unused, since the text does not
   state any claim about them in the excerpt.
3. Hom and Inj are Nat.card of subtypes of all functions V(H) -> V(G). For the finite types
   used these are the actual counts (no junk). Nat.card of an infinite type would be 0, but
   every quantifier over graphs is restricted to Fintype / Finite types or to Fin (N n).
4. t(H,G) and p(G) use Nat.card for |V(G)|. Division by zero is avoided by the Nonempty
   hypotheses wherever the claim needs a graph with vertices. Exponents are natural numbers
   (Monoid power), so no rpow junk appears.
5. "Finite simple undirected graph G with at least one edge": Nonempty V and 0 < numEdges G.
6. Theorem 1.1 also claims "bipartite": encoded as incH.Colorable 2.
7. Corollary (ii): n_s = N s and F_s : SimpleGraph (Fin (n s)) fix the vertex count of F_s
   to n_s, which is faithful to "graphs of orders n_s". (n)_35 is Nat.descFactorial n 35,
   which is the standard falling factorial and equals 0 when n < 35 (no truncated
   subtraction is visible to the reader). d_s is edgeDens (F s), i.e. |E|/choose(n,2).
   choose(n,2) = 0 for n < 2 would make d_s junk, but n_s -> infinity so this happens for
   finitely many s only. The Tendsto limit and "for all sufficiently large s" are unaffected.
   The positivity and limit statements use pStar and deltaStar as real parameters, with
   0 < pStar < 1 and 0 < deltaStar as claimed.
8. Corollary (i): "p(F) > 0" is stated as 0 < pDens F, with Nonempty V explicit.
9. p-forcing: a sequence of finite simple graphs G_n is encoded as G n : SimpleGraph (Fin (N n))
   with N : ℕ -> ℕ. Every finite simple graph is isomorphic to one on a Fin type, and t and p
   are isomorphism invariant, so this encoding loses no sequences of graphs up to isomorphism.
   The vertex count |V(G_n)| -> infinity is Tendsto (N n) atTop atTop. The "quasirandom of
   density p" clause is encoded literally: t(J,G_n) -> p^|E(J)| for every finite graph J
   (quantified over all Finite types VJ : Type). m = |E(F)| is numEdges F.
10. Forcing: for every p with 0 < p < 1, F is p-forcing. "not forcing" is the negation of
    this universal statement.
11. Graphons: an abstract probability space (Ω, μ) with a measurable kernel W : Ω × Ω -> ℝ,
    values in [0,1] everywhere, and symmetric (carried as hW). The text says "finite
    probability kernel ... identified with its step graphon", which is covered by the
    general Ω. Nonconstant: there exist two pairs with different values.
12. t(F,W) is the integral over V -> Ω with the product measure Measure.pi of μ; the edge
    product uses Sym2.lift with the symmetry proof, so each unordered edge contributes W once.
    W is bounded and measurable, so the integrand is integrable (no integral-junk case).
    The vertex types used are Fintype, as required by Measure.pi.
    t(K2, W) = E W(X_0, X_1) comes out of the definition with K2 = complete graph on Fin 2.
13. The "connected", "contains a cycle" and "bipartite" clauses of the corollary are claims
    in the text, so they are stated as conjuncts. "Contains a cycle" is an existence of a
    closed walk that is a cycle (SimpleGraph.Walk.IsCycle).
14. The consequence "H is not p-forcing at this density" is stated for the same p as the
    graphon, as ¬ IsPForcing incH p, and "not forcing" as ¬ IsForcing incH.
-/
