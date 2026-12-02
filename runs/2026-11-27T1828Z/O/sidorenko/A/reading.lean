import Mathlib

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
