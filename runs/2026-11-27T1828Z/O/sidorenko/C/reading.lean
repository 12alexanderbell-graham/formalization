import Mathlib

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
