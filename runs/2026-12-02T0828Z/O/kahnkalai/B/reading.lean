import Mathlib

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
