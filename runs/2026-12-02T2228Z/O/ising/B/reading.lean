import Mathlib

/-!
Reader B, family ising: the sharp factor-of-IID threshold for the free Ising model on regular trees.
-/

open MeasureTheory Filter Topology unitInterval

namespace ReaderB

/-- Spins `{-1, 1}` as the units of `ℤ`, with the discrete sigma-algebra. -/
instance spinMeas : MeasurableSpace ℤˣ := ⊤

/-- `G` is the infinite `d`-regular tree on vertex type `V`: a tree (connected, acyclic) in which
every vertex has exactly `d` neighbours (cardinal of the neighbour set equals `d`). -/
def IsRegularTree {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.IsTree ∧ ∀ v : V, Cardinal.mk (G.neighborSet v) = d

/-- Automorphism group `Aut(T_d)`: graph isomorphisms `G ≃g G`. -/
abbrev Aut {V : Type} (G : SimpleGraph V) := G ≃g G

/-- The action `(g x)_v = x_{g⁻¹ v}` on configurations `V → α`. -/
def act {V : Type} {G : SimpleGraph V} {α : Type*} (g : Aut G) (x : V → α) : V → α :=
  fun v => x (g.symm v)

/-- Edge weight `(1 + θ η_u η_v)/2` on an unordered edge, for configuration `η`. -/
noncomputable def edgeW {V : Type} (θ : ℝ) (η : V → ℤˣ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (1 + θ * (((η u * η v : ℤˣ) : ℤ) : ℝ)) / 2, by
    intro u v; dsimp only; rw [mul_comm (η u) (η v)]⟩

open scoped Classical in
/-- `μ` is the free zero-field Ising law with `θ = tanh β`: a probability measure on `{-1,1}^V` whose
marginal on every finite connected vertex set `D` is `½ ∏_{edges {u,v} of D} (1+θ η_u η_v)/2`. -/
def IsFreeIsing {V : Type} (G : SimpleGraph V) (θ : ℝ) (μ : Measure (V → ℤˣ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ D : Finset V, (G.induce (D : Set V)).Connected → ∀ η : V → ℤˣ,
    (μ {s | ∀ v ∈ D, s v = η v}).toReal =
      1 / 2 * ∏ e ∈ D.sym2.filter (fun e => e ∈ G.edgeSet), edgeW θ η e

/-- Uniform labels: i.i.d. uniform on `[0,1]` (infinite product measure). -/
noncomputable def labelLaw (V : Type) : Measure (V → I) :=
  Measure.infinitePi (fun _ : V => (volume : Measure I))

/-- `μ` is a factor of IID: the law of a measurable `Φ(U)` where `Φ(gU) = gΦ(U)` almost surely, for
each fixed `g` (null set may depend on `g`). -/
def FactorOfIID {V : Type} (G : SimpleGraph V) (μ : Measure (V → ℤˣ)) : Prop :=
  ∃ Φ : (V → I) → (V → ℤˣ), Measurable Φ ∧
    (∀ g : Aut G, ∀ᵐ U ∂(labelLaw V), Φ (act g U) = act g (Φ U)) ∧
    (labelLaw V).map Φ = μ

/-- Existence and uniqueness of the free Ising law (finite connected marginals determine it). -/
theorem readingFreeIsingExists (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) {V : Type}
    (G : SimpleGraph V) (hG : IsRegularTree G d) : ∃! μ, IsFreeIsing G (Real.tanh β) μ := sorry

/-- Main theorem, equivalence. -/
theorem readingMain (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) {V : Type}
    (G : SimpleGraph V) (hG : IsRegularTree G d) (μ : Measure (V → ℤˣ))
    (hμ : IsFreeIsing G (Real.tanh β) μ) :
    FactorOfIID G μ ↔ Real.tanh β ≤ ((d : ℝ) - 1) ^ (-(1 / 2 : ℝ)) := sorry

/-- Positive implication alone (including equality). -/
theorem readingPositive (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) {V : Type}
    (G : SimpleGraph V) (hG : IsRegularTree G d) (μ : Measure (V → ℤˣ))
    (hμ : IsFreeIsing G (Real.tanh β) μ) :
    Real.tanh β ≤ ((d : ℝ) - 1) ^ (-(1 / 2 : ℝ)) → FactorOfIID G μ := sorry

/-- Last sentence: in that range a measurable factor equivariant for every automorphism on every
input exists. -/
theorem readingEverywhere (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) {V : Type}
    (G : SimpleGraph V) (hG : IsRegularTree G d) (μ : Measure (V → ℤˣ))
    (hμ : IsFreeIsing G (Real.tanh β) μ) :
    Real.tanh β ≤ ((d : ℝ) - 1) ^ (-(1 / 2 : ℝ)) →
      ∃ Φ : (V → I) → (V → ℤˣ), Measurable Φ ∧
        (∀ g : Aut G, ∀ U, Φ (act g U) = act g (Φ U)) ∧ (labelLaw V).map Φ = μ := sorry

/-- The strict converse (known): factor of IID implies `tanh β ≤ (d-1)^{-1/2}`. -/
theorem readingConverse (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) {V : Type}
    (G : SimpleGraph V) (hG : IsRegularTree G d) (μ : Measure (V → ℤˣ))
    (hμ : IsFreeIsing G (Real.tanh β) μ) :
    FactorOfIID G μ → Real.tanh β ≤ ((d : ℝ) - 1) ^ (-(1 / 2 : ℝ)) := sorry

/-!
Ambiguities and choices.
* Tree: instead of building it from a free product, any `SimpleGraph` that is a tree with every
  neighbour set of cardinal `d` (`Cardinal.mk`, no `Nat.card` junk). All such graphs are isomorphic
  (the `d`-regular tree is unique up to isomorphism), so quantifying over all of them says the same,
  and the statements are invariant under isomorphism. `d ≥ 3` is a hypothesis. Vertex type is `Type`.
* Automorphisms: `G ≃g G`; the action uses `g.symm` for `g⁻¹`. This is a type of isomorphisms, with
  all of the group structure unused (only inverse is needed).
* Spins: `ℤˣ = {1,-1}` with discrete sigma-algebra; configurations carry the product sigma-algebra.
  Product `η_u η_v` is computed in `ℤˣ` and cast to `ℝ`; no junk.
* Free Ising law: defined by the finite connected marginals (a probability measure with the stated
  marginal on every finite connected `D`, `D.sym2` filtered by the edges so diagonals/non-edges are
  excluded; for a single vertex the empty product gives `1/2`). It is unique because a tree's finite
  marginals follow from connected hulls; existence by the broadcast construction plus Kolmogorov
  (consistency by the displayed product). Stated as `readingFreeIsingExists` and used as hypothesis
  `IsFreeIsing` in the theorems, which is why uniqueness matters: the `μ` is the one measure.
  `D = ∅` has `Connected` false (empty graph is not connected) so is excluded.
* Labels: `I = unitInterval` with volume (Lebesgue); the product measure is `Measure.infinitePi`,
  which is `0` unless each factor is a probability measure (they are).
* Factor of IID: measurable `Φ`, equivariance almost surely for each fixed `g` (the quantifier `∀ g`
  outside `∀ᵐ`), law `map Φ labelLaw = μ`. Measurability w.r.t. product sigma-algebras. `readingEverywhere`
  has the pointwise equivariance for all `g` and all `U`.
* Threshold: `tanh β ≤ (d-1)^(-1/2)`, with `(d : ℝ) - 1 > 0` cast before subtracting (no ℕ subtraction),
  real power of a positive number.
* `Real.tanh β` for `β ≥ 0` is in `[0,1)`; `θ = tanh β`.
-/

end ReaderB
