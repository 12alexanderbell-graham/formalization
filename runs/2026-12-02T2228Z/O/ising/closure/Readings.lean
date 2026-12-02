import Mathlib

-- ===== reader A: runs/2026-12-02T2228Z/O/ising/A/reading.lean (verbatim apart from the import line) =====
section WrapA

/-!
# Reader A: the sharp factor-of-IID threshold for the free Ising model on regular trees (O122)

A blind reading of the abstract, the definitions and the main theorem of the introduction. All
definitions are written from the source text; the claims are the `theorem reading…` statements
and are left as `sorry`.
-/

namespace ReaderA

open MeasureTheory

noncomputable section

/-- A spin: an element of `{-1, 1}` (as a subtype of `ℤ`, with the discrete σ-algebra). -/
abbrev Spin := {s : ℤ // s = -1 ∨ s = 1}

/-- `G` is the infinite `d`-regular tree: a connected acyclic simple graph in which every vertex
has exactly `d` neighbours (`encard`, so an infinite neighbourhood is not counted as `0`). -/
structure IsRegTree {𝒱 : Type} (G : SimpleGraph 𝒱) (d : ℕ) : Prop where
  isTree : G.IsTree
  regular : ∀ v : 𝒱, (G.neighborSet v).encard = d

/-- The action of an automorphism on configurations: `(g x)_v = x_{g⁻¹ v}`. -/
def act {𝒱 : Type} {G : SimpleGraph 𝒱} {α : Type} (g : G ≃g G) (x : 𝒱 → α) : 𝒱 → α :=
  fun v => x (g.symm v)

/-- The edge weight `(1 + θ η_u η_v)/2` with `θ = tanh β`, as a function of the unordered pair
`{u, v}` (it is symmetric in `u, v`). -/
def edgeWeight {𝒱 : Type} (β : ℝ) (η : 𝒱 → Spin) : Sym2 𝒱 → ℝ :=
  Sym2.lift ⟨fun u v => (1 + Real.tanh β * (((η u).1 * (η v).1 : ℤ) : ℝ)) / 2,
    fun u v => by simp only [mul_comm (η u).1 (η v).1]⟩

open Classical in
/-- `ν` has the finite connected marginals of the free zero-field Ising law `μ_{d,β}`: for every
finite vertex set `D` inducing a connected subgraph (a finite subtree) and every `η`,
`ν(σ|_D = η|_D) = ½ ∏_{{u,v} ∈ 𝓔(D)} (1 + θ η_u η_v)/2`, where `𝓔(D)` is the set of edges of `G`
with both endpoints in `D`. -/
def IsFreeIsing {𝒱 : Type} (G : SimpleGraph 𝒱) (β : ℝ) (ν : Measure (𝒱 → Spin)) : Prop :=
  ∀ D : Finset 𝒱, (G.induce (D : Set 𝒱)).Connected → ∀ η : 𝒱 → Spin,
    ν {σ | ∀ v ∈ D, σ v = η v} =
      ENNReal.ofReal ((1 / 2) * ∏ e ∈ D.sym2.filter (· ∈ G.edgeSet), edgeWeight β η e)

/-- The law of the i.i.d. labels: the product of uniform measures on `[0, 1]` over the
vertices. -/
def labelLaw (𝒱 : Type) : Measure (𝒱 → unitInterval) :=
  Measure.infinitePi (fun _ : 𝒱 => (volume : Measure unitInterval))

/-- `ν` is a factor of IID: it is the law of `Φ(U)` for i.i.d. uniform labels `U` and a
measurable `Φ : [0,1]^𝒱 → {-1,1}^𝒱` with `Φ(gU) = gΦ(U)` almost surely for each fixed
automorphism `g` (the null set may depend on `g`). -/
def IsFIID {𝒱 : Type} (G : SimpleGraph 𝒱) (ν : Measure (𝒱 → Spin)) : Prop :=
  ∃ Φ : (𝒱 → unitInterval) → (𝒱 → Spin), Measurable Φ ∧
    (∀ g : G ≃g G, ∀ᵐ x ∂(labelLaw 𝒱), Φ (act g x) = act g (Φ x)) ∧
    (labelLaw 𝒱).map Φ = ν

/-- The free zero-field Ising law `μ_{d,β}` on `G` is a factor of IID. (The finite connected
marginals determine the law, so "some factor of IID has these marginals" is the same as
"`μ_{d,β}` is a factor of IID".) -/
def IsingIsFIID {𝒱 : Type} (G : SimpleGraph 𝒱) (β : ℝ) : Prop :=
  ∃ ν : Measure (𝒱 → Spin), IsFreeIsing G β ν ∧ IsFIID G ν

/-- The threshold condition `tanh β ≤ (d - 1)^{-1/2}` (real subtraction and a real power of the
positive number `d - 1`). -/
def BelowThreshold (d : ℕ) (β : ℝ) : Prop :=
  Real.tanh β ≤ ((d : ℝ) - 1) ^ (-(1 / 2 : ℝ))

/-- Main theorem: for every integer `d ≥ 3` and `β ≥ 0`, `μ_{d,β}` is a factor of IID iff
`tanh β ≤ (d-1)^{-1/2}`. -/
theorem readingMain (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) (𝒱 : Type) (G : SimpleGraph 𝒱)
    (hG : IsRegTree G d) :
    IsingIsFIID G β ↔ BelowThreshold d β := sorry

/-- The positive implication (including equality), proved in the paper. -/
theorem readingPositive (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) (𝒱 : Type)
    (G : SimpleGraph 𝒱) (hG : IsRegTree G d) (h : BelowThreshold d β) :
    IsingIsFIID G β := sorry

/-- Last sentence: in this range the factor can be chosen to commute with every automorphism on
every label input, `Φ(g x) = g Φ(x)` for all `x` and all `g`. -/
theorem readingEveryInput (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) (𝒱 : Type)
    (G : SimpleGraph 𝒱) (hG : IsRegTree G d) (h : BelowThreshold d β) :
    ∃ Φ : (𝒱 → unitInterval) → (𝒱 → Spin), Measurable Φ ∧
      (∀ (g : G ≃g G) (x : 𝒱 → unitInterval), Φ (act g x) = act g (Φ x)) ∧
      IsFreeIsing G β ((labelLaw 𝒱).map Φ) := sorry

/-- "The strict converse is known": if `tanh β > (d-1)^{-1/2}`, `μ_{d,β}` is not a factor of
IID. -/
theorem readingStrictConverse (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) (𝒱 : Type)
    (G : SimpleGraph 𝒱) (hG : IsRegTree G d)
    (h : ((d : ℝ) - 1) ^ (-(1 / 2 : ℝ)) < Real.tanh β) :
    ¬ IsingIsFIID G β := sorry

end

end ReaderA

/-
Ambiguities and choices (Reader A).

* The tree. Instead of one concrete model I quantify over every vertex type `𝒱 : Type` and every
  `G : SimpleGraph 𝒱` that is a tree (`SimpleGraph.IsTree`: connected and acyclic) in which every
  vertex has exactly `d` neighbours (`Set.encard`, which is `⊤` for an infinite set, so no
  junk `0`). Any two such graphs are isomorphic (build the isomorphism outward from a vertex:
  each vertex has exactly `d - 1` further neighbours, and acyclicity forbids identifications),
  so this is "the" infinite `d`-regular tree `T_d`, e.g. the Cayley graph of the free product of
  `d` copies of `ℤ/2`; it is infinite because a finite tree has a leaf. All statements are
  invariant under graph isomorphism.

* Automorphism group: `G ≃g G` (graph isomorphisms of `G` to itself). The action on
  configurations is `(g x)_v = x (g⁻¹ v)` (`act`), used both on labels and on spins.

* Spins `{-1, 1}` are the subtype `{s : ℤ // s = -1 ∨ s = 1}` with the discrete σ-algebra;
  configurations `{-1,1}^𝒱` and labels `[0,1]^𝒱` carry the product σ-algebras (for countable
  `𝒱`, the vertex set of a connected locally finite graph, these are the Borel σ-algebras).

* The Ising law. I define `μ_{d,β}` by its finite connected marginals (the displayed formula),
  as a predicate `IsFreeIsing G β ν`, not as a constructed measure. Reasons: the displayed
  formula is explicit in the text; it is root-free; and it characterizes the law uniquely, since
  every finite vertex set lies in a finite connected one (the tree is connected) and the
  cylinder events over finite connected sets form a generating π-system. Existence: the
  broadcast description (fair spin at a root, each child agreeing with its parent with
  probability `(1+θ)/2` independently along edges) is a countable family of independent
  variables, hence a genuine probability measure, and it has these marginals. Since I do not
  construct it, the claims say "some measure with these marginals is a factor of IID"
  (`IsingIsFIID`); by uniqueness this is the same as "`μ_{d,β}` is a factor of IID", and the
  positive direction also exhibits the measure. Edges of `D` are unordered pairs in
  `D.sym2` that are edges of `G` (loops do not occur). The right-hand side is a nonnegative
  real (`|θ| < 1`) put into `ℝ≥0∞` with `ENNReal.ofReal`. The empty set is excluded because
  `Connected` includes nonemptiness (for `D = ∅` the formula would give `1/2`, not `1`).

* Labels: `labelLaw 𝒱` is Mathlib's `Measure.infinitePi` of the uniform (Lebesgue) probability
  measure on `unitInterval`; since every factor is a probability measure this is the genuine
  product measure (Mathlib's junk `0` only arises when some factor is not a probability
  measure).

* Factor of IID: `Φ` measurable, `Φ(gU) = gΦ(U)` almost surely for each fixed `g` (the `∀ g`
  is outside `∀ᵐ`, so the null set may depend on `g`), and the law of `Φ(U)` is the pushforward
  `(labelLaw 𝒱).map Φ` (no junk since `Φ` is measurable).

* Threshold: `tanh β ≤ (d - 1)^{-1/2}` with `d - 1` computed in `ℝ` (no `ℕ` subtraction) and
  `Real.rpow` of the positive base `d - 1 ≥ 2`.

* Statements: `readingMain` (the equivalence for every `d ≥ 3`, `β ≥ 0`), `readingPositive`
  (the implication proved in the paper, including equality), `readingEveryInput` (the last
  sentence: a measurable factor with `Φ(g x) = g Φ(x)` for every `g` and every label input `x`,
  whose law is `μ_{d,β}`), and `readingStrictConverse` (the abstract's "the strict converse is
  known": above the threshold, not a factor of IID).
-/

end WrapA  -- (wrapper added in the concatenation: reader B opens `unitInterval` before its namespace)
-- ===== reader B: runs/2026-12-02T2228Z/O/ising/B/reading.lean (verbatim apart from the import line) =====
section WrapB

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

end WrapB  -- (wrapper added in the concatenation: reader B opens `unitInterval` before its namespace)
-- ===== reader C: runs/2026-12-02T2228Z/O/ising/C/reading.lean (verbatim apart from the import line) =====
section WrapC

/-!
# Reader C, target O, O122: the sharp factor-of-IID threshold for the free Ising model on regular trees

Written from the excerpt of the source only (abstract, the introduction's tree, free
Ising law, factor of IID definition, the theorem, and the sentence on the converse).
-/

open MeasureTheory

namespace ReaderC

noncomputable section

/-!
## The tree `T_d` (choices)

The vertices are the elements of the free product `G_d = (ℤ/2) * ⋯ * (ℤ/2)` of `d`
copies of `ℤ/2`, written as `Monoid.CoprodI` (normal forms of reduced words).
The `a`-th generator `s_a` is the generator of the `a`-th copy of `ℤ/2`; each
`s_a` is an involution. Two vertices `g, h` are adjacent when `h = s_a g` for some
`a` (left multiplication), with the symmetric and loopless closure taken by
`SimpleGraph.fromRel`.

Why this is the `d`-regular tree: `G_d` acts simply transitively on the vertices of the
Cayley graph `Cay(G_d, {s_a})`, which is the `d`-regular tree. Each vertex `g` has
exactly the `d` neighbours `s_a g` (they are pairwise distinct because the `s_a` are
distinct elements of the free product, and each differs from `g` since `s_a ≠ 1`).
The graph is a tree by the normal form theorem for free products (every element has
a unique reduced word, and the path in the graph is the reduced word). Since a
connected `d`-regular tree is unique up to isomorphism, this is `T_d`.
-/

/-- The group `ℤ/2` as a multiplicative group. -/
abbrev Z2 := Multiplicative (ZMod 2)

/-- The free product of `d` copies of `ℤ/2`: the vertex set of `T_d`. -/
abbrev Word (d : ℕ) := Monoid.CoprodI (fun _ : Fin d => Z2)

/-- The generator `s_a`: the nontrivial element of the `a`-th copy of `ℤ/2`. -/
def gen {d : ℕ} (a : Fin d) : Word d :=
  Monoid.CoprodI.of (M := fun _ : Fin d => Z2) (i := a) (Multiplicative.ofAdd (1 : ZMod 2))

/-- The infinite `d`-regular tree `T_d`. -/
def tree (d : ℕ) : SimpleGraph (Word d) :=
  SimpleGraph.fromRel (fun g h => ∃ a : Fin d, h = gen a * g)

/-!
## Automorphisms, the action, and the label and spin spaces (choices)

* `Aut(T_d)` is the group of graph isomorphisms `tree d ≃g tree d`.
* The action is `(g x)_v = x_{g⁻¹ v}` (the text's convention), written `g.symm v`
  where `g.symm` is the inverse isomorphism.
* Spins are `Bool`, with the sign `+1` for `true` and `-1` for `false`. This is the
  type `{−1, 1}`, written with the `sgn` function below (so the spin set is `Bool`
  and the value `±1` enters only through `sgn`).
* The configuration space `{−1,1}^V` is `Word d → Bool`, with the product σ-algebra.
* Labels live in `[0, 1]^V`. The domain of `Φ` is taken to be `Word d → ℝ`, which
  is a larger space. Every label has law concentrated in `[0, 1]^V` (the labels are
  uniform on `[0, 1]`), so restricting or extending `Φ` off the cube changes it
  only on a null set, and the factor property and equivariance (almost surely) are
  unchanged.
-/

/-- The sign of a spin. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The uniform law on `[0, 1]`, as a probability measure. -/
def unif : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The i.i.d. uniform labels `U` indexed by the vertices (product measure). -/
def labelLaw (d : ℕ) : Measure (Word d → ℝ) :=
  Measure.infinitePi (fun _ : Word d => unif)

/-- The action of `g ∈ Aut(T_d)` on labels: `(g x)_v = x_{g⁻¹ v}`. -/
def actR {d : ℕ} (g : tree d ≃g tree d) (x : Word d → ℝ) : Word d → ℝ :=
  fun v => x (g.symm v)

/-- The action of `g ∈ Aut(T_d)` on spin configurations. -/
def actB {d : ℕ} (g : tree d ≃g tree d) (σ : Word d → Bool) : Word d → Bool :=
  fun v => σ (g.symm v)

/-!
## The free zero-field Ising law (choice: finite marginals)

I define `μ_{d,β}` by its finite marginals on finite connected subtrees, and
the predicate `IsFreeIsing d β μ` says that `μ` is a probability measure with these
marginals. I do not construct a measure. Reasons:

* The marginal on a finite connected subtree `D` (the subtree is an induced
  connected subgraph) is one half times the product over the edges `uv` of `D` of
  the factor `(1 + θ η_u η_v)` divided by two, with `θ = tanh β`. Summed over the cylinder events this is a consistent family, and
  the cylinders form a π-system generating the product σ-algebra, so `μ` is unique
  if it exists.
* Existence is the standard broadcast construction (a fair root spin, and along
  each edge directed away from the root a child agrees with its parent with
  probability `(1 + θ)` divided by two), which gives a consistent family of finite marginals, then
  Kolmogorov's extension theorem. It is not part of this reading; I rely on it
  only in the sense that the statements below quantify over `μ` satisfying the
  predicate. The statements are therefore vacuous if no such `μ` existed, which is
  not the case.
* The edge product is written with the ordered pairs `(u, v) ∈ D × D` with
  `G.Adj u v`, each edge counted twice, and with exponent one half on each
  factor so that each undirected edge contributes exactly `(1 + θ η_u η_v)` over two.
  The base is at least `(1 - θ)` over two, which is positive, because `θ = tanh β < 1` for finite
  `β`, so the real power is of a positive number.
* The cylinder is `{σ | ∀ v ∈ D, σ v = η v}`, with `D` a finite set of vertices
  and `η : Word d → Bool`.
-/

open scoped Classical in
/-- The marginal formula on a finite connected set `D` for the spin pattern `η`.
The adjacency test uses classical decidability (it is a pure proposition about the
graph, so the choice does not change the value). -/
def cylinderFormula (d : ℕ) (β : ℝ) (D : Finset (Word d)) (η : Word d → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∏ u ∈ D, ∏ v ∈ D,
    (if (tree d).Adj u v then
      ((1 + Real.tanh β * sgn (η u) * sgn (η v)) / 2) ^ (1 / 2 : ℝ) else 1)

/-- `μ` is the free zero-field Ising law `μ_{d,β}` on `{−1,1}^{V}`: a probability measure
whose marginal on every finite connected subtree (set `D` such that the induced
subgraph is connected) is the formula above. -/
def IsFreeIsing (d : ℕ) (β : ℝ) (μ : Measure (Word d → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (D : Finset (Word d)) (η : Word d → Bool),
      ((tree d).induce (D : Set (Word d))).Connected →
        μ {σ | ∀ v ∈ D, σ v = η v} = ENNReal.ofReal (cylinderFormula d β D η)

/-!
## Factor of IID (choices)

`μ` is a factor of IID if there is a measurable `Φ : (labels) → (spins)` such that
(a) the law of `Φ(U)` is `μ`, where `U` has law `labelLaw d`, and
(b) for each fixed `g ∈ Aut(T_d)`, `Φ(gU) = g Φ(U)` almost surely. The null set may
depend on `g`, so the quantifier is `∀ g, ∀ᵐ x ∂labelLaw`, which is the text's
statement with its convention. The equation is `Φ (actR g x) = actB g (Φ x)`.
-/
def IsFactorOfIID (d : ℕ) (μ : Measure (Word d → Bool)) : Prop :=
  ∃ Φ : (Word d → ℝ) → (Word d → Bool), Measurable Φ ∧
    (∀ g : tree d ≃g tree d, ∀ᵐ x ∂(labelLaw d), Φ (actR g x) = actB g (Φ x)) ∧
    (labelLaw d).map Φ = μ

/-- The threshold `(d - 1)^{-1/2}`, written as `1 / √(d - 1)` (equal to it for `d ≥ 2`). -/
def threshold (d : ℕ) : ℝ := 1 / Real.sqrt ((d : ℝ) - 1)

/-!
## Theorems (reading)

For each `d ≥ 3` and `β ≥ 0`, and each `μ` satisfying `IsFreeIsing`:
-/

/-- Equivalence: `μ_{d,β}` is a factor of IID iff `tanh β ≤ (d-1)^{-1/2}`. -/
theorem reading_equivalence (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure (Word d → Bool)) (hμ : IsFreeIsing d β μ) :
    IsFactorOfIID d μ ↔ Real.tanh β ≤ threshold d := sorry

/-- Positive implication alone: if `tanh β ≤ (d-1)^{-1/2}` (equality included), then
`μ_{d,β}` is a factor of IID. -/
theorem reading_positive (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure (Word d → Bool)) (hμ : IsFreeIsing d β μ)
    (hle : Real.tanh β ≤ threshold d) : IsFactorOfIID d μ := sorry

/-- The last sentence: in that range there is a factor that commutes with every
automorphism on every label input, `Φ(g x) = g Φ(x)` for all `x` and `g`, and whose
law is `μ`. -/
theorem reading_pointwise_equivariant (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure (Word d → Bool)) (hμ : IsFreeIsing d β μ)
    (hle : Real.tanh β ≤ threshold d) :
    ∃ Φ : (Word d → ℝ) → (Word d → Bool), Measurable Φ ∧
      (∀ g : tree d ≃g tree d, ∀ x : Word d → ℝ, Φ (actR g x) = actB g (Φ x)) ∧
      (labelLaw d).map Φ = μ := sorry

/-- The converse (the abstract's "the strict converse is known"): if `μ_{d,β}` is a
factor of IID, then `tanh β ≤ (d-1)^{-1/2}`. Equivalently, beyond the threshold there
is no factor of IID. -/
theorem reading_converse (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure (Word d → Bool)) (hμ : IsFreeIsing d β μ) :
    IsFactorOfIID d μ → Real.tanh β ≤ threshold d := sorry

/-!
## Comments on the reading

* `IsFreeIsing` determines `μ` uniquely (see above), so the theorems are statements
  about `μ_{d,β}`.
* The "Φ is measurable" in the factor definition is the text's "measurable `Φ`". The
  text does not require finitary coding, a parameter-uniform bound, or a coding
  radius, and none is stated here.
* The equivariance condition is over `Aut(T_d)` (the isomorphisms `tree d ≃g tree d`),
  for the action `(g x)_v = x_{g⁻¹ v}`.
* The abstract's "The spin factor can be chosen to commute with every tree
  automorphism on every label input" is `reading_pointwise_equivariant`.
-/

end

end ReaderC


end WrapC
