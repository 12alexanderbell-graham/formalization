import Mathlib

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
