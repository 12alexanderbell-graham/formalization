import Mathlib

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
