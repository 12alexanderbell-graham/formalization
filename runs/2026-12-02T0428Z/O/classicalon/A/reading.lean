import Mathlib

/-!
# Blind reading A of O80: exponential decay in two-dimensional classical O(n) models

Finite nearest-neighbour subgraphs of the square lattice, edge strengths, the free-boundary
Gibbs measure with uniform probability measure on the unit sphere, the two-point function, the
main theorem (`thm:main`) and the first display of the free-boundary-limits corollary
(`cor:limits`).
-/

namespace ReaderA

open MeasureTheory Metric Filter
open scoped Classical

noncomputable section

/-- Nearest-neighbour adjacency in `ℤ²`: `|x₁ - y₁| + |x₂ - y₂| = 1`. -/
def LatticeAdj (p q : ℤ × ℤ) : Prop :=
  |p.1 - q.1| + |p.2 - q.2| = 1

/-- A finite subgraph `G = (V, E)` of the nearest-neighbour square lattice: a finite vertex set
and a finite set of undirected edges `{x, y}`, each joining two lattice-adjacent vertices of
`V`. -/
structure LatticeSubgraph where
  /-- the vertex set `V` -/
  V : Finset (ℤ × ℤ)
  /-- the edge set `E`, undirected edges as unordered pairs -/
  E : Finset (Sym2 (ℤ × ℤ))
  /-- each edge is a nearest-neighbour edge between vertices of `V` -/
  edge_spec : ∀ e ∈ E, ∃ p q, e = s(p, q) ∧ p ∈ V ∧ q ∈ V ∧ LatticeAdj p q

/-- The unit sphere `S^{n-1} ⊆ ℝⁿ`. -/
abbrev Sphere (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Uniform probability measure `ω_{n-1}` on the unit sphere: surface measure (Mathlib's
`Measure.toSphere` of Lebesgue measure) normalised by its total mass. -/
def uniformSphere (n : ℕ) : Measure (Sphere n) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Spin configurations on `G`: one spin `σ_x ∈ S^{n-1}` for each `x ∈ V`. -/
abbrev Config (n : ℕ) (G : LatticeSubgraph) := G.V → Sphere n

/-- The a-priori product measure `∏_{x∈V} dω_{n-1}(σ_x)`. -/
def aPriori (n : ℕ) (G : LatticeSubgraph) : Measure (Config n G) :=
  Measure.pi fun _ : G.V => uniformSphere n

/-- The spin at a lattice point, as a vector in `ℝⁿ` (the zero vector off `V`; only used at
points of `V`). -/
def spinAt {n : ℕ} {G : LatticeSubgraph} (σ : Config n G) (p : ℤ × ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  if h : p ∈ G.V then ((σ ⟨p, h⟩ : Sphere n) : EuclideanSpace ℝ (Fin n)) else 0

/-- `σ_x · σ_y` on an undirected edge `{x, y}` (symmetric, so it is a function of the edge). -/
def edgeDot {n : ℕ} {G : LatticeSubgraph} (σ : Config n G) (e : Sym2 (ℤ × ℤ)) : ℝ :=
  Sym2.lift ⟨fun p q => inner ℝ (spinAt σ p) (spinAt σ q),
    fun _ _ => real_inner_comm _ _⟩ e

/-- The exponent `∑_{{x,y}∈E} b_{xy} σ_x · σ_y`; edge strengths are a function `b` on
unordered pairs, only its values on `E` matter. -/
def interaction {n : ℕ} (G : LatticeSubgraph) (b : Sym2 (ℤ × ℤ) → ℝ) (σ : Config n G) : ℝ :=
  ∑ e ∈ G.E, b e * edgeDot σ e

/-- The partition function `Z_{G,b}^{(n)}`. -/
def partitionFn (n : ℕ) (G : LatticeSubgraph) (b : Sym2 (ℤ × ℤ) → ℝ) : ℝ :=
  ∫ σ, Real.exp (interaction G b σ) ∂(aPriori n G)

/-- The Gibbs expectation `⟨F⟩_{G,b}^{(n)} = Z⁻¹ ∫ F e^{H} ∏ dω`, for the measure (1). -/
def gibbsExpect (n : ℕ) (G : LatticeSubgraph) (b : Sym2 (ℤ × ℤ) → ℝ)
    (F : Config n G → ℝ) : ℝ :=
  (∫ σ, F σ * Real.exp (interaction G b σ) ∂(aPriori n G)) / partitionFn n G b

/-- The two-point function `⟨σ_x · σ_y⟩_{G,b}^{(n)}`. -/
def twoPoint (n : ℕ) (G : LatticeSubgraph) (b : Sym2 (ℤ × ℤ) → ℝ) (x y : ℤ × ℤ) : ℝ :=
  gibbsExpect n G b fun σ => inner ℝ (spinAt σ x) (spinAt σ y)

/-- Euclidean distance `‖x - y‖₂` on `ℤ²`. -/
def dist2 (x y : ℤ × ℤ) : ℝ :=
  Real.sqrt (((x.1 - y.1 : ℤ) : ℝ) ^ 2 + ((x.2 - y.2 : ℤ) : ℝ) ^ 2)

/-- The box `Λ_L = [-L, L]² ∩ ℤ²` with all its nearest-neighbour edges. -/
def box (L : ℕ) : LatticeSubgraph where
  V := Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L
  E := ((Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L) ×ˢ
          (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L)).filter
          (fun pq => LatticeAdj pq.1 pq.2) |>.image (fun pq => s(pq.1, pq.2))
  edge_spec := by
    intro e he
    simp only [Finset.mem_image, Finset.mem_filter] at he
    obtain ⟨⟨p, q⟩, ⟨hmem, hadj⟩, rfl⟩ := he
    exact ⟨p, q, rfl, (Finset.mem_product.mp hmem).1, (Finset.mem_product.mp hmem).2, hadj⟩

/-- The constant strength array `b ≡ β`. -/
def constStrength (β : ℝ) : Sym2 (ℤ × ℤ) → ℝ := fun _ => β

/-- The decay bound of the main theorem with given constants `A`, `m`. -/
def DecayBound (n : ℕ) (β A m : ℝ) : Prop :=
  ∀ (G : LatticeSubgraph) (b : Sym2 (ℤ × ℤ) → ℝ), (∀ e ∈ G.E, 0 ≤ b e ∧ b e ≤ β) →
    ∀ x ∈ G.V, ∀ y ∈ G.V,
      0 ≤ twoPoint n G b x y ∧ twoPoint n G b x y ≤ A * Real.exp (-m * dist2 x y)

/-- Theorem 1.1 (`thm:main`). For every integer `n ≥ 3` and every finite `β > 0` there are
`A = A(n, β) < ∞` and `m = m(n, β) > 0` such that for every finite nearest-neighbour subgraph
`G`, every `b ∈ [0, β]^E` and all `x, y ∈ V`,
`0 ≤ ⟨σ_x · σ_y⟩ ≤ A exp(-m ‖x - y‖₂)`. -/
theorem reading_thm_main (n : ℕ) (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β) :
    ∃ A m : ℝ, 0 < m ∧ DecayBound n β A m := sorry

/-- Corollary 1.2 (`cor:limits`), first display, with the constants of the main theorem:
for the boxes `Λ_L` with constant strength `β`, the sequence `L ↦ |⟨σ_0 · σ_x⟩_{Λ_L,β}|` is
bounded and its `limsup` is at most `A e^{-m ‖x‖₂}`. -/
theorem reading_cor_limsup (n : ℕ) (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β) :
    ∃ A m : ℝ, 0 < m ∧ DecayBound n β A m ∧
      ∀ x : ℤ × ℤ,
        IsBoundedUnder (· ≤ ·) atTop
            (fun L : ℕ => |twoPoint n (box L) (constStrength β) (0, 0) x|) ∧
        limsup (fun L : ℕ => |twoPoint n (box L) (constStrength β) (0, 0) x|) atTop
          ≤ A * Real.exp (-m * dist2 x (0, 0)) := sorry

end

end ReaderA

/-
Ambiguities and choices.

* Lattice and subgraphs. The square lattice is `ℤ × ℤ` with `LatticeAdj` (`ℓ¹` distance one).
  A finite subgraph is a finite vertex set `V` and a finite set of unordered edges, each a
  nearest-neighbour pair of vertices of `V`. Isolated vertices and missing edges are allowed
  ("uniform under deleting vertices and edges"). `V` may be empty (then the `∀ x ∈ V` is empty).
* Edge strengths. `b` is a real function on unordered pairs; the hypothesis
  `0 ≤ b e ≤ β` is imposed only for `e ∈ E`, which is the text's `b ∈ [0, β]^E`; values off `E`
  never enter `interaction`.
* Sphere and its uniform measure. `S^{n-1}` is the unit sphere of `EuclideanSpace ℝ (Fin n)`.
  `ω_{n-1}` is `Measure.toSphere` of Lebesgue measure divided by its total mass. For `n ≥ 1`
  the total mass is finite and nonzero, so this is a probability measure (rotation invariant);
  this normalisation is the only point where an `ENNReal` inverse appears, and it is never
  `0⁻¹` or `⊤⁻¹` for the `n ≥ 3` of the theorems.
* Gibbs measure (1). Rather than constructing the measure, I define the expectation
  `⟨F⟩ = (∫ F e^{H} dP) / Z` with `P` the product of the `ω_{n-1}` over `V`
  (`Measure.pi`) and `Z = ∫ e^{H} dP`. Junk values: `Z > 0` (positive integrand bounded below
  by `e^{-β|E|}` against a probability measure), so the division is not by zero; the
  integrands are continuous on a compact space, hence bounded and integrable, so the Bochner
  integrals are the true integrals. Free boundary: no boundary spins, no field.
* `σ_x` at a lattice point. Configurations are functions on `V`; `spinAt` extends them by the
  zero vector off `V`. This junk value is never used: edges have both endpoints in `V`, the
  main theorem quantifies over `x, y ∈ V`, and in the corollary `0, x ∈ Λ_L` once
  `L ≥ max(|x₁|, |x₂|)`, so only finitely many terms of the sequence (equal to `0`) use it,
  which does not affect the `limsup`.
* Distance. `‖x - y‖₂` is the Euclidean norm, written with `Real.sqrt` of a nonnegative sum.
* Constants. `A` and `m` are real, chosen after `n` and `β` only (so they depend only on
  `n, β`), before `G`, `b`, `x`, `y`; `A < ∞` is automatic for a real number; `m > 0` is
  required. `β` finite means `β : ℝ`, `β > 0`.
* Corollary. "With the constants of Theorem 1.1" is rendered by asking for one pair `(A, m)`
  that satisfies both the main bound (`DecayBound`) and the `limsup` bound. The `limsup` is
  `Filter.limsup` in `ℝ`; to avoid the junk value of a real `limsup` of a sequence unbounded
  above, the statement also asserts that the sequence is bounded above (it is, by `1`).
  Constant strength `β` is the function `constStrength β`; the box has all nearest-neighbour
  edges inside `[-L, L]²`. `L` ranges over `ℕ`. `‖x‖₂` is `dist2 x 0`. The sentence about
  subsequential local weak limits is not formalised.
-/
