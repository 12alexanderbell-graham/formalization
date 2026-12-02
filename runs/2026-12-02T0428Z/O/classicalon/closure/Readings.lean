import Mathlib

/-! Target O, run 2026-12-02T0428Z: readers A, B, C of classicalon, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0428Z/O/classicalon/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0428Z/O/classicalon/B/reading.lean

namespace ReaderB

open MeasureTheory Filter

/-! Reading of "Exponential decay in two-dimensional classical O(n) models", Theorem 1.1 and the
first display of Corollary 1.2. -/

/-- Nearest neighbours in `ℤ²`: l1 distance one. -/
def NN (x y : ℤ × ℤ) : Prop := |x.1 - y.1| + |x.2 - y.2| = 1

/-- Euclidean distance `‖x - y‖₂` in `ℤ²`. -/
noncomputable def dist2 (x y : ℤ × ℤ) : ℝ :=
  Real.sqrt (((x.1 - y.1 : ℤ) : ℝ) ^ 2 + ((x.2 - y.2 : ℤ) : ℝ) ^ 2)

/-- A finite subgraph of the nearest-neighbour square lattice: finite vertex set `V`,
edge set `E` of unordered pairs of vertices of `V` that are lattice neighbours. -/
structure Sub where
  V : Finset (ℤ × ℤ)
  E : Finset (Sym2 V)
  nn : ∀ e ∈ E, ∃ x y : V, e = s(x, y) ∧ NN x.1 y.1

/-- Euclidean space `ℝⁿ` and the unit sphere `S^{n-1}` in it. -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Uniform probability measure `ω_{n-1}` on `S^{n-1}`: normalised surface measure of Mathlib
(`toSphere` of Lebesgue measure). -/
noncomputable def omega (n : ℕ) : Measure (Sph n) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Reference measure `∏_{x ∈ V} dω(σ_x)` on spin configurations `σ : V → S^{n-1}`. -/
noncomputable def refMeasure (n : ℕ) (G : Sub) : Measure (G.V → Sph n) :=
  Measure.pi (fun _ => omega n)

/-- The dot product of the spins at the two ends of an edge. -/
noncomputable def edgeDot {n : ℕ} {V : Finset (ℤ × ℤ)} (σ : V → Sph n) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => inner ℝ (σ x : EuclideanSpace ℝ (Fin n)) (σ y),
    fun x y => real_inner_comm _ _⟩

/-- Energy `∑_{{x,y} ∈ E} b_{xy} σ_x · σ_y`. -/
noncomputable def energy {n : ℕ} (G : Sub) (b : Sym2 G.V → ℝ) (σ : G.V → Sph n) : ℝ :=
  ∑ e ∈ G.E, b e * edgeDot σ e

/-- Partition function `Z = ∫ exp(energy) ∏ dω`. -/
noncomputable def partition (n : ℕ) (G : Sub) (b : Sym2 G.V → ℝ) : ℝ :=
  ∫ σ, Real.exp (energy G b σ) ∂(refMeasure n G)

/-- The Gibbs measure (1): density `exp(energy) / Z` with respect to the reference measure. -/
noncomputable def gibbs (n : ℕ) (G : Sub) (b : Sym2 G.V → ℝ) : Measure (G.V → Sph n) :=
  (refMeasure n G).withDensity
    (fun σ => ENNReal.ofReal (Real.exp (energy G b σ) / partition n G b))

/-- The expectation `⟨σ_x · σ_y⟩_{G,b}^{(n)}`. -/
noncomputable def corr (n : ℕ) (G : Sub) (b : Sym2 G.V → ℝ) (x y : G.V) : ℝ :=
  ∫ σ, inner ℝ (σ x : EuclideanSpace ℝ (Fin n)) (σ y) ∂(gibbs n G b)

/-- The conclusion of Theorem 1.1 for given constants `A`, `m`. -/
def ThmBound (n : ℕ) (β A m : ℝ) : Prop :=
  ∀ (G : Sub) (b : Sym2 G.V → ℝ), (∀ e ∈ G.E, 0 ≤ b e ∧ b e ≤ β) → ∀ x y : G.V,
    0 ≤ corr n G b x y ∧ corr n G b x y ≤ A * Real.exp (-m * dist2 x.1 y.1)

/-- Theorem 1.1. -/
theorem readingMain (n : ℕ) (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β) :
    ∃ A m : ℝ, 0 ≤ A ∧ 0 < m ∧ ThmBound n β A m := sorry

/-- The box `Λ_L = [-L,L]² ∩ ℤ²` with all its nearest-neighbour edges (free boundary). -/
noncomputable def box (L : ℕ) : Sub :=
  open Classical in
  { V := Finset.Icc ((-(L : ℤ), -(L : ℤ)) : ℤ × ℤ) ((L : ℤ), (L : ℤ))
    E := Finset.univ.filter (fun e : Sym2 (Finset.Icc ((-(L : ℤ), -(L : ℤ)) : ℤ × ℤ)
            ((L : ℤ), (L : ℤ))) => ∃ x y, e = s(x, y) ∧ NN x.1 y.1)
    nn := by
      intro e he
      simpa using he }

/-- `⟨σ_0 · σ_x⟩` in `Λ_L` with constant strength `β` on every edge; set to `0` (irrelevant for the
limsup) when `0` or `x` is not in `Λ_L`. -/
noncomputable def boxCorr (n : ℕ) (β : ℝ) (x : ℤ × ℤ) (L : ℕ) : ℝ :=
  if h : (0 : ℤ × ℤ) ∈ (box L).V ∧ x ∈ (box L).V then
    corr n (box L) (fun _ => β) ⟨0, h.1⟩ ⟨x, h.2⟩
  else 0

/-- Corollary 1.2, first display: for the constants `A`, `m` of Theorem 1.1, the sequence
`|⟨σ_0·σ_x⟩_{Λ_L,β}|` is bounded and its `limsup` is at most `A exp(-m ‖x‖₂)`. -/
theorem readingCorollary (n : ℕ) (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β) (A m : ℝ)
    (h : ThmBound n β A m) (x : ℤ × ℤ) :
    IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => |boxCorr n β x L|) ∧
    limsup (fun L : ℕ => |boxCorr n β x L|) atTop ≤ A * Real.exp (-m * dist2 x 0) := sorry

/-
Ambiguities and choices.
* `n : ℕ`, `3 ≤ n`; spins live in `EuclideanSpace ℝ (Fin n)`, unit sphere `Sph n`. `β` real,
  `0 < β`; finite is automatic.
* Subgraph: `Sub`: finite `V ⊂ ℤ²`, edges `E` a finset of `Sym2 V` (so endpoints in `V`, no
  junk lookup) each joining lattice neighbours (l1 distance one, so no loops). Not required to
  be induced or connected ("deleting vertices and edges" allowed). Strengths `b : Sym2 V → ℝ`,
  only values on `E` matter and are constrained to `[0, β]`.
* Uniform probability measure on the sphere: Mathlib's `toSphere` of Lebesgue measure,
  divided by its total mass. The inverse is in `ℝ≥0∞`; the mass is finite and positive for
  `n ≥ 1`, so no `⊤`/`0` junk occurs in the cases of interest (not proved here).
* Product measure `Measure.pi` over `V`; `Z` is a Bochner integral of `exp(energy)`, which is
  bounded by a constant (energy is at most the sum of strengths) and continuous, so integrable,
  `Z > 0`, so the division is not junk. The Gibbs measure is the `withDensity` of the
  normalised weight (the density is `ofReal` of a positive real). `corr` is a Bochner integral of
  a bounded measurable function against a probability measure, so not the junk value `0` from
  non-integrability. Empty `V` is a vacuous case for `x y : V`.
* Theorem 1.1: `A ≥ 0` is added (real `A`; the paper's `A < ∞`; nonnegativity is forced by the
  bound whenever some pair exists, so stating it is harmless). `m > 0`. `A, m` come before `G, b`
  (they depend only on `n, β`). Lower bound `0 ≤ corr`, upper `≤ A exp(-m ‖x-y‖₂)`, with
  `‖x-y‖₂` the Euclidean norm, `dist2`, `Real.sqrt` of a nonnegative argument.
* Corollary: `A`, `m` are "the constants of Theorem 1.1", i.e. any pair for which `ThmBound`
  holds; the exponent uses `dist2 x 0 = ‖x‖₂`. `limsup` over `L : ℕ` in `ℝ`; its junk case
  (unbounded) is excluded by the conjunct `IsBoundedUnder`. The sequence is `0` for the small
  `L` where `0` or `x` is not in the box (dite), which does not affect a limsup. Only the first
  display, not the local-weak-limit sentence. Box via `Finset.Icc` in the product order of `ℤ²`,
  and `ℕ`-to-`ℤ` casts only (no `ℕ` subtraction).
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0428Z/O/classicalon/C/reading.lean

/-!
Reader C, family classicalon (O80). Finite subgraphs of the nearest-neighbour square lattice,
edge strengths, the Gibbs measure with uniform spin measure on the sphere, the two-point
correlation, Theorem 1.1, and the limsup display of Corollary 1.2 as readings.
-/

namespace ReaderC

open MeasureTheory

/-- Sites of the square lattice `ℤ²`. -/
abbrev Z2 := ℤ × ℤ

/-- Spin space `ℝ^n` and the unit sphere `S^{n-1}` in it. -/
abbrev Sph (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The uniform probability measure `ω_{n-1}` on `S^{n-1}`: the surface measure
(`Measure.toSphere` of Lebesgue measure) divided by its total mass. -/
noncomputable def omega (n : ℕ) : Measure (Sph n) :=
  ((Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) Set.univ)⁻¹ •
    Measure.toSphere volume

/-- A finite subgraph `G = (V, E)` of the nearest-neighbour square lattice. Every edge in `E`
is a pair `{x, y}` of lattice neighbours (`|x₁-y₁| + |x₂-y₂| = 1`) with both endpoints in `V`. -/
structure LatticeSub where
  V : Finset Z2
  E : Finset (Sym2 Z2)
  edge_mem : ∀ e ∈ E, ∀ x y : Z2, e = s(x, y) →
    x ∈ V ∧ y ∈ V ∧ |x.1 - y.1| + |x.2 - y.2| = 1

/-- Spin field on all of `ℤ²`: the configuration `τ` on `V`, extended by the zero vector
outside `V`. Only sites of `V` are ever used by the edge terms, so the extension is inert. -/
noncomputable def spinAt {n : ℕ} (G : LatticeSub) (τ : G.V → Sph n) (x : Z2) :
    EuclideanSpace ℝ (Fin n) :=
  if h : x ∈ G.V then ((τ ⟨x, h⟩ : Sph n) : EuclideanSpace ℝ (Fin n)) else 0

/-- The edge term `σ_x · σ_y` for an unordered edge `{x, y}`, via `Sym2.lift`
(symmetric by `real_inner_comm`). -/
noncomputable def edgeTerm {n : ℕ} (G : LatticeSub) (τ : G.V → Sph n) : Sym2 Z2 → ℝ :=
  Sym2.lift ⟨fun x y => inner ℝ (spinAt G τ x) (spinAt G τ y),
    fun x y => (real_inner_comm _ _).symm⟩

/-- The Hamiltonian `H(σ) = Σ_{{x,y} ∈ E} b_{xy} σ_x · σ_y`. -/
noncomputable def ham {n : ℕ} (G : LatticeSub) (b : Sym2 Z2 → ℝ) (τ : G.V → Sph n) : ℝ :=
  ∑ e ∈ G.E, b e * edgeTerm G τ e

/-- The product of the uniform measures over the sites of `V`. -/
noncomputable def piMeasure (n : ℕ) (G : LatticeSub) : Measure (G.V → Sph n) :=
  Measure.pi (fun _ : G.V => omega n)

/-- The partition function `Z_{G,b}^{(n)} = ∫ exp(H) dω^{⊗V}`. -/
noncomputable def partition (n : ℕ) (G : LatticeSub) (b : Sym2 Z2 → ℝ) : ℝ :=
  ∫ τ, Real.exp (ham (n := n) G b τ) ∂(piMeasure n G)

/-- The Gibbs measure (1): `dμ = (1/Z) exp(H) ∏ dω_{n-1}(σ_x)`, realized as the
density `exp(H)/Z` with respect to the product of uniform sphere measures. -/
noncomputable def gibbs {n : ℕ} (G : LatticeSub) (b : Sym2 Z2 → ℝ) :
    Measure (G.V → Sph n) :=
  (piMeasure n G).withDensity
    (fun τ => ENNReal.ofReal (Real.exp (ham (n := n) G b τ) / partition n G b))

/-- The expectation `⟨f⟩_{G,b}^{(n)}` under the Gibbs measure. -/
noncomputable def expect {n : ℕ} (G : LatticeSub) (b : Sym2 Z2 → ℝ)
    (f : (G.V → Sph n) → ℝ) : ℝ :=
  ∫ τ, f τ ∂(gibbs (n := n) G b)

/-- The two-point function `⟨σ_x · σ_y⟩_{G,b}^{(n)}`. -/
noncomputable def corr {n : ℕ} (G : LatticeSub) (b : Sym2 Z2 → ℝ) (x y : Z2) : ℝ :=
  expect (n := n) G b (fun τ => inner ℝ (spinAt (n := n) G τ x) (spinAt (n := n) G τ y))

/-- Strength arrays `b ∈ [0, β]^E`: bounds are imposed on the edges of `G` only. -/
def StrengthsIn (G : LatticeSub) (b : Sym2 Z2 → ℝ) (β : ℝ) : Prop :=
  ∀ e ∈ G.E, 0 ≤ b e ∧ b e ≤ β

/-- Euclidean distance `‖x - y‖₂` on `ℤ²`. -/
noncomputable def dist2 (x y : Z2) : ℝ :=
  Real.sqrt (((x.1 - y.1 : ℤ) : ℝ) ^ 2 + ((x.2 - y.2 : ℤ) : ℝ) ^ 2)

/-- The two-sided two-point bound of Theorem 1.1 with constants `A`, `m`, for all finite
subgraphs, all strength arrays in `[0, β]`, and all sites `x, y ∈ V`. -/
def TwoPointBound (n : ℕ) (β A m : ℝ) : Prop :=
  ∀ G : LatticeSub, ∀ b : Sym2 Z2 → ℝ, StrengthsIn G b β →
    ∀ x y : Z2, x ∈ G.V → y ∈ G.V →
      0 ≤ corr (n := n) G b x y ∧
        corr (n := n) G b x y ≤ A * Real.exp (-(m * dist2 x y))

/-- Theorem 1.1 (O80). For every `n ≥ 3` and finite `β > 0` there are constants `A`, `m > 0`
(depending only on `n` and `β`) such that the two-sided bound holds for all finite
subgraphs, all strengths in `[0, β]`, and all `x, y ∈ V`. -/
theorem reading_O80_thm11 (n : ℕ) (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β) :
    ∃ A m : ℝ, 0 < m ∧ TwoPointBound n β A m := sorry

/-- The box `Λ_L = [-L, L]² ∩ ℤ²` as a vertex set, with `G` having every nearest-neighbour
edge inside the box. -/
def IsBoxGraph (L : ℕ) (G : LatticeSub) : Prop :=
  G.V = (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)) ∧
    ∀ x ∈ G.V, ∀ y ∈ G.V, |x.1 - y.1| + |x.2 - y.2| = 1 → s(x, y) ∈ G.E

/-- Corollary 1.2, first display (O80). With the constants of Theorem 1.1, for the free-boundary
box graphs `Λ_L` with constant strength `β`, the limsup over `L` of the absolute two-point
function is bounded by `A exp(-m ‖x‖₂)`. The limsup is taken in `ℝ≥0∞`, which avoids the
junk value of real `limsup` on unbounded sequences. -/
theorem reading_O80_cor12_limsup (n : ℕ) (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β) :
    ∃ A m : ℝ, 0 < m ∧ TwoPointBound n β A m ∧
      ∀ G : ℕ → LatticeSub, (∀ L : ℕ, IsBoxGraph L (G L)) →
        ∀ x : Z2,
          Filter.limsup
              (fun L : ℕ => ENNReal.ofReal |corr (n := n) (G L) (fun _ => β) 0 x|)
              Filter.atTop
            ≤ ENNReal.ofReal (A * Real.exp (-(m * dist2 0 x))) := sorry

/-!
Comments on ambiguities and choices (O80).

1. Lattice: sites are `ℤ × ℤ`. A finite subgraph is a pair of finsets `(V, E)`. Each edge of `E`
   is an unordered pair `s(x, y)` of lattice neighbours with both endpoints in `V`. Loops and
   non-neighbour edges are excluded by `edge_mem`. The text allows any finite subgraph, so
   `E` need not be all neighbour pairs inside `V`.

2. Spins: `σ_x ∈ S^{n-1} ⊂ ℝ^n` with `S^{n-1}` the unit sphere of `EuclideanSpace ℝ (Fin n)`.
   The configuration space is `V → S^{n-1}`. "Uniform probability measure on the sphere" is the
   surface measure `Measure.toSphere` normalized by its total mass. The normalization is well
   defined because the sphere has positive finite surface measure for `n ≥ 1`.
   For `n = 0` the sphere is empty and the normalization would be junk; the theorems use `n ≥ 3`.

3. Gibbs measure (1): `μ = withDensity (exp(H)/Z)` relative to the product `⊗_{x∈V} ω`. The
   constant `Z = ∫ exp(H)` is positive because the integrand is positive and the reference
   measure is a probability. Since `H` is bounded (the sphere is compact and `b` is bounded on
   `E`), the integrals are finite, so there is no `∫` junk. The formula is the exact
   `(1/Z) exp(H) ∏ dω` of the text.

4. Strength arrays: `b : Sym2 Z2 → ℝ`. Only values on `E` enter `H`, so the bound `0 ≤ b e ≤ β`
   is imposed on `E` only (`StrengthsIn`). Values off `E` are inert.

5. Expectation `⟨σ_x · σ_y⟩`: the integral of `σ_x · σ_y` under `μ`. The `ℝ`-valued integral is
   over a bounded continuous function, so it is not junk. For `x ∉ V` the spin extension is `0`
   and the correlation is `0`. The theorems only use `x, y ∈ V` (for the box, `0 ∈ Λ_L` for
   `L ≥ 0`), so this case is never used.

6. Theorem 1.1: the constants are existentially quantified before the graph and the strengths,
   so they depend only on `n` and `β`. `A` is a real number, so `A < ∞`. The lower bound
   `0 ≤ ⟨σ_x·σ_y⟩` is included. Distance is the Euclidean `‖x - y‖₂` on `ℤ²` (`dist2`).

7. Corollary 1.2 (limsup): the sequence of graphs `G L` is required to be the box graph `Λ_L`
   (`IsBoxGraph`), which fixes `V` and requires every nearest-neighbour pair inside the box to be
   an edge. `E` is otherwise unrestricted, but the edge condition means the graph is exactly the
   free-boundary box. The strength is the constant `β`. The limsup is taken in `ℝ≥0∞` of
   `|⟨σ_0 · σ_x⟩|` so that it is defined without a boundedness proof (the quantity is in
   `[-1, 1]` in fact). The constants `A`, `m` are the ones of Theorem 1.1 (existential over the
   same `n, β`).

8. The subsequential-weak-limit sentence and the spin-susceptibility remark of the text are not
   formalized, since the brief asks for the first display only.

9. "Theorem 1.1 for every finite β > 0": `hβ : 0 < β` is included. `n` ranges over `n ≥ 3` via `hn`.

10. No decimals or fractions appear in any module doc.
-/

end ReaderC
