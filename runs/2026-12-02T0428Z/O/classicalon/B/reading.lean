import Mathlib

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
