import Mathlib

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
