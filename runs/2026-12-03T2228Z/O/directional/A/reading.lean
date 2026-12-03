import Mathlib

/-!
# Blind reading A of O151: directional zero-one law; directional transience implies ballisticity

Two papers: `zeroone.tex` (strict ellipticity, dimension at least three, any nonzero direction)
and `ballisticity.tex` (uniform ellipticity, dimension at least two, unit directions; corollary
for dimension at least three). The model objects (steps, simplex of rows, environment space,
product law, quenched and annealed laws, the event `A_ℓ`) are defined identically in both papers
and are defined once below; the ellipticity hypotheses and the claims are kept separate.
-/

namespace ReaderA

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ## Common model objects -/

/-- The lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The step set `U = {±e_1, …, ±e_d}`, indexed by `(i, b)`: `b = true` is `+e_i`,
`b = false` is `-e_i`. It has `2d` elements. -/
abbrev Step (d : ℕ) := Fin d × Bool

/-- The lattice vector of a step. -/
def stepVec {d : ℕ} (s : Step d) : Site d := Pi.single s.1 (if s.2 then 1 else -1)

/-- The simplex of rows `𝒫_U = Δ_U = {p ∈ [0,1]^U : ∑ p(e) = 1}`, as a subtype of `U → ℝ`
with the subspace σ-field of the Borel (= product) σ-field of `U → ℝ`. -/
abbrev Row (d : ℕ) := {p : Step d → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}

/-- The environment space `Ω = 𝒫_U^{ℤ^d}` with its product σ-field. -/
abbrev Env (d : ℕ) := Site d → Row d

/-- The i.i.d. environment law `μ^{⊗ℤ^d}`: Mathlib's infinite product of probability measures. -/
noncomputable def envLaw {d : ℕ} (μ : Measure (Row d)) : Measure (Env d) :=
  Measure.infinitePi (fun _ : Site d => μ)

/-- A row as a probability mass function on the steps. -/
noncomputable def rowPMF {d : ℕ} (p : Row d) : PMF (Step d) :=
  PMF.ofFintype (fun e => ENNReal.ofReal (p.1 e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => p.2.1 e), p.2.2, ENNReal.ofReal_one])

/-- The one-step transition kernel of the quenched walk in environment `ω`, as an
Ionescu-Tulcea kernel from the history `(X_0, …, X_n)` to `X_{n+1}`: from the current
position `y = X_n`, jump to `y + e` with probability `ω(y, e)`. -/
noncomputable def transition {d : ℕ} (ω : Env d) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Site d) (Site d) :=
  Kernel.ofFunOfCountable (fun h =>
    ((rowPMF (ω (h ⟨n, Finset.mem_Iic.2 le_rfl⟩))).map
      (fun e => h ⟨n, Finset.mem_Iic.2 le_rfl⟩ + stepVec e)).toMeasure)

instance {d : ℕ} (ω : Env d) (n : ℕ) : IsMarkovKernel (transition ω n) :=
  ⟨fun h => by
    simp only [transition, Kernel.ofFunOfCountable]
    exact PMF.toMeasure.isProbabilityMeasure _⟩

/-- The quenched law `P_{x,ω}` on the path space `(ℤ^d)^ℕ` (coordinate σ-field = product
σ-field): the Ionescu-Tulcea trajectory measure started from `δ_x`. -/
noncomputable def quenched {d : ℕ} (ω : Env d) (x : Site d) : Measure (ℕ → Site d) :=
  Kernel.trajMeasure (Measure.dirac x) (transition ω)

/-- The annealed law `P_x(B) = ∫ P_{x,ω}(B) ℙ(dω)`, the environment drawn once. -/
noncomputable def annealed {d : ℕ} (μ : Measure (Row d)) (x : Site d) (B : Set (ℕ → Site d)) :
    ℝ≥0∞ :=
  ∫⁻ ω, quenched ω x B ∂(envLaw μ)

/-- The real dot product `X · ℓ` of a lattice point with a vector of `ℝ^d`. -/
noncomputable def dot {d : ℕ} (y : Site d) (ℓ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, (y i : ℝ) * ℓ i

/-- The cast of a lattice point into Euclidean `ℝ^d`. -/
noncomputable def castE {d : ℕ} (y : Site d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (y i : ℝ))

/-- `A_ℓ = {X_n · ℓ → +∞}`. -/
def eventA {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d)) : Set (ℕ → Site d) :=
  {X | Tendsto (fun n => dot (X n) ℓ) atTop atTop}

/-- `{X_n / n → v}`. -/
def eventLLN {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Set (ℕ → Site d) :=
  {X | Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • castE (X n)) atTop (𝓝 v)}

/-- `{liminf X_n · ℓ / n > 0}`, written as: some `c > 0` (chosen per path) with
`X_n · ℓ / n ≥ c` eventually. -/
def eventBallistic {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d)) : Set (ℕ → Site d) :=
  {X | ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ dot (X n) ℓ / n}

/-! ## `zeroone.tex` -/

/-- Strict ellipticity `eq:ellipticity`. -/
def StrictlyElliptic {d : ℕ} (μ : Measure (Row d)) : Prop :=
  μ {p : Row d | ∀ e, 0 < p.1 e} = 1

/-- `zeroone.tex`, Theorem `thm:main`. -/
theorem reading_zeroone_main (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Row d))
    [IsProbabilityMeasure μ] (hμ : StrictlyElliptic μ)
    (ℓ : EuclideanSpace ℝ (Fin d)) (hℓ : ℓ ≠ 0) :
    annealed μ 0 (eventA ℓ) = 0 ∨ annealed μ 0 (eventA ℓ) = 1 := sorry

/-! ## `ballisticity.tex` -/

/-- Uniform ellipticity: `∃ κ > 0, ν(min_e p(e) ≥ κ) = 1`. -/
def UniformlyElliptic {d : ℕ} (ν : Measure (Row d)) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ν {p : Row d | ∀ e, κ ≤ p.1 e} = 1

/-- `ballisticity.tex`, Theorem `thm:main`. -/
theorem reading_ballisticity_main (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UniformlyElliptic ν)
    (ℓ : EuclideanSpace ℝ (Fin d)) (hℓ : ‖ℓ‖ = 1) (hA : annealed ν 0 (eventA ℓ) = 1) :
    ∃ v : EuclideanSpace ℝ (Fin d), 0 < inner ℝ v ℓ ∧ annealed ν 0 (eventLLN v) = 1 := sorry

/-- `ballisticity.tex`, Theorem `thm:main`, "in particular": ballistic in direction `ℓ`. -/
theorem reading_ballisticity_ballistic (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UniformlyElliptic ν)
    (ℓ : EuclideanSpace ℝ (Fin d)) (hℓ : ‖ℓ‖ = 1) (hA : annealed ν 0 (eventA ℓ) = 1) :
    annealed ν 0 (eventBallistic ℓ) = 1 := sorry

/-- `ballisticity.tex`: "an almost-sure deterministic vector limit is unique". -/
theorem reading_ballisticity_unique (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UniformlyElliptic ν)
    (v w : EuclideanSpace ℝ (Fin d))
    (hv : annealed ν 0 (eventLLN v) = 1) (hw : annealed ν 0 (eventLLN w) = 1) :
    v = w := sorry

/-- `ballisticity.tex`, Corollary `cor:positive-transience`, with its "in particular" sentence
as a further clause of the same existential. -/
theorem reading_ballisticity_corollary (d : ℕ) (hd : 3 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UniformlyElliptic ν)
    (ℓ : EuclideanSpace ℝ (Fin d)) (hℓ : ℓ ≠ 0) (hA : 0 < annealed ν 0 (eventA ℓ)) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ 0 < inner ℝ v ℓ ∧
      annealed ν 0 (eventLLN v) = 1 ∧
      {u : EuclideanSpace ℝ (Fin d) | ‖u‖ = 1 ∧ annealed ν 0 (eventA u) = 1} =
        {u : EuclideanSpace ℝ (Fin d) | ‖u‖ = 1 ∧ 0 < annealed ν 0 (eventA u)} ∧
      {u : EuclideanSpace ℝ (Fin d) | ‖u‖ = 1 ∧ 0 < annealed ν 0 (eventA u)} =
        {u : EuclideanSpace ℝ (Fin d) | ‖u‖ = 1 ∧ 0 < inner ℝ v u} ∧
      (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → inner ℝ v u ≤ 0 →
        annealed ν 0 (eventA u) = 0) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

* Steps. `U` is indexed by `Fin d × Bool`; `(i, true)` is `+e_i`, `(i, false)` is `-e_i`, acting
  on `ℤ^d = Fin d → ℤ` by adding `Pi.single i (±1)`. For `d ≥ 1` these `2d` indices give the
  `2d` distinct vectors of `U`, so a row `p : U → ℝ` is the text's `p ∈ [0,1]^U`.
* Rows. `𝒫_U = Δ_U` is the subtype of `Fin d × Bool → ℝ` of nonnegative entries summing to
  one (entries are then automatically in `[0,1]`), as a subtype of `U → ℝ` with the subspace
  σ-field of the product σ-field of `U → ℝ`; for a finite product of copies of `ℝ` this is the
  Borel σ-field, so it is the text's Borel σ-field on the simplex.
* Environment. `Ω = Site d → Row d` with the product σ-field (`MeasurableSpace.pi`); the law
  `μ^{⊗ℤ^d}` is `Measure.infinitePi`, Mathlib's product of an arbitrary family of probability
  measures (here indexed by the countable set `ℤ^d`). `infinitePi` is `0` unless all factors are
  probability measures; every claim assumes `IsProbabilityMeasure μ`, so this never occurs.
* Both papers define the model the same way (the zero-one paper writes the Markov condition
  given the whole history, the ballisticity paper given `X_n = y`; for a Markov chain these are
  the same specification), so the objects are defined once. The ellipticity conditions and the
  claims are kept separate: strict ellipticity (`μ` of the all-entries-positive rows is one, no
  lower bound) for `zeroone.tex`, uniform ellipticity (`∃ κ > 0`, `ν(min_e p(e) ≥ κ) = 1`,
  written as every entry `≥ κ`, which is the same since `U` is finite and nonempty) for
  `ballisticity.tex`.
* Quenched law. Constructed (not characterized) with Mathlib's Ionescu-Tulcea `trajMeasure`
  with initial law `δ_x` and the kernel `transition ω n`, which from the history `(X_0,…,X_n)`
  puts mass `ω(X_n, e)` on `X_n + e`. Since `(ℤ^d)^{n+1}` is countable with measurable
  singletons, every map into measures is a kernel (`Kernel.ofFunOfCountable`); the Markov
  kernel property comes from the row being a PMF. The path space `ℕ → ℤ^d` carries the product
  σ-field, which is `σ(X_n : n ≥ 0)`. By construction `X_0 = x` a.s. and the conditional law of
  `X_{n+1}` given `X_0,…,X_n` is `∑_e ω(X_n,e) δ_{X_n+e}` (Mathlib `condDistrib_trajMeasure`).
* Annealed law. `P_x(B) = ∫⁻ ω, P_{x,ω}(B) dℙ` (lower Lebesgue integral in `ℝ≥0∞`). The
  environment is drawn once, and the walk then moves in that fixed environment (a site
  revisited reuses its row). Measurability of `ω ↦ P_{x,ω}(B)`: for a cylinder event
  `B = {X_0 = y_0, …, X_n = y_n}` it is `∏_k ω(y_k, y_{k+1} - y_k)` (or `0`), a finite product
  of measurable coordinate maps of `ω`; finite disjoint unions of cylinders and monotone limits
  (π-λ theorem) extend this to every measurable `B`. So the `lintegral` is an ordinary integral
  of a measurable `[0,1]`-valued function and equals the text's `P_x(B)`; it is not stated as a
  separate theorem. Values are in `ℝ≥0∞` and lie in `[0,1]`; the claims compare them with
  `0` and `1` in `ℝ≥0∞`, no `toReal` is taken.
* Events. `A_ℓ = {X_n·ℓ → +∞}` as `Tendsto (∑_i (X_n)_i ℓ_i) atTop atTop`. It is measurable
  (each `X_n·ℓ` is a measurable function of a coordinate, and `→ +∞` is a countable
  intersection/union of such conditions), so the outer measure applied to it is its measure.
  The same holds for `{X_n/n → v}` and the ballistic event.
* Directions. All vectors `ℓ, v, u` live in `EuclideanSpace ℝ (Fin d)` (the `L²` norm; Mathlib's
  `Fin d → ℝ` has the sup norm). `S^{d-1}` is `‖u‖ = 1` there. In the zero-one theorem `ℓ ≠ 0`
  is arbitrary (irrational directions included); one fixed `ℓ` per statement, not uniform in
  `ℓ`. `v·ℓ` is the Euclidean inner product `inner ℝ v ℓ`; `X_n·ℓ` is the explicit coordinate
  sum (the same quantity for the cast of `X_n`).
* `X_n/n` is `(n : ℝ)⁻¹ • castE (X_n)` in `EuclideanSpace`; at `n = 0` this is `0`, which does
  not affect a limit along `atTop`. `v` is a deterministic vector chosen before the probability.
* Ballistic: "`liminf X_n·ℓ/n > 0`" is stated as `∃ c > 0, eventually c ≤ X_n·ℓ/n`, with `c`
  chosen inside the event (per path). Since `|X_n·ℓ| ≤ n‖ℓ‖_1`, the sequence is bounded and
  this is equivalent to the real liminf being positive; no junk `liminf` is used.
* Uniqueness of the velocity is stated under the ballisticity paper's standing assumptions
  (`d ≥ 2`, uniform ellipticity, probability `ν`): two vectors each the `P_0`-a.s. limit are
  equal.
* Corollary: one existential `v` (nonzero, `v·ℓ > 0`, `P_0(X_n/n → v) = 1`) covering the two set
  equalities over `S^{d-1}` and the "in particular" clause (`P_0(A_u) = 0` whenever
  `‖u‖ = 1` and `v·u ≤ 0`). The corollary's `ℓ` is any nonzero vector of `ℝ^d`. The proof
  sentences are not stated. `v = v(ν)` ("a property of the row law") is expressed by `v`
  depending only on the data before it, and is also implied by the uniqueness theorem.
-/
