import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

open MeasureTheory ProbabilityTheory Filter Topology

namespace ReaderB

/-! # Directional zero-one law and directional transience implies ballisticity (reader B)

Both papers use the same nearest-neighbour random walk in an i.i.d. random environment on the
integer lattice. The definitions of the model (steps, rows, environment, product law, walk,
events) coincide in the two papers, so they are written once. The hypotheses differ
(strict ellipticity and `d ≥ 3` versus uniform ellipticity and `d ≥ 2`) and are kept in
separate theorems. -/

/-- The lattice `ℤ^d`. -/
abbrev Zd (d : ℕ) := Fin d → ℤ

/-- The `2d` steps `U = {±e_1,…,±e_d}`, indexed by (coordinate, sign), `true` for `+`. -/
abbrev Step (d : ℕ) := Fin d × Bool

/-- The step as an element of `ℤ^d`: `±` the coordinate vector. A step acts on `ℤ^d`
by addition. -/
def stepVec (d : ℕ) (e : Step d) : Zd d := Pi.single e.1 (if e.2 then 1 else -1)

/-- The simplex of rows `P_U = Δ_U`: nonnegative functions on the steps summing to one.
A subtype of `Step d → ℝ`, hence with the induced (Borel of the subspace) σ-field. -/
abbrev Row (d : ℕ) := {p : Step d → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}

/-- Environments `Ω = P_U^{ℤ^d}`, with the product σ-field (instance `MeasurableSpace.pi`). -/
abbrev Env (d : ℕ) := Zd d → Row d

/-- Strict ellipticity (`eq:ellipticity`): almost every row has every entry positive. -/
def StrictElliptic {d : ℕ} (μ : Measure (Row d)) : Prop :=
  μ {p : Row d | ∀ e, 0 < p.1 e} = 1

/-- Uniform ellipticity: some `κ > 0` with every entry of almost every row at least `κ`. -/
def UnifElliptic {d : ℕ} (ν : Measure (Row d)) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ν {p : Row d | ∀ e, κ ≤ p.1 e} = 1

/-- The σ-field `𝒢_n = σ(ω, X_0, …, X_n)`. -/
def hist {Ξ : Type} [MeasurableSpace Ξ] {d : ℕ} (env : Ξ → Env d) (X : ℕ → Ξ → Zd d) (n : ℕ) :
    MeasurableSpace Ξ :=
  MeasurableSpace.comap (fun ξ => (env ξ, fun i : Fin (n + 1) => X i ξ)) inferInstance

/-- The joint law of environment and walk started at `x`, characterized (not constructed):
on a probability space `(Ξ, P)` there are an environment `env` with law `μ^{⊗ℤ^d}`
(`Measure.infinitePi`) and a path `X`, `X_0 = x` a.s., and
`P(X_{n+1} = X_n + e | ω, X_0,…,X_n) = ω(X_n, e)` a.s. for every `n` and step `e`.
Then the quenched law is the conditional law given `env`, and the annealed law of a path event
`B` is `P (X ⁻¹ B)`, which handles the measurability of `ω ↦ P_{x,ω}(B)` (it is the
conditional probability, a measurable function of `env`). -/
structure IsWalk {Ξ : Type} [MeasurableSpace Ξ] (d : ℕ) (μ : Measure (Row d)) (x : Zd d)
    (P : Measure Ξ) (env : Ξ → Env d) (X : ℕ → Ξ → Zd d) : Prop where
  env_meas : Measurable env
  X_meas : ∀ n, Measurable (X n)
  env_law : P.map env = Measure.infinitePi (fun _ : Zd d => μ)
  start : ∀ᵐ ξ ∂P, X 0 ξ = x
  step : ∀ (n : ℕ) (e : Step d),
    condExp (hist env X n) P
        (({ξ | X (n + 1) ξ = X n ξ + stepVec d e}).indicator (fun _ => (1 : ℝ)))
      =ᵐ[P] fun ξ => (env ξ (X n ξ)).1 e

/-- Real dot product on `ℝ^d`. -/
def dotR {d : ℕ} (v u : Fin d → ℝ) : ℝ := ∑ i, v i * u i

/-- A lattice point cast to `ℝ^d`. -/
def castvec {d : ℕ} (z : Zd d) : Fin d → ℝ := fun i => (z i : ℝ)

/-- The event `A_ℓ = {X_n · ℓ → +∞}`. -/
def A {Ξ : Type} {d : ℕ} (X : ℕ → Ξ → Zd d) (ℓ : Fin d → ℝ) : Set Ξ :=
  {ξ | Tendsto (fun n => dotR (castvec (X n ξ)) ℓ) atTop atTop}

/-- The event `{X_n / n → v}` in `ℝ^d` (product topology, which is the Euclidean one). -/
def VelEv {Ξ : Type} {d : ℕ} (X : ℕ → Ξ → Zd d) (v : Fin d → ℝ) : Set Ξ :=
  {ξ | Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • castvec (X n ξ)) atTop (𝓝 v)}

/-- The ballistic event `liminf X_n·ℓ/n > 0`, stated as: there is `c > 0` (chosen per path,
inside the event) with `X_n·ℓ/n ≥ c` eventually. For real sequences this is equivalent to
`liminf > 0` in the extended reals, and avoids the junk `liminf` of an unbounded-below
real sequence. -/
def BallisticEv {Ξ : Type} {d : ℕ} (X : ℕ → Ξ → Zd d) (ℓ : Fin d → ℝ) : Set Ξ :=
  {ξ | ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ dotR (castvec (X n ξ)) ℓ / n}

/-- The Euclidean unit sphere `S^{d-1}` as a subset of `Fin d → ℝ` (which carries the sup
norm, so the sphere is defined through the sum of squares, not `Metric.sphere`). -/
def Sphere (d : ℕ) : Set (Fin d → ℝ) := {u | ∑ i, u i ^ 2 = 1}

/-! ## O151, `zeroone.tex` (d ≥ 3, strict ellipticity, any ℓ ≠ 0) -/

theorem readingZeroOne (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Row d)) [IsProbabilityMeasure μ]
    (hμ : StrictElliptic μ) (ℓ : Fin d → ℝ) (hℓ : ℓ ≠ 0)
    {Ξ : Type} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (env : Ξ → Env d) (X : ℕ → Ξ → Zd d) (hW : IsWalk d μ 0 P env X) :
    P (A X ℓ) = 0 ∨ P (A X ℓ) = 1 := sorry

/-! ## O151, `ballisticity.tex` (d ≥ 2, uniform ellipticity) -/

/-- Theorem thm:main. The vector `v` is deterministic (an element of `ℝ^d`). -/
theorem readingBallisticityMain (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifElliptic ν) (ℓ : Fin d → ℝ) (hℓ : ℓ ∈ Sphere d)
    {Ξ : Type} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (env : Ξ → Env d) (X : ℕ → Ξ → Zd d) (hW : IsWalk d ν 0 P env X)
    (htr : P (A X ℓ) = 1) :
    ∃ v : Fin d → ℝ, 0 < dotR v ℓ ∧ P (VelEv X v) = 1 := sorry

/-- The "in particular" sentence: directional transience gives ballisticity. -/
theorem readingBallisticityInParticular (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifElliptic ν) (ℓ : Fin d → ℝ) (hℓ : ℓ ∈ Sphere d)
    {Ξ : Type} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (env : Ξ → Env d) (X : ℕ → Ξ → Zd d) (hW : IsWalk d ν 0 P env X)
    (htr : P (A X ℓ) = 1) :
    P (BallisticEv X ℓ) = 1 := sorry

/-- An almost-sure deterministic vector limit of `X_n / n` is unique. -/
theorem readingVelocityUnique (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifElliptic ν)
    {Ξ : Type} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (env : Ξ → Env d) (X : ℕ → Ξ → Zd d) (hW : IsWalk d ν 0 P env X)
    (v w : Fin d → ℝ) (hv : P (VelEv X v) = 1) (hw : P (VelEv X w) = 1) :
    v = w := sorry

/-- Corollary cor:positive-transience, with its "in particular" sentence as the last clause. -/
theorem readingPositiveTransience (d : ℕ) (hd : 3 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifElliptic ν) (ℓ : Fin d → ℝ) (hℓ : ℓ ≠ 0)
    {Ξ : Type} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (env : Ξ → Env d) (X : ℕ → Ξ → Zd d) (hW : IsWalk d ν 0 P env X)
    (hpos : 0 < P (A X ℓ)) :
    ∃ v : Fin d → ℝ, v ≠ 0 ∧ 0 < dotR v ℓ ∧ P (VelEv X v) = 1 ∧
      {u | u ∈ Sphere d ∧ P (A X u) = 1} = {u | u ∈ Sphere d ∧ 0 < P (A X u)} ∧
      {u | u ∈ Sphere d ∧ 0 < P (A X u)} = {u | u ∈ Sphere d ∧ 0 < dotR v u} ∧
      (∀ u ∈ Sphere d, dotR v u ≤ 0 → P (A X u) = 0) := sorry

/- ## Comments: ambiguities and choices

* Steps: `Step d = Fin d × Bool` (coordinate and sign); `stepVec` is `±` the coordinate
  vector in `ℤ^d = Fin d → ℤ`; a step acts by addition `x + stepVec e`.
* Rows: subtype of `Step d → ℝ` (nonnegative, sum one); σ-field is the subtype σ-field, which
  is the Borel σ-field of the subspace since `Step d → ℝ` is second countable.
* Environment `Env d = Zd d → Row d` has the product σ-field. The product law is Mathlib's
  `Measure.infinitePi` (an `if` on probability-ness; `μ` is a probability measure in every
  claim so it is the genuine product).
* The walk is CHARACTERIZED, not constructed (no Ionescu-Tulcea). `IsWalk` asks for a probability
  space carrying an environment with the right law and a path with `X_0 = 0` a.s. and the
  one-step conditional probabilities given `ω` and the past (`hist`). Such objects exist by
  the Ionescu-Tulcea theorem (take `Ξ = Env d × (ℕ → ℤ^d)`). The conditions determine the finite
  dimensional law of the path by induction on `n` (given `ω`, `X_0..X_n` the law of `X_{n+1}`
  is fixed), hence determine the probability of every path event, in particular of `A_ℓ`
  and the velocity events; the claims quantify over all such `(Ξ, P, env, X)`, so they are
  claims about the annealed law, independent of the representative. The existence is not
  proved here; a reading with no walk model would be vacuous, but one exists. `Ξ : Type`
  (universe 0) is no restriction since the canonical model lives there.
* Annealed law `P_0(B)` is `P (event)`; `P` is only an outer measure on non-measurable sets.
  The events `A_ℓ`, `{X_n/n → v}` are measurable (limits of measurable sequences), so there
  is no ambiguity. Probabilities are `ℝ≥0∞`-valued, compared with `0` and `1` directly.
* `A_ℓ`: `X_n·ℓ → +∞` via `Tendsto … atTop atTop` of the real dot product of the cast.
* Zero-one: any fixed `ℓ ≠ 0` in `ℝ^d`, one direction at a time (the walk is fixed, then `ℓ`).
* Ballisticity: `S^{d-1}` as the sum of squares equal one (Euclidean, not sup norm).
  The velocity `v` is existentially quantified after the walk: the text's `v = v(ν)`
  depends only on the row law; since the law of the path is determined by `ν`, per-walk
  and per-law quantification agree. `v · ℓ > 0` as `dotR`.
* "liminf > 0": `∃ c > 0, ∀ᶠ n, c ≤ X_n·ℓ/n`, `c` chosen per path inside the event
  (that is what `liminf > 0` means).
* Uniqueness: two deterministic vectors, each the a.s. limit, are equal (its own theorem;
  the proof is that the intersection of two probability-one events is nonempty).
* Corollary: one existential with `v ≠ 0`, `v·ℓ > 0`, the a.s. limit, the equality of the three
  direction sets (stated as two equalities of sets of `u ∈ S^{d-1}`), and the "in particular"
  sentence as a final clause with the same `v`. Uniform ellipticity is the only hypothesis
  (the strict ellipticity is implied; not restated). The direction `ℓ` and all `u` use the same
  walk `P`, for each fixed deterministic direction.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ReaderC

noncomputable section

/-! Reader C, family `directional` (target O151): zeroone.tex (dimension at least three,
strict ellipticity) and ballisticity.tex (dimension at least two, uniform ellipticity).
The common objects (lattice, steps, rows, environment, quenched and annealed laws) are
defined once below: both papers use the same U, the same simplex, the same product law and
the same Markov chain. The settings are kept apart in the two sections. -/

/-! ## Common objects -/

/-- Lattice sites Z^d as integer vectors (Fin d → ℤ). -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The 2d steps U = {±e_1, …, ±e_d}, indexed by pairs (i, b): (i, true) is +e_i and
(i, false) is −e_i. -/
abbrev Step (d : ℕ) := Fin d × Bool

/-- The step vector of an index, as an element of Z^d. -/
def stepVec {d : ℕ} (e : Step d) : Site d :=
  fun j => if j = e.1 then (if e.2 then 1 else -1) else 0

/-- The simplex of rows P_U = Δ_U: nonnegative entries summing to one (this is exactly
the set [0,1]^U with sum one). Its σ-field is the Borel σ-field of the subspace, inherited
from the product σ-field of Step d → ℝ. -/
abbrev Row (d : ℕ) := {p : Step d → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}

/-- Environments Ω = P_U^{Z^d} with the product σ-field. -/
abbrev Env (d : ℕ) := Site d → Row d

/-- Path space (Z^d)^{N_0} with the coordinate σ-field. -/
abbrev Path (d : ℕ) := ℕ → Site d

/-- The product environment law ℙ = μ^{⊗Z^d}, Mathlib's infinite product of probability
measures indexed by the countable set Z^d. -/
def envLaw {d : ℕ} (μ : Measure (Row d)) : Measure (Env d) :=
  Measure.infinitePi fun _ : Site d => μ

/-- Strict ellipticity (zeroone.tex eq:ellipticity): μ-almost every row has all entries
positive. No lower bound. -/
def StrictEll {d : ℕ} (μ : Measure (Row d)) : Prop :=
  μ {p | ∀ e, 0 < p.1 e} = 1

/-- Uniform ellipticity (ballisticity.tex): some κ > 0 with min entry at least κ almost surely. -/
def UnifEll {d : ℕ} (ν : Measure (Row d)) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ν {p | ∀ e, κ ≤ p.1 e} = 1

/-- Transition weight from z to z' under the row ω(z, ·): the sum over steps e with
z' = z + stepVec e. The steps are distinct, so at most one term is nonzero. -/
def stepProb {d : ℕ} (ω : Env d) (z z' : Site d) : ℝ :=
  ∑ e : Step d, if z' = z + stepVec e then (ω z).1 e else 0

/-- The quenched law P_{x,ω} is characterized by its finite-dimensional cylinder
probabilities: Q(X_0 = y_0, …, X_n = y_n) = 1{y_0 = x} ∏_{k<n} ω(y_k, y_{k+1} − y_k),
with the product understood through stepProb (zero unless each step is a unit step).
This is the Markov property P(X_{n+1} = X_n + e | X_0, …, X_n) = ω(X_n, e) written on
cylinders. Such a probability measure exists (Ionescu-Tulcea, Mathlib's Kernel.traj) and
is unique (cylinders form a π-system generating the path σ-field); the claims below quantify
over any family with this property. -/
def IsQuenchedLaw {d : ℕ} (x : Site d) (ω : Env d) (Q : Measure (Path d)) : Prop :=
  IsProbabilityMeasure Q ∧
    ∀ (n : ℕ) (y : Fin (n + 1) → Site d),
      Q {p | ∀ k : Fin (n + 1), p k.1 = y k} =
        ENNReal.ofReal ((if y 0 = x then (1 : ℝ) else 0) *
          ∏ k : Fin n, stepProb ω (y k.castSucc) (y k.succ))

/-- A quenched family: for each start x, a law Q x ω that is the quenched law for every
environment ω, and that is measurable in ω on each measurable event. The measurability is
needed for the annealed integral to be a genuine integral. -/
def IsQuenchedFamily {d : ℕ} (Q : Site d → Env d → Measure (Path d)) : Prop :=
  ∀ x : Site d, (∀ ω : Env d, IsQuenchedLaw x ω (Q x ω)) ∧
    ∀ B : Set (Path d), MeasurableSet B → Measurable (fun ω : Env d => Q x ω B)

/-- The annealed law P_x(B) = ∫ P_{x,ω}(B) ℙ(dω), as a lintegral in [0, ∞]; the environment is
drawn once and the walk then moves in that fixed environment. -/
def annealed {d : ℕ} (μ : Measure (Row d)) (Q : Site d → Env d → Measure (Path d))
    (x : Site d) (B : Set (Path d)) : ℝ≥0∞ :=
  ∫⁻ ω, Q x ω B ∂(envLaw μ)

/-- Dot product of two vectors of ℝ^d. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ j, u j * v j

/-- The Euclidean unit sphere S^{d−1} ⊂ ℝ^d, as the set of vectors with sum of squares one
(a set in Fin d → ℝ, avoiding the sup norm of Mathlib's Fin d → ℝ). -/
def sphere (d : ℕ) : Set (Fin d → ℝ) :=
  {ℓ | ∑ j, ℓ j ^ 2 = 1}

/-- A_ℓ = {X_n · ℓ → +∞} for ℓ ∈ ℝ^d. Measurable, being defined by a Tendsto of measurable
real functions of the path coordinates. -/
def escape {d : ℕ} (ℓ : Fin d → ℝ) : Set (Path d) :=
  {p | Tendsto (fun n : ℕ => dot (fun j => ((p n j : ℤ) : ℝ)) ℓ) atTop atTop}

/-- The event X_n / n → v in ℝ^d (coordinatewise, equal to convergence in the Euclidean
topology). -/
def velocityEvent {d : ℕ} (v : Fin d → ℝ) : Set (Path d) :=
  {p | Tendsto (fun n : ℕ => fun j => ((n : ℝ)⁻¹) * ((p n j : ℤ) : ℝ)) atTop (𝓝 v)}

/-- The event liminf_n X_n · ℓ / n > 0, written as: there is a positive c, chosen per path
and inside the event, with c ≤ X_n · ℓ / n eventually. For a real liminf this is equivalent
to liminf > 0 (including +∞). -/
def ballisticEvent {d : ℕ} (ℓ : Fin d → ℝ) : Set (Path d) :=
  {p | ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, c ≤ ((n : ℝ)⁻¹) * dot (fun j => ((p n j : ℤ) : ℝ)) ℓ}

/-! ## Part 1: directional zero-one law (zeroone.tex) -/

/-- Theorem thm:main of zeroone.tex: for d ≥ 3, every i.i.d. environment law μ with strict
ellipticity, and every fixed nonzero ℓ ∈ ℝ^d, the annealed escape probability from 0 in
direction ℓ is 0 or 1. The quenched family is any family with the quenched-law property. -/
theorem zeroOne_main (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Row d)) [IsProbabilityMeasure μ]
    (hμ : StrictEll μ) (Q : Site d → Env d → Measure (Path d)) (hQ : IsQuenchedFamily Q)
    (ℓ : Fin d → ℝ) (hℓ : ℓ ≠ 0) :
    annealed μ Q 0 (escape ℓ) = 0 ∨ annealed μ Q 0 (escape ℓ) = 1 := by
  sorry

/-! ## Part 2: directional transience implies ballisticity (ballisticity.tex) -/

/-- Theorem thm:main of ballisticity.tex: for d ≥ 2, uniform ellipticity, and ℓ on the
Euclidean unit sphere with P_0(A_ℓ) = 1, there is a deterministic vector v with v · ℓ > 0 and
P_0(X_n / n → v) = 1. -/
theorem directional_implies_velocity (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifEll ν) (Q : Site d → Env d → Measure (Path d))
    (hQ : IsQuenchedFamily Q) (ℓ : Fin d → ℝ) (hℓ : ℓ ∈ sphere d)
    (hA : annealed ν Q 0 (escape ℓ) = 1) :
    ∃ v : Fin d → ℝ, 0 < dot v ℓ ∧ annealed ν Q 0 (velocityEvent v) = 1 := by
  sorry

/-- The "in particular" sentence of ballisticity.tex: under the same hypotheses the walk is
ballistic in the direction ℓ, that is P_0(liminf X_n · ℓ / n > 0) = 1. -/
theorem directional_implies_ballistic (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifEll ν) (Q : Site d → Env d → Measure (Path d))
    (hQ : IsQuenchedFamily Q) (ℓ : Fin d → ℝ) (hℓ : ℓ ∈ sphere d)
    (hA : annealed ν Q 0 (escape ℓ) = 1) :
    annealed ν Q 0 (ballisticEvent ℓ) = 1 := by
  sorry

/-- The almost-sure deterministic vector limit is unique: two vectors that are each the
P_0-almost sure limit of X_n / n are equal. -/
theorem velocity_unique (d : ℕ) (ν : Measure (Row d)) [IsProbabilityMeasure ν]
    (Q : Site d → Env d → Measure (Path d)) (hQ : IsQuenchedFamily Q)
    (v w : Fin d → ℝ) (hv : annealed ν Q 0 (velocityEvent v) = 1)
    (hw : annealed ν Q 0 (velocityEvent w) = 1) :
    v = w := by
  sorry

/-- Corollary cor:positive-transience of ballisticity.tex. For d ≥ 3, uniform ellipticity,
nonzero ℓ ∈ ℝ^d with P_0(A_ℓ) > 0, there is one deterministic nonzero v with v · ℓ > 0 and
P_0(X_n / n → v) = 1, such that for that same v: the sets of unit directions with
P_0(A_u) = 1, with P_0(A_u) > 0, and with v · u > 0 coincide; and P_0(A_u) = 0 for every
unit u with v · u ≤ 0. The equalities are over fixed directions, not simultaneous. -/
theorem positive_transience (d : ℕ) (hd : 3 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifEll ν) (Q : Site d → Env d → Measure (Path d))
    (hQ : IsQuenchedFamily Q) (ℓ : Fin d → ℝ) (hℓ : ℓ ≠ 0)
    (hpos : 0 < annealed ν Q 0 (escape ℓ)) :
    ∃ v : Fin d → ℝ, v ≠ 0 ∧ 0 < dot v ℓ ∧ annealed ν Q 0 (velocityEvent v) = 1 ∧
      {u | u ∈ sphere d ∧ annealed ν Q 0 (escape u) = 1} =
        {u | u ∈ sphere d ∧ 0 < annealed ν Q 0 (escape u)} ∧
      {u | u ∈ sphere d ∧ 0 < annealed ν Q 0 (escape u)} =
        {u | u ∈ sphere d ∧ 0 < dot v u} ∧
      ∀ u ∈ sphere d, dot v u ≤ 0 → annealed ν Q 0 (escape u) = 0 := by
  sorry

/-! ## Comment block: ambiguities and choices

Common objects.
1. U is indexed by Fin d × Bool, with (i, true) = +e_i and (i, false) = −e_i; a step acts on
   Z^d by adding stepVec. Both papers use the same U.
2. P_U is the subtype of Step d → ℝ with nonnegative entries summing to one. This equals the
   text's set of p in [0,1]^U with sum one. Its σ-field is the subspace Borel σ-field.
3. Ω = P_U^{Z^d} carries the product σ-field (Pi measurable space). The product law is
   Mathlib's Measure.infinitePi over the countable index set Z^d. It is the zero measure
   unless every factor is a probability measure; the theorems assume IsProbabilityMeasure.
4. Quenched law. Characterized by cylinder formulas (Markov property on cylinders) rather
   than constructed. Existence holds by Ionescu-Tulcea (Mathlib has Kernel.traj); uniqueness
   by the π-system of cylinders. Each claim quantifies over every family Q with
   IsQuenchedFamily, so the reading is not vacuous.
5. Measurability of ω ↦ Q_ω(B) is part of IsQuenchedFamily, for each measurable B. It is
   a consequence of the cylinder formula; it is imposed rather than derived.
6. Annealed law P_x(B) is a lintegral in [0, ∞], equal to the integral in the text; no
   integrability issue since Q_ω(B) lies in [0, 1].
7. A_ℓ and the velocity event are measurable (defined by Tendsto of measurable real
   functions of coordinates); I do not state measurability of these sets.
8. Path space ℕ → Z^d with the coordinate σ-field (ℕ_0 indexing, as in the text).
9. Strict ellipticity: μ-almost every row has all entries positive. The text's "almost surely"
   is μ-almost surely per row, and by countability ω(x,e) > 0 for all x, e almost surely.
10. Uniform ellipticity: a constant κ > 0 with min entry at least κ almost surely (the text's
    ν(min ≥ κ) = 1). The corollary's hypothesis is uniform ellipticity, which implies strict
    ellipticity; that implication is the text's proof, not a claim stated here.
11. Velocity event: X_n / n → v coordinatewise (product topology on Fin d → ℝ), equivalent to
    Euclidean convergence. v is deterministic (a fixed vector).
12. Ballistic event: liminf_n X_n · ℓ / n > 0, written as existence of c > 0 (chosen per path,
    inside the event) with c ≤ X_n · ℓ / n eventually. This is equivalent to liminf > 0
    (liminf = +∞ allowed). Mathlib's real liminf is avoided.
13. Unit sphere: Euclidean, {ℓ : Σ ℓ_j² = 1}, as a set of Fin d → ℝ. Dot product is the
    real dot product, cast from integer coordinates.
14. escape ℓ: {X_n · ℓ → +∞}, Tendsto to atTop on ℝ. The same for every nonzero multiple of ℓ.
15. Zero-one (zeroone.tex): the statement is for one fixed direction ℓ at a time. No
    exceptional null set uniform in ℓ.
16. Corollary: the quantifier is one existential over v, covering the velocity, the three
    direction-set equalities, and the closed-hemisphere vanishing. The equalities are of sets of
    unit vectors u with fixed deterministic directions.
17. The uniqueness theorem holds for any ν with a quenched family, so it is stated without the
    ellipticity hypothesis; d ≥ 1 is all that is needed.
18. Not stated: the proof steps of the corollary, the regeneration and first-moment
    estimates, the Thm-level remarks on no drift or reversibility.
-/

end

end ReaderC

end WrapC
