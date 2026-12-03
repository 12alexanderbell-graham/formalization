import Mathlib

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
