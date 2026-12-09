import Mathlib

/-!
# Blind reading C of `thm:main` (spherical perceptron free energy)

Written only from `BRIEF.md` and `sources/excerpts.tex` of this folder.
Everything below is my own reading; every definition is built here, and only Mathlib names are used.

Modelling decisions (each is listed again in the comment block at the end):

* Time for Brownian motion is `ℝ≥0`, because Mathlib's `IsBrownianReal` is stated on `ℝ≥0`.
  Controls and drifts integrate over real time `t ∈ [0,1]`, and they evaluate the control at `t.toNNReal`.
* Brownian motion is `IsBrownianReal B P` (Mathlib: finite-dimensional laws and a.s. continuous paths),
  plus adaptedness `Measurable[F t] (B t)` and independence of the future increment `B t - B s` from `F s`
  (so `B` is an `F`-Brownian motion). `F` is a parameter. The usual choice is the augmented natural
  filtration of `B`, and I do not build it here, so the claim is stated for every `F` that makes `B` an
  `F`-Brownian motion. The value of `V` depends on `F` in general.
* The uniform probability measure on the sphere of radius `√N` is the normalised scaled Haar-to-sphere
  measure `Measure.toSphere` (Mathlib). It is a probability measure only for `N ≥ 1`.
* Patterns are i.i.d. standard Gaussian vectors in `EuclideanSpace ℝ (Fin N)`, by Mathlib's `stdGaussian`.
* The pattern count is `⌊αN⌋₊` (`Nat.floor`), which equals `⌊αN⌋` since `αN ≥ 0`.
-/

noncomputable section

namespace ReaderPC

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-! ## Sphere, uniform probability measure, patterns -/

/-- Ambient space `ℝ^N` with its Euclidean structure. -/
abbrev Ambient (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- `S_N = {x : ‖x‖² = N}`, the sphere of radius `√N`. (Documentation only; the measure below is
built from Mathlib's sphere measure, not from this set.) -/
def sphereSet (N : ℕ) : Set (Ambient N) := {x | ‖x‖ ^ 2 = (N : ℝ)}

/-- Uniform probability measure `σ_N` on the sphere of radius `√N`: the Haar-to-sphere measure of the unit
sphere, scaled by `√N` onto the sphere of radius `√N`, then divided by its total mass.
For `N = 0` the unit sphere is empty and the total mass is `0`, so `σ_0` is junk (it is not a probability
measure); the theorem only concerns `N → ∞`. -/
def unifSphere (N : ℕ) : Measure (Ambient N) :=
  let μS : Measure (Metric.sphere (0 : Ambient N) 1) := (volume : Measure (Ambient N)).toSphere
  (μS Set.univ)⁻¹ •
    Measure.map (fun y : Metric.sphere (0 : Ambient N) 1 => Real.sqrt (N : ℝ) • (y : Ambient N)) μS

/-- Number of patterns `M_N = ⌊αN⌋`. -/
def numPatterns (α : ℝ) (N : ℕ) : ℕ := ⌊α * (N : ℝ)⌋₊

/-- Hypothesis on a pattern array `G N a : Ξ → Ambient N` (`a : Fin (numPatterns α N)`): a probability
measure `Q` under which, for each `N`, the patterns are independent and each is standard Gaussian. -/
def IsPatternArray (α : ℝ) {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
    (G : (N : ℕ) → Fin (numPatterns α N) → Ξ → Ambient N) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ N : ℕ,
    (∀ a, Measurable (G N a)) ∧
    iIndepFun (fun a => G N a) Q ∧
    ∀ a, Q.map (G N a) = stdGaussian (Ambient N)

/-! ## Hamiltonian and pressure -/

/-- `H_N(x) = ∑_a φ(g^a · x / √N)` for patterns `g : Fin M → ℝ^N`. -/
def hamiltonian (φ : BoundedContinuousFunction ℝ ℝ) {N M : ℕ} (g : Fin M → Ambient N) (x : Ambient N) : ℝ :=
  ∑ a, φ (inner ℝ (g a) x / Real.sqrt (N : ℝ))

/-- `p_N = (1/N) log ∫_{S_N} e^{β H_N} dσ_N`, for patterns `g`. Positive log-partition pressure.
For `N ≥ 1` the integrand is continuous, bounded, and positive, σ_N is a probability measure, so the
integral is in `(0,∞)` and `Real.log` is not applied to a junk value. If `⌊αN⌋ = 0` the sum is empty,
`H_N = 0`, the integral is `1`, and `p_N = 0`. For `N = 0` the value is junk (see `unifSphere`). -/
def pressure (α β : ℝ) (φ : BoundedContinuousFunction ℝ ℝ) (N : ℕ) (g : Fin (numPatterns α N) → Ambient N) : ℝ :=
  (N : ℝ)⁻¹ * Real.log (∫ x, Real.exp (β * hamiltonian φ g x) ∂(unifSphere N))

/-- The random pressure `p_N(ω)` on a pattern space `Ξ`. -/
def pN (α β : ℝ) (φ : BoundedContinuousFunction ℝ ℝ) {Ξ : Type*} (G : (N : ℕ) → Fin (numPatterns α N) → Ξ → Ambient N)
    (N : ℕ) (ω : Ξ) : ℝ :=
  pressure α β φ N (fun a => G N a ω)

/-! ## Brownian motion with a filtration -/

/-- `B` is a standard Brownian motion for the filtration `F` under `P`.
* `IsBrownianReal B P` (Mathlib): finite-dimensional laws of Brownian motion and a.s. continuous paths.
  (I did not separately verify that this includes `B 0 = 0`; the file does not rely on it.)
* `Measurable[F t] (B t)`: `B` is adapted to `F`.
* `Indep (F s) (σ(B t - B s)) P` for `s ≤ t`: increments after `s` are independent of `F s`. -/
structure IsStdBM {Ωb : Type*} {mΩ : MeasurableSpace Ωb} (P : Measure Ωb) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ωb → ℝ) : Prop where
  brownian : IsBrownianReal B P
  adapted : ∀ t : ℝ≥0, Measurable[F t] (B t)
  indep_incr : ∀ s t : ℝ≥0, s ≤ t →
    ProbabilityTheory.Indep (F s) (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) P

/-- Admissible controls. `v : ℝ≥0 → Ω → ℝ` is admissible when it is strongly progressive for `F`
(Mathlib's `IsStronglyProgressive`) and its expected displayed cost
`E[∫_0^1 m(t) v_t² dt]` is finite. The cost is written as a lintegral (values in `[0,∞]`), so no
junk value appears. The integrand is nonnegative when `m ∈ 𝒰`. -/
def IsAdmissible {Ωb : Type*} {mΩ : MeasurableSpace Ωb} (P : Measure Ωb) (F : Filtration ℝ≥0 mΩ)
    (m : ℝ → ℝ) (v : ℝ≥0 → Ωb → ℝ) : Prop :=
  IsStronglyProgressive F v ∧
    (∫⁻ ω, (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (m t * (v t.toNNReal ω) ^ 2)) ∂P) < ⊤

/-- Value of a control, `E_B[f(B_1 + ∫_0^1 m v dt) - ½ ∫_0^1 m v² dt]`, for an admissible control.
For `m ∈ 𝒰` and admissible `v` the drift is a.s. finite and the integrand is integrable
(`f` is bounded and measurable; the penalty has finite expectation), so this Bochner integral is the
expectation and is not a junk value. -/
def controlValue {Ωb : Type*} {mΩ : MeasurableSpace Ωb} (P : Measure Ωb) (B : ℝ≥0 → Ωb → ℝ)
    (f : BoundedContinuousFunction ℝ ℝ) (m : ℝ → ℝ) (v : ℝ≥0 → Ωb → ℝ) : ℝ :=
  ∫ ω, (f (B 1 ω + ∫ t in (0 : ℝ)..1, m t * v t.toNNReal ω)
        - (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, m t * (v t.toNNReal ω) ^ 2) ∂P

/-- `V_f(m) = sup_v E_B[...]` over admissible controls. The set of values is nonempty (`v = 0` is
admissible with value `E f(B_1)`) and bounded above by `‖f‖_∞` (the penalty is `≥ 0` on `𝒰`), so the
real `sSup` is the genuine supremum here; `sSup` of an empty or unbounded set would be `0` in Lean, but
neither case occurs for `m ∈ 𝒰`. Lean's `sSup` on `ℝ` is used only under these facts. -/
def controlSup {Ωb : Type*} {mΩ : MeasurableSpace Ωb} (P : Measure Ωb) (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ωb → ℝ) (f : BoundedContinuousFunction ℝ ℝ) (m : ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : ℝ≥0 → Ωb → ℝ, IsAdmissible P F m v ∧ r = controlValue P B f m v}

/-! ## The class 𝒰 and the entropy -/

/-- `𝒰`: nondecreasing measurable `m : [0,1] → [0,1]`. Lean functions are `ℝ → ℝ`. Only the restriction
to `[0,1]` matters for every definition here, and any measurable `[0,1]`-valued function extends to a
measurable `ℝ → ℝ` (zero outside `[0,1]`), so this is the same class. -/
def 𝒰 : Set (ℝ → ℝ) :=
  {m | Measurable m ∧ MonotoneOn m (Icc (0 : ℝ) 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, m t ∈ Icc (0 : ℝ) 1}

/-- `D_m(t) = ∫_t^1 m(s) ds` (real-valued; `m` is bounded on `[0,1]`, so the integral is proper). -/
def Dm (m : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in t..1, m s

/-- `S(m) = ½ ∫_0^1 (1/D_m(t) - 1/(1-t)) dt` as an extended nonnegative integral in `ℝ≥0∞`.
* The integrand is built in `ℝ≥0∞`: `(ENNReal.ofReal (Dm m t))⁻¹` (`= ∞` when `D_m(t) = 0`, the value of `1/0`).
* Truncated subtraction in `ℝ≥0∞` is exact here: for `m ∈ 𝒰` one has `D_m(t) ≤ 1 - t`, hence
  `(ofReal D)⁻¹ ≥ (ofReal (1-t))⁻¹`, and the subtrahend is finite on `(0,1)`.
* The integral is over `Ioo 0 1`, avoiding the endpoint `t = 1` where `(ofReal 0)⁻¹ - (ofReal 0)⁻¹ = ∞ - ∞`
  would be junk. This changes nothing, since `{0,1}` is Lebesgue-null.
* A lintegral of a nonnegative function is always defined (it is `∞` when the integrand is not integrable),
  so `S(m) = ∞` when the integrand has infinite integral. -/
def entropy (m : ℝ → ℝ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) * (∫⁻ t in Ioo (0 : ℝ) 1,
    ((ENNReal.ofReal (Dm m t))⁻¹ - (ENNReal.ofReal (1 - t))⁻¹))

/-! ## Free energy and the main statement -/

/-- `𝒫(α,β,φ) = inf_{m ∈ 𝒰} {α V_{βφ}(m) + S(m)}`. The values are in `EReal`: `α V` is real
(`|V| ≤ ‖f‖_∞`), `S(m)` is in `[0,∞]`, and `real + ∞ = ∞` in `EReal`. The infimum is over the
nonempty set `𝒰` (it contains `m ≡ 1`, with `S = 0`), so it is an `EReal` infimum that is `< ∞`.
A trial with `S(m) = ∞` contributes `+∞`. -/
def freeEnergy {Ωb : Type*} {mΩ : MeasurableSpace Ωb} (P : Measure Ωb) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ωb → ℝ) (α : ℝ) (f : BoundedContinuousFunction ℝ ℝ) : EReal :=
  sInf ((fun m : ℝ → ℝ => ((α * controlSup P F B f m : ℝ) : EReal) + (entropy m).toEReal) '' 𝒰)

/-- Main statement, `thm:main`, for every `α, β > 0` and `φ ∈ C_b(ℝ;ℝ)`.
* `𝒫` is the `EReal` value `freeEnergy`. The statement asserts `𝒫` is a real number `L`, because the
  claimed limits are real. That is the content of `∃ L : ℝ` together with `𝒫 = L`.
* `E p_N → L` as `N → ∞` (over all `N : ℕ`, with `N = 0` junk and irrelevant to `atTop`).
* `p_N → L` in probability (`TendstoInMeasure` along `atTop`).
The Brownian motion `(B, P, F)` is an arbitrary `F`-standard Brownian motion on `ℝ≥0`; the claim is
read as "for the given `F`" (see the comment block). `V` uses `β • φ` for `f = βφ`. -/
theorem reading_main
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (φ : BoundedContinuousFunction ℝ ℝ)
    {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
    (G : (N : ℕ) → Fin (numPatterns α N) → Ξ → Ambient N) (hG : IsPatternArray α Q G)
    {Ωb : Type*} {mΩ : MeasurableSpace Ωb} (P : Measure Ωb) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ωb → ℝ) (hB : IsStdBM P F B) :
    ∃ L : ℝ,
      freeEnergy P F B α (β • φ) = (L : EReal) ∧
      Tendsto (fun N : ℕ => ∫ ω, pN α β φ G N ω ∂Q) atTop (𝓝 L) ∧
      TendstoInMeasure Q (fun (N : ℕ) (ω : Ξ) => pN α β φ G N ω) atTop (fun _ : Ξ => L) := by
  sorry

end ReaderPC

/-!
## Ambiguities and choices (reader C)

* Sphere and normalisation: `S_N = {‖x‖² = N}` is the sphere of radius `√N`. `σ_N` is the Haar-to-sphere
  measure of the unit sphere (`Measure.toSphere`) scaled by `√N` and divided by its total mass. It is a
  probability measure for `N ≥ 1` only (`N = 0` gives `0⁻¹ · 0`, junk). Rotation invariance is inherited.
* Gaussian patterns: `stdGaussian (ℝ^N)` is the product of `N(0,1)` coordinates, so the variance is `1`.
  The patterns for each `N` are i.i.d. (`iIndepFun` over `a : Fin ⌊αN⌋₊`). The joint coupling across `N` is
  not fixed; `E p_N` and convergence in probability use only the marginal law at each `N`, so the claim is
  unchanged by the coupling.
* `M_N = ⌊αN⌋`: `Nat.floor (α * N)`, the same as the integer floor since `αN ≥ 0`. If `M_N = 0`, then
  `H_N = 0`, `p_N = 0`.
* Sign: `p_N = (1/N) log ∫ e^{βH_N} dσ_N` (positive log-partition pressure, as in the source).
* Limits: the claim is over `N → ∞` (`atTop` on `ℕ`), so the `N = 0` junk value is irrelevant.
* `𝒰`: `m : ℝ → ℝ` measurable, nondecreasing on `[0,1]`, and `[0,1]`-valued on `[0,1]`. Values outside
  `[0,1]` are unconstrained and never enter a definition, so this equals the class of measurable
  `[0,1] → [0,1]` nondecreasing functions. `m ≡ 1 ∈ 𝒰` gives `S = 0`, so the infimum is over a
  nonempty set.
* `D_m(t) = ∫_t^1 m`. For `m ∈ 𝒰`, `0 ≤ D_m(t) ≤ 1 - t`.
* `S(m)`: `ℝ≥0∞`-valued. The integrand `(ofReal D)⁻¹ - (ofReal (1-t))⁻¹` is built to be exact (see the
  docstring). `1/0 = ∞` and `S(m) = ∞` when the integral diverges. The `½` is `2⁻¹`. Integration is over
  `Ioo 0 1`, not `[0,1]` (the endpoints are Lebesgue-null, but `t = 1` would give `∞ - ∞`).
* Brownian motion: Mathlib's `IsBrownianReal` (finite-dimensional laws and a.s. continuous paths), with
  time `ℝ≥0`. I add adaptedness and independence of future increments from `F s`, so `B` is a standard
  BM for `F`. `F` is a parameter. The "usual filtration" is the augmented natural filtration of `B`. I
  did not build it, so the claim is stated for every `F` that makes `B` an `F`-BM. The value `V` depends on
  `F` in general (larger `F` admits more controls, so `V` can only grow). If the augmented natural
  filtration is meant, the theorem should be applied with that `F`; that is a choice, not a proof.
* Controls: `IsStronglyProgressive F v` (Mathlib's name for progressive measurability). The cost
  `E ∫_0^1 m v²` is a lintegral with finiteness required, so no junk. Control values are `ℝ`, and `V_f(m)` is
  the real `sSup` over admissible controls. The set contains `v = 0` and is bounded by `‖f‖_∞`, so the
  `sSup` is the genuine supremum for `m ∈ 𝒰`. The `E_B` is over `P`, the same space that carries `B`.
* `V_{βφ}` is `controlSup` with `f = β • φ`. `f` is a bounded continuous function (`BoundedContinuousFunction`).
* `𝒫` and infimum: `freeEnergy` is `sInf` in `EReal` of `α V + S(m)` over `𝒰`. `S(m) = ∞` is `⊤` in `EReal`.
  Since `EReal` addition with `⊤` is `⊤`, an infinite-entropy trial contributes `+∞`. The set is nonempty
  and bounded below by `-α‖f‖_∞`, so the infimum is a real number. The theorem asserts this by `∃ L : ℝ`
  with `𝒫 = L`, which is why the statement claims finiteness.
* The convergence in probability is `TendstoInMeasure Q` for the family `N ↦ p_N` against the constant `L`.
* Mathlib names used: `Measure.toSphere`, `stdGaussian`, `IsBrownianReal`, `IsStronglyProgressive`,
  `TendstoInMeasure`, `iIndepFun`, `ProbabilityTheory.Indep`, `Filtration`, `BoundedContinuousFunction`.
-/
