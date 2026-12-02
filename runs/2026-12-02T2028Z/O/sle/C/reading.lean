import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ReaderC

/-!
Reading of the SLE Hausdorff-gauge papers (two excerpts). Definitions are written from the
text; each claim is a theorem whose proof is `sorry`.
-/

/-- The open upper half-plane. -/
def UHP : Set ℂ := {z | 0 < z.im}

/-- Hausdorff gauge on `[0, ∞)`: continuous, nondecreasing, `h 0 = 0`, `h r > 0` for `r > 0`.
Values of `h` on `(-∞, 0)` are unconstrained and never used. -/
def IsHausdorffGauge (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Set.Ici 0) ∧ MonotoneOn h (Set.Ici 0) ∧ h 0 = 0 ∧ ∀ r, 0 < r → 0 < h r

/-- The `δ`-premeasure: infimum over countable covers `(U j)` of `E` by bounded sets of
diameter at most `δ` of `∑ h(diam U j)`. Boundedness is imposed because Mathlib's diameter of
an unbounded set is `0`, which would otherwise make such covers free. -/
noncomputable def hausPre (h : ℝ → ℝ) (δ : ℝ) (E : Set ℂ) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set ℂ) (_ : E ⊆ ⋃ j, U j)
    (_ : ∀ j, Bornology.IsBounded (U j) ∧ Metric.diam (U j) ≤ δ),
    ∑' j, ENNReal.ofReal (h (Metric.diam (U j)))

/-- The `h`-Hausdorff outer measure: `lim_{δ ↓ 0}` of the `δ`-premeasures, written as a
supremum over `δ > 0` (the premeasure is antitone in `δ`). -/
noncomputable def hausH (h : ℝ → ℝ) (E : Set ℂ) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), hausPre h δ E

/-- `μ` restricted to `A` is σ-finite: `A` is covered by countably many sets `F n` with
`μ (F n ∩ A) < ∞`. -/
def IsSigmaFiniteOn (μ : Set ℂ → ℝ≥0∞) (A : Set ℂ) : Prop :=
  ∃ F : ℕ → Set ℂ, A ⊆ ⋃ n, F n ∧ ∀ n, μ (F n ∩ A) < ∞

/-- The explicit gauge `r ^ d * (log log (1/r)) ^ e`. Meaningful (base of the power positive)
for `0 < r < exp (-1)`. -/
noncomputable def explicitGauge (d e : ℝ) (r : ℝ) : ℝ :=
  r ^ d * (Real.log (Real.log (1 / r))) ^ e

/-- `h` agrees with `f` at all sufficiently small radii. The radius bound `r₀ < exp (-1)` keeps
`f` inside its domain of meaningful values. -/
def AgreesAtSmallRadii (h f : ℝ → ℝ) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < Real.exp (-1) ∧ ∀ r, 0 < r → r < r₀ → h r = f r

/-- The domain `D_t` of the chordal Loewner map at time `t` for the curve `γ`: the unbounded
connected component of `ℍ \ γ([0, t])`. -/
def loewnerDomain (γ : ℝ → ℂ) (t : ℝ) : Set ℂ :=
  {z | z ∈ UHP \ γ '' Set.Icc 0 t ∧
    ¬ Bornology.IsBounded (connectedComponentIn (UHP \ γ '' Set.Icc 0 t) z)}

/-- `γ` is the trace of the chordal Loewner chain with driving function `U` and Loewner maps
`g t` (time `t` real; only `t ≥ 0` is constrained). Conditions:
* `γ 0 = 0`, `γ` continuous on `[0, ∞)`, and `γ t ∈ closure ℍ` for `t ≥ 0`;
* `g 0 = id` on `ℍ`;
* for `t ≥ 0`, `g t` is holomorphic on `D_t`, maps it into `ℍ`, and is hydrodynamically
  normalized: `z (g t z - z) → 2 t` as `z → ∞` in `D_t` (so `g t z = z + 2t/z + …`,
  half-plane capacity `2t`);
* the Loewner equation `∂_t g_t(z) = 2 / (g_t(z) - U_t)` holds at each `z ∈ ℍ ∩ D_t`;
* tip: whenever `w n ∈ D_t` and `g_t (w n) = U_t + i/(n+1)`, then `w n → γ t`. -/
def IsLoewnerTrace (γ : ℝ → ℂ) (U : ℝ → ℝ) (g : ℝ → ℂ → ℂ) : Prop :=
  γ 0 = 0 ∧ ContinuousOn γ (Set.Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ (γ t).im) ∧
  (∀ z ∈ UHP, g 0 z = z) ∧
  (∀ t, 0 ≤ t →
    DifferentiableOn ℂ (g t) (loewnerDomain γ t) ∧
    Set.MapsTo (g t) (loewnerDomain γ t) UHP ∧
    Tendsto (fun z => z * (g t z - z)) (Filter.principal (loewnerDomain γ t) ⊓ Bornology.cobounded ℂ)
      (𝓝 (2 * (t : ℂ)))) ∧
  (∀ t, 0 ≤ t → ∀ z ∈ UHP, z ∈ loewnerDomain γ t →
    HasDerivWithinAt (fun s : ℝ => g s z) (2 / (g t z - ((U t : ℝ) : ℂ))) (Set.Ici 0) t) ∧
  (∀ t, 0 ≤ t → ∀ w : ℕ → ℂ, (∀ n, w n ∈ loewnerDomain γ t) →
    (∀ n, g t (w n) = ((U t : ℝ) : ℂ) + Complex.I * (1 / ((n : ℂ) + 1))) →
    Tendsto w atTop (𝓝 (γ t)))

/-- `γ` is chordal SLE_κ from `0` to `∞` on `(Ω, P)`: there is a standard real Brownian motion
`B` (a process indexed by `ℝ≥0`, `IsBrownianReal`) such that almost surely `γ ω` is the
trace of the Loewner chain with driving function `U t = √κ B_t`. -/
def IsChordalSLE {Ω : Type} [MeasurableSpace Ω] (κ : ℝ) (P : Measure Ω) (γ : Ω → ℝ → ℂ) : Prop :=
  ∃ B : Ω → ℝ≥0 → ℝ, IsBrownianReal (fun (t : ℝ≥0) (ω : Ω) => B ω t) P ∧
    ∀ᵐ ω ∂P, ∃ g : ℝ → ℂ → ℂ,
      IsLoewnerTrace (γ ω) (fun t => Real.sqrt κ * B ω t.toNNReal) g

/-! ### Paper 1 -/

/-- Paper 1, Theorem (exact moment gauge): there is a deterministic Hausdorff gauge `h`
(depending only on `κ`) such that almost surely, simultaneously for all real `0 < s < t`,
`0 < H^h(γ[s, t]) < ∞`. Here the SLE is taken on an arbitrary probability space. -/
theorem reading_sle_paper1_exact_gauge (κ : ℝ) (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∃ h : ℝ → ℝ, IsHausdorffGauge h ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : Ω → ℝ → ℂ), IsChordalSLE κ P γ →
        ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 < s → s < t →
          0 < hausH h (γ ω '' Set.Icc s t) ∧ hausH h (γ ω '' Set.Icc s t) < ∞ := by
  sorry

/-- Paper 1, box-mean display: the same gauge (existence stated separately) has
`E H^h(Γ ∩ B_m) < ∞` for `Γ = γ([0, ∞))` and `B_m = [-m, m] + i[0, m]`, for each `m ∈ ℕ`. -/
theorem reading_sle_paper1_box_mean (κ : ℝ) (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∃ h : ℝ → ℝ, IsHausdorffGauge h ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : Ω → ℝ → ℂ), IsChordalSLE κ P γ →
        ∀ m : ℕ,
          ∫⁻ ω, hausH h ((γ ω '' Set.Ici 0) ∩
            {z : ℂ | |z.re| ≤ (m : ℝ) ∧ 0 ≤ z.im ∧ z.im ≤ (m : ℝ)}) ∂P < ∞ := by
  sorry

/-! ### Paper 2 -/

/-- Paper 2, positivity: with `d = 1 + κ/8`, `p = 2 - d`, the gauge `h(r) = r^d (log log (1/r))^{p/2}`
at all sufficiently small radii (with some continuous nondecreasing completion `h`), almost surely
`0 < H^h(γ[s, t])` for all real `0 < s < t`. -/
theorem reading_sle_paper2_positivity (κ : ℝ) (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∃ h : ℝ → ℝ, IsHausdorffGauge h ∧
      AgreesAtSmallRadii h (explicitGauge (1 + κ / 8) ((2 - (1 + κ / 8)) / 2)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : Ω → ℝ → ℂ), IsChordalSLE κ P γ →
        ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 < s → s < t → 0 < hausH h (γ ω '' Set.Icc s t) := by
  sorry

/-- Paper 2, finiteness: same gauge, almost surely `H^h(γ[s, t]) < ∞` for all real `0 < s < t`. -/
theorem reading_sle_paper2_finiteness (κ : ℝ) (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∃ h : ℝ → ℝ, IsHausdorffGauge h ∧
      AgreesAtSmallRadii h (explicitGauge (1 + κ / 8) ((2 - (1 + κ / 8)) / 2)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : Ω → ℝ → ℂ), IsChordalSLE κ P γ →
        ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 < s → s < t → hausH h (γ ω '' Set.Icc s t) < ∞ := by
  sorry

/-- Paper 2, conjunction: positivity and finiteness together, for the same gauge. -/
theorem reading_sle_paper2_conjunction (κ : ℝ) (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∃ h : ℝ → ℝ, IsHausdorffGauge h ∧
      AgreesAtSmallRadii h (explicitGauge (1 + κ / 8) ((2 - (1 + κ / 8)) / 2)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : Ω → ℝ → ℂ), IsChordalSLE κ P γ →
        ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 < s → s < t →
          0 < hausH h (γ ω '' Set.Icc s t) ∧ hausH h (γ ω '' Set.Icc s t) < ∞ := by
  sorry

/-- Paper 2, expected-measure bound: for each `R > 0` there is a finite constant `C_{κ,R}`
(depending on `κ` and `R` only) with `E H^h(Γ ∩ closedBall 0 R) ≤ C_{κ,R}`, where `Γ = γ([0, ∞))`. -/
theorem reading_sle_paper2_expected_ball_bound (κ : ℝ) (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∃ h : ℝ → ℝ, IsHausdorffGauge h ∧
      AgreesAtSmallRadii h (explicitGauge (1 + κ / 8) ((2 - (1 + κ / 8)) / 2)) ∧
      ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0∞, C < ∞ ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (γ : Ω → ℝ → ℂ), IsChordalSLE κ P γ →
          ∫⁻ ω, hausH h ((γ ω '' Set.Ici 0) ∩ Metric.closedBall (0 : ℂ) R) ∂P ≤ C := by
  sorry

/-- Paper 2, corollary: with `g(r) = r^d log log (1/r)` at small radii (`d = 1 + κ/8`), and
`h` the paper 2 gauge, on every event where the Theorem's conclusion holds for `h`, the restriction
of `H^g` to every `γ([s, t])`, `0 < s < t`, is not σ-finite. -/
theorem reading_sle_paper2_corollary_not_sigma_finite (κ : ℝ) (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∃ h g : ℝ → ℝ, IsHausdorffGauge h ∧
      AgreesAtSmallRadii h (explicitGauge (1 + κ / 8) ((2 - (1 + κ / 8)) / 2)) ∧
      IsHausdorffGauge g ∧
      AgreesAtSmallRadii g (fun r => r ^ (1 + κ / 8) * Real.log (Real.log (1 / r))) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : Ω → ℝ → ℂ), IsChordalSLE κ P γ →
        ∀ᵐ ω ∂P,
          (∀ s t : ℝ, 0 < s → s < t →
            0 < hausH h (γ ω '' Set.Icc s t) ∧ hausH h (γ ω '' Set.Icc s t) < ∞) →
          ∀ s t : ℝ, 0 < s → s < t →
            ¬ IsSigmaFiniteOn (hausH g) (γ ω '' Set.Icc s t) := by
  sorry

/-
Ambiguities and choices (comment only):

* Time is real-valued (`γ : Ω → ℝ → ℂ`) and only `t ≥ 0` is constrained; the Brownian motion is
  `ℝ≥0`-indexed (as `IsBrownianReal` requires) and enters through `t.toNNReal`.
* SLE is a property of `γ` on `(Ω, P)`: `IsChordalSLE` says there exists a standard Brownian
  motion `B` (`IsBrownianReal`, so start at 0, Gaussian increments, continuous paths) such that
  almost surely `γ ω` is the trace of the Loewner chain with driving function `√κ B`. The
  Loewner maps `g` are existentially quantified inside the almost-sure clause. No measurability
  of `γ` is assumed; the statements quantify over all such `(Ω, P, γ)`.
* Hulls: the domain `D_t` is the unbounded connected component of `ℍ \ γ([0,t])` (rather than
  the hull). The Loewner maps are required to be holomorphic on `D_t`, into `ℍ`.
* Capacity normalization: `z (g_t z - z) → 2t` as `z → ∞` in `D_t`, i.e. `g_t z = z + 2t/z + o(1/z)`.
* ODE: `HasDerivWithinAt` on `[0, ∞)` at `t`; the derivative is only constrained through the
  values of `s ↦ g s z`, which are junk outside the time interval where `z ∈ D_s` (the
  statement uses whatever `g` gives there). The denominator `g_t z - U_t` never vanishes for
  `z ∈ ℍ` since `g_t z ∈ ℍ` and `U_t ∈ ℝ`, so `2 / (...)` has no division-by-zero junk.
* Trace: `γ(t)` is characterized as the limit of `g_t^{-1}(U_t + i/(n+1))` along any sequence
  of preimages in `D_t` (the sequential form of `lim_{y↓0} g_t^{-1}(U_t + iy)`), together with
  continuity of `γ` on `[0, ∞)`, `γ 0 = 0`, and `Im γ ≥ 0`.
* Hausdorff gauge: on `[0, ∞)` it is continuous, nondecreasing, zero at zero and positive on
  `(0, ∞)`. Values on negative reals are unconstrained and unused (diameters are nonnegative).
* Hausdorff measure: written directly, not via `MeasureTheory.Measure.mkMetric`. Covers are
  indexed by `ℕ` (finite covers padded by `∅`), sets are arbitrary (with the bounded condition
  explained in `hausPre`), `diam ≤ δ`, and the limit `δ ↓ 0` is the supremum over `δ > 0`.
  Values are in `ℝ≥0∞`, so `⊤` is a genuine value (infinite measure), not junk.
* "Simultaneously for every real 0 < s < t": the a.s. event is stated as `∀ᵐ ω, ∀ s t, ...`.
* `h` is required to exist with the Loewner-chain property for every probability space
  carrying SLE_κ (a universal reading of "deterministic": the gauge depends only on `κ`).
* Paper 1 box mean: `B_m = [-m,m] + i[0,m]` is written as a set with `|re| ≤ m`, `0 ≤ im ≤ m`.
  The expectation is a lower Lebesgue integral `∫⁻` (no measurability of `ω ↦ H^h` is
  assumed; the lower integral is the expectation of the quantity in the text). Its gauge is
  stated as an existential separate from Paper 1's theorem; the statement does not force it to be
  the same `h` as in `reading_sle_paper1_exact_gauge` (the text uses one gauge `h_κ`).
* Paper 2 gauge: `d = 1 + κ/8`, `p = 2 - d`, exponent `p/2`. The explicit form is a function of
  `r` with `r ^ d` (rpow, `r > 0`) and `log (log (1/r)) ^ e` (rpow). The base
  `log (log (1/r))` is positive exactly when `r < exp (-1)`; `AgreesAtSmallRadii` demands
  `r₀ < exp (-1)`, so the explicit form is only used where it is meaningful. Radii `r ≥ r₀`
  are covered by "any continuous nondecreasing completion": the existential over `h`.
* "Completion" is read as: `h` is an `IsHausdorffGauge` agreeing with the explicit form on some
  `(0, r₀)`. Whether such a completion exists is part of what the existential asserts.
* Paper 2 Theorem: positivity and finiteness are given as two separate theorems and as their
  conjunction; the same `h` is used in each theorem (each theorem has its own existential).
  The "in particular" box statement `H^h(Γ ∩ ([-m,m] + i[0,m])) < ∞` for `m ≥ 1` is not
  stated separately (it follows from the expected-ball bound on that box in the paper).
* Expected-ball bound: `∃ C < ∞` depending only on `κ, R`, then uniform over the probability
  spaces and SLE realizations. `Γ = γ([0, ∞))` is `γ '' Ici 0`.
* Corollary: "on the event in the Theorem" is read as: for the same `h` as in the Theorem, on each
  realization where the Theorem's conclusion holds, for every `0 < s < t`, the restriction of
  `H^g` to `γ([s, t])` is not σ-finite (for the gauge `g(r) = r^d log log(1/r)` at small radii,
  with some completion `g`). `IsSigmaFiniteOn μ A` says there are countably many sets `F n`
  covering `A` with `μ (F n ∩ A) < ∞`; arbitrary sets are used rather than Borel ones (the
  Hausdorff outer measure is Borel regular and the traces are Borel, so this matches the
  restricted measure's σ-finiteness). `IsSigmaFiniteOn` is the restricted-outer-measure notion
  of σ-finiteness, and "not σ-finite" is its negation.
* Junk avoided: no `ℕ` subtraction, no `x / 0`, no `sSup`/`sInf` on possibly empty sets (the
  infima in `hausPre` are over propositions and `⊤` is the value for no cover), no
  `Nat.card`/`ncard` (the `ℝ≥0∞`-valued measures are used), no `deriv`/`fderiv` (the ODE is
  stated with `HasDerivWithinAt`), and the Bochner integral is replaced by `∫⁻`. The only
  rpow with a possibly non-positive base is `explicitGauge` at radii `≥ exp (-1)` and it is
  excluded by `AgreesAtSmallRadii`.
-/

end ReaderC
