import Mathlib

/-!
# Blind reading A: nonuniqueness for the periodic hard-sphere Boltzmann equation

Source: `sources/excerpts.tex` (abstract; introduction through `thm:main`; section 2 through
`def:admissible` and the paragraph after it). Every definition below is written from that source.
Design notes and the list of ambiguities and choices are in the comment block at the end.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace ReaderBzA

/-- Physical space `ℝ³` (for positions in the periodic lift, and for velocities), with the
Euclidean inner product and norm; its `volume` is Lebesgue measure
(`PiLp.volume_preserving_toLp`). -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ## The torus `𝕋³ = ℝ³/ℤ³` (periodic lift) and the phase space `Ω = 𝕋³ × ℝ³` -/

/-- The integer translation by `k ∈ ℤ³`, as a vector of `ℝ³`. -/
def lat (k : Fin 3 → ℤ) : E := WithLp.toLp 2 (fun i => (k i : ℝ))

/-- A function on `ℝ³` is the lift of a function on `𝕋³ = ℝ³/ℤ³` iff it is `ℤ³`-periodic. -/
def IsPeriodic {α : Type*} (g : E → α) : Prop :=
  ∀ (k : Fin 3 → ℤ) (x : E), g (x + lat k) = g x

/-- The fundamental domain `[0,1)³` of `ℤ³`; Lebesgue measure restricted to it is the
volume-one Haar measure of `𝕋³`. -/
def cube : Set E := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

/-- The measure on `𝕋³` (through the lift): Lebesgue measure on the unit cube, total mass one. -/
def μT : Measure E := volume.restrict cube

/-- The measure `dx dv` on `Ω = 𝕋³_x × ℝ³_v`. Points of `Ω` are pairs `(x, v)`. -/
def μΩ : Measure (E × E) := μT.prod volume

/-- Space-time measure `dt dx dv` on `I × Ω` for a time set `I`. -/
def μST (I : Set ℝ) : Measure (ℝ × (E × E)) := (volume.restrict I).prod μΩ

/-! ## Collision geometry and the collision operator -/

/-- The unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 := Metric.sphere (0 : E) 1

/-- Ordinary area measure on `S²` (total mass `4π`): Mathlib's `toSphere` of Lebesgue measure,
`σ(A) = 3 · vol({r ω : 0 < r < 1, ω ∈ A})`. -/
def σ : Measure S2 := (volume : Measure E).toSphere

/-- `a = (v - v_*) · ω`. -/
def collA (v vs : E) (ω : S2) : ℝ := ⟪v - vs, (ω : E)⟫

/-- `v' = v - a ω`. -/
def vPost (v vs : E) (ω : S2) : E := v - collA v vs ω • (ω : E)

/-- `v_*' = v_* + a ω`. -/
def vsPost (v vs : E) (ω : S2) : E := vs + collA v vs ω • (ω : E)

/-- Gain term `Q⁺(F,F)(v) = ∫_{ℝ³×S²} |a| F(v') F(v_*') dv_* dω` for a velocity profile
`f = F(t,x,·) ≥ 0`, as an extended nonnegative number (it may be `∞`). -/
def Qplus (f : E → ℝ) (v : E) : ℝ≥0∞ :=
  ∫⁻ q : E × S2, ENNReal.ofReal
      (|collA v q.1 q.2| * f (vPost v q.1 q.2) * f (vsPost v q.1 q.2)) ∂(volume.prod σ)

/-- Loss frequency `ν_f(v) = 2π ∫_{ℝ³} |v - w| f(w) dw` (extended nonnegative). -/
def nu (f : E → ℝ) (v : E) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ w, ENNReal.ofReal (‖v - w‖ * f w)

/-- Loss term `Q⁻(F,F)(v) = F(v) ν_F(v)` (extended nonnegative). -/
def Qminus (f : E → ℝ) (v : E) : ℝ≥0∞ := ENNReal.ofReal (f v) * nu f v

/-! ## Maxwellian, relative entropy, entropy dissipation -/

/-- `M(v) = (2π)^{-3/2} e^{-|v|²/2}` (strictly positive). -/
def M (v : E) : ℝ := ((2 * Real.pi) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(‖v‖ ^ 2) / 2)

/-- `G = F / M` (no division by zero: `M > 0`). -/
def G (f : E → ℝ) (v : E) : ℝ := f v / M v

/-- `ℋ_M(F) = ∫_Ω (F log(F/M) - F + M) dx dv` for a density `g(x,v) ≥ 0` on `Ω`.
The integrand equals `M h(F/M)` with `h(z) = z log z - z + 1 ≥ 0` (and `Real.log 0 = 0`
gives `0 log 0 = 0`), so it is nonnegative and `ofReal` does not truncate; `ℋ_M ∈ [0, ∞]`. -/
def HM (g : E → E → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : E × E, ENNReal.ofReal
      (g p.1 p.2 * Real.log (g p.1 p.2 / M p.2) - g p.1 p.2 + M p.2) ∂μΩ

/-- The dissipation integrand `(p - q) log(p/q)` for `p = F'F_*' ≥ 0`, `q = F F_* ≥ 0`, with its
lower-semicontinuous extended value where a factor vanishes: `0` at `p = q = 0`, `+∞` when
exactly one of `p, q` vanishes; for `p, q > 0` the real value is `≥ 0` (no truncation). -/
def dissIntegrand (p q : ℝ) : ℝ≥0∞ :=
  if 0 < p ∧ 0 < q then ENNReal.ofReal ((p - q) * Real.log (p / q))
  else if p = 0 ∧ q = 0 then 0 else ⊤

/-- `𝒟(F) = ¼ ∫_{𝕋³×ℝ³×ℝ³×S²} |a| (F'F_*' - F F_*) log(F'F_*'/(F F_*)) dx dv dv_* dω`,
in `[0, ∞]`, for a density `g(x,v)` on `Ω`. -/
def D (g : E → E → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) *
    ∫⁻ r : E × (E × (E × S2)),
      ENNReal.ofReal |collA r.2.1 r.2.2.1 r.2.2.2| *
        dissIntegrand
          (g r.1 (vPost r.2.1 r.2.2.1 r.2.2.2) * g r.1 (vsPost r.2.1 r.2.2.1 r.2.2.2))
          (g r.1 r.2.1 * g r.1 r.2.2.1)
      ∂(μT.prod (volume.prod (volume.prod σ)))

/-! ## Data, renormalizations, tests -/

/-- `∫_Ω g (1 + |v|² + |log g|) dx dv` in `[0, ∞]` (with `Real.log 0 = 0`, i.e. `0|log 0| = 0`). -/
def massEnergyEntropy (g : E → E → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : E × E, ENNReal.ofReal
      (g p.1 p.2 * (1 + ‖p.2‖ ^ 2 + |Real.log (g p.1 p.2)|)) ∂μΩ

/-- A nonnegative datum `F₀` on `𝕋³ × ℝ³` (measurable, `ℤ³`-periodic in `x`) with finite mass,
energy and absolute entropy. -/
def AdmissibleDatum (F₀ : E → E → ℝ) : Prop :=
  Measurable (fun p : E × E => F₀ p.1 p.2) ∧
  (∀ x v, 0 ≤ F₀ x v) ∧
  (∀ v, IsPeriodic (fun x => F₀ x v)) ∧
  massEnergyEntropy F₀ < ⊤

/-- Admissible renormalizations: `β ∈ C¹`, `β(0) = 0`, `|β'(z)| ≤ C_β/(1+z)` for `z ≥ 0`.
(Taken `C¹` on all of `ℝ`; only its restriction to `[0,∞)` is ever used, and every `C¹`
function on `[0,∞)` extends to a `C¹` function on `ℝ`.) -/
def AdmissibleBeta (β : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 β ∧ β 0 = 0 ∧ ∃ C : ℝ, ∀ z : ℝ, 0 ≤ z → |deriv β z| ≤ C / (1 + z)

/-- Smooth tests `φ(t,x,v)`, periodic in `x`, compactly supported in `[0,∞) × ℝ³_v`
(vanishing for `t ≥ T` or `|v| ≥ R`). -/
def AdmissibleTest (φ : ℝ × (E × E) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧
  (∀ t v, IsPeriodic (fun x => φ (t, (x, v)))) ∧
  ∃ T R : ℝ, ∀ t x v, (T ≤ t ∨ R ≤ ‖v‖) → φ (t, (x, v)) = 0

/-- Smooth tests `ψ(t,x)`, periodic in `x`, compactly supported in `[0,∞)` in time
(`𝕋³` is compact), for the distributional continuity equation. -/
def AdmissibleTestTX (ψ : ℝ × E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
  (∀ t, IsPeriodic (fun x => ψ (t, x))) ∧
  ∃ T : ℝ, ∀ t x, T ≤ t → ψ (t, x) = 0

/-- `∂_t φ` at `p = (t,x,v)`. -/
def dt (φ : ℝ × (E × E) → ℝ) (p : ℝ × (E × E)) : ℝ := fderiv ℝ φ p (1, (0, 0))

/-- `v · ∇_x φ` at `p = (t,x,v)`. -/
def vgradx (φ : ℝ × (E × E) → ℝ) (p : ℝ × (E × E)) : ℝ := fderiv ℝ φ p (0, (p.2.2, 0))

/-- Mass density `ρ(t,x) = ∫ F(t,x,v) dv`. -/
def rho (F : ℝ → E → E → ℝ) (t : ℝ) (x : E) : ℝ := ∫ v, F t x v

/-- Momentum density `j(t,x) = ∫ v F(t,x,v) dv ∈ ℝ³`. -/
def jflux (F : ℝ → E → E → ℝ) (t : ℝ) (x : E) : E := ∫ v, F t x v • v

/-! ## Admissible global solutions (`def:admissible`) -/

/-- Clause (i): `F ∈ C_w([0,∞); L¹(Ω))` (continuity of `t ↦ ∫_Ω F(t) ψ` for every bounded
measurable `ψ`), `F(0) = F₀` in `L¹(Ω)`, and `∫_Ω F(1 + |v|² + |log F|)` uniformly bounded on
bounded time intervals. -/
def ClauseI (F₀ : E → E → ℝ) (F : ℝ → E → E → ℝ) : Prop :=
  (∀ ψ : E × E → ℝ, Measurable ψ → (∃ B : ℝ, ∀ p, |ψ p| ≤ B) →
      ContinuousOn (fun t => ∫ p : E × E, F t p.1 p.2 * ψ p ∂μΩ) (Ici 0)) ∧
  ((fun p : E × E => F 0 p.1 p.2) =ᵐ[μΩ] fun p => F₀ p.1 p.2) ∧
  (∀ T : ℝ, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc 0 T, massEnergyEntropy (F t) ≤ C)

/-- The renormalized weak formulation for one `β` and one test `φ`:
`∫₀^∞∫_Ω [M β(G)(∂_tφ + v·∇_xφ) + β'(G) Q(F,F) φ] + ∫_Ω M β(F₀/M) φ(0) = 0`,
with `Q = Q⁺ - Q⁻` evaluated in `ℝ` (both are finite a.e. by the integrability in clause (ii)),
together with the integrability of both integrands (which also follows from (i)–(ii)). -/
def RenormalizedEq (F₀ : E → E → ℝ) (F : ℝ → E → E → ℝ) (β : ℝ → ℝ)
    (φ : ℝ × (E × E) → ℝ) : Prop :=
  let bulk : ℝ × (E × E) → ℝ := fun p =>
    M p.2.2 * β (G (F p.1 p.2.1) p.2.2) * (dt φ p + vgradx φ p) +
      deriv β (G (F p.1 p.2.1) p.2.2) *
        ((Qplus (F p.1 p.2.1) p.2.2).toReal - (Qminus (F p.1 p.2.1) p.2.2).toReal) * φ p
  let init : E × E → ℝ := fun q =>
    M q.2 * β (F₀ q.1 q.2 / M q.2) * φ (0, q)
  Integrable bulk (μST (Ici 0)) ∧ Integrable init μΩ ∧
    (∫ p, bulk p ∂(μST (Ici 0))) + (∫ q, init q ∂μΩ) = 0

/-- Clause (ii): `Q^±(F,F)/(1+G) ∈ L¹([0,T] × Ω)` for every finite `T`, and the renormalized
equation for every admissible `β` and every admissible test `φ`. -/
def ClauseII (F₀ : E → E → ℝ) (F : ℝ → E → E → ℝ) : Prop :=
  (∀ T : ℝ,
    (AEMeasurable (fun p : ℝ × (E × E) =>
        Qplus (F p.1 p.2.1) p.2.2 / ENNReal.ofReal (1 + G (F p.1 p.2.1) p.2.2)) (μST (Icc 0 T)) ∧
      (∫⁻ p, Qplus (F p.1 p.2.1) p.2.2 / ENNReal.ofReal (1 + G (F p.1 p.2.1) p.2.2)
        ∂(μST (Icc 0 T))) < ⊤) ∧
    (AEMeasurable (fun p : ℝ × (E × E) =>
        Qminus (F p.1 p.2.1) p.2.2 / ENNReal.ofReal (1 + G (F p.1 p.2.1) p.2.2)) (μST (Icc 0 T)) ∧
      (∫⁻ p, Qminus (F p.1 p.2.1) p.2.2 / ENNReal.ofReal (1 + G (F p.1 p.2.1) p.2.2)
        ∂(μST (Icc 0 T))) < ⊤)) ∧
  ∀ β : ℝ → ℝ, AdmissibleBeta β → ∀ φ : ℝ × (E × E) → ℝ, AdmissibleTest φ →
    RenormalizedEq F₀ F β φ

/-- Local mass conservation: `∂_t ρ + ∇_x · j = 0` distributionally on `[0,∞) × 𝕋³` with initial
density `ρ₀ = ∫ F₀ dv`, i.e. for every admissible `ψ(t,x)`:
`∫₀^∞∫_{𝕋³} (ρ ∂_tψ + j · ∇_xψ) dx dt + ∫_{𝕋³} ρ₀ ψ(0) dx = 0`. -/
def LocalMass (F₀ : E → E → ℝ) (F : ℝ → E → E → ℝ) : Prop :=
  ∀ ψ : ℝ × E → ℝ, AdmissibleTestTX ψ →
    let bulk : ℝ × E → ℝ := fun p =>
      rho F p.1 p.2 * fderiv ℝ ψ p (1, 0) + fderiv ℝ ψ p (0, jflux F p.1 p.2)
    let init : E → ℝ := fun x => (∫ v, F₀ x v) * ψ (0, x)
    Integrable bulk ((volume.restrict (Ici 0)).prod μT) ∧ Integrable init μT ∧
      (∫ p, bulk p ∂((volume.restrict (Ici 0)).prod μT)) + (∫ x, init x ∂μT) = 0

/-- Clause (iii): local mass conservation; conservation of total momentum `∫_Ω v F(t)`;
for every `t ≥ 0` the energy inequality `∫_Ω |v|² F(t) ≤ ∫_Ω |v|² F₀` and the entropy
inequality `ℋ_M(F(t)) + ∫₀ᵗ 𝒟(F(s)) ds ≤ ℋ_M(F₀)`. -/
def ClauseIII (F₀ : E → E → ℝ) (F : ℝ → E → E → ℝ) : Prop :=
  LocalMass F₀ F ∧
  (∀ t : ℝ, 0 ≤ t →
    Integrable (fun p : E × E => F t p.1 p.2 • p.2) μΩ ∧
      (∫ p : E × E, F t p.1 p.2 • p.2 ∂μΩ) = ∫ p : E × E, F₀ p.1 p.2 • p.2 ∂μΩ) ∧
  (∀ t : ℝ, 0 ≤ t →
    (∫⁻ p : E × E, ENNReal.ofReal (‖p.2‖ ^ 2 * F t p.1 p.2) ∂μΩ) ≤
      ∫⁻ p : E × E, ENNReal.ofReal (‖p.2‖ ^ 2 * F₀ p.1 p.2) ∂μΩ) ∧
  (∀ t : ℝ, 0 ≤ t →
    HM (F t) + (∫⁻ s in Icc 0 t, D (F s)) ≤ HM F₀)

/-- An admissible global solution with datum `F₀` (`def:admissible`): a nonnegative density
`F(t,x,v)`, jointly measurable in `(t,x,v)` and `ℤ³`-periodic in `x`, satisfying (i)–(iii).
Values at `t < 0` play no role. -/
def Admissible (F₀ : E → E → ℝ) (F : ℝ → E → E → ℝ) : Prop :=
  Measurable (fun p : ℝ × (E × E) => F p.1 p.2.1 p.2.2) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x v, 0 ≤ F t x v) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ v, IsPeriodic (fun x => F t x v)) ∧
  ClauseI F₀ F ∧ ClauseII F₀ F ∧ ClauseIII F₀ F

/-- Strong continuity of `t ↦ F(t) ∈ L¹(Ω)` on `[0,T]`. -/
def StronglyContL1On (F : ℝ → E → E → ℝ) (T : ℝ) : Prop :=
  ∀ t₀ ∈ Icc 0 T,
    Tendsto (fun t => ∫⁻ p : E × E, ENNReal.ofReal |F t p.1 p.2 - F t₀ p.1 p.2| ∂μΩ)
      (𝓝[Icc 0 T] t₀) (𝓝 0)

/-- The collision gain `Q⁺(F,F)` and loss `Q⁻(F,F)` belong to `L¹([0,T] × Ω)`. -/
def GainLossIntegrable (F : ℝ → E → E → ℝ) (T : ℝ) : Prop :=
  (AEMeasurable (fun p : ℝ × (E × E) => Qplus (F p.1 p.2.1) p.2.2) (μST (Icc 0 T)) ∧
    (∫⁻ p, Qplus (F p.1 p.2.1) p.2.2 ∂(μST (Icc 0 T))) < ⊤) ∧
  (AEMeasurable (fun p : ℝ × (E × E) => Qminus (F p.1 p.2.1) p.2.2) (μST (Icc 0 T)) ∧
    (∫⁻ p, Qminus (F p.1 p.2.1) p.2.2 ∂(μST (Icc 0 T))) < ⊤)

/-- `thm:main`. -/
theorem reading_main :
    ∃ F₀ : E → E → ℝ, AdmissibleDatum F₀ ∧
      (∃ R : ℝ, ∀ x v, R < ‖v‖ → F₀ x v = 0) ∧
      ∃ F₁ F₂ : ℝ → E → E → ℝ,
        Admissible F₀ F₁ ∧ Admissible F₀ F₂ ∧
        (∃ t : ℝ, 0 ≤ t ∧
          ¬ ((fun p : E × E => F₁ t p.1 p.2) =ᵐ[μΩ] fun p => F₂ t p.1 p.2)) ∧
        ∃ T : ℝ, 0 < T ∧
          StronglyContL1On F₁ T ∧ StronglyContL1On F₂ T ∧
          GainLossIntegrable F₁ T ∧ GainLossIntegrable F₂ T := sorry

end ReaderBzA

/-!
## Ambiguities and choices

* **Torus.** `𝕋³ = ℝ³/ℤ³` is represented by its periodic lift (the source itself works "in a
  periodic lift"): functions of `x ∈ ℝ³ = EuclideanSpace ℝ (Fin 3)` that are `ℤ³`-periodic
  (`IsPeriodic`, required everywhere of `F₀`, of `F(t)` for `t ≥ 0`, and of tests). Integrals
  over `𝕋³` are over the fundamental domain `cube = [0,1)³` with Lebesgue measure (`μT`, total
  mass one, as the source says). Not `AddCircle`, because the tests need `∇_x` and the transport
  `v·∇_x` needs `x` to live in a vector space.
* **Phase space.** `Ω = 𝕋³ × ℝ³` with `μΩ = μT ⊗ Lebesgue`; space-time `μST I = Leb|_I ⊗ μΩ`.
  Time is `ℝ`; only `t ≥ 0` is ever used (integrals over `Ici 0`, `Icc 0 T`, `Icc 0 t`).
* **What `F` is.** `F : ℝ → E → E → ℝ`, `F t x v`, jointly (Borel) measurable in `(t,x,v)`,
  nonnegative and periodic for `t ≥ 0`. Its `L¹(Ω)`-valued map is `t ↦ [F t]`. Joint
  measurability is the reading of "density `F(t,x,v)`"; it makes all space-time integrals, `Q^±`
  (measurable by Tonelli) and `s ↦ 𝒟(F(s))` honest. It is a possible (mild) strengthening of a
  bare `C_w([0,∞);L¹)` map (choosing representatives jointly measurable with every slice
  correct); it can only make the existence claim harder, never easier.
* **`F(0) = F₀`** is equality in `L¹(Ω)` (a.e.). Bounded velocity support of `F₀` is required
  of the representative everywhere (`R < ‖v‖ → F₀ x v = 0`), which is no loss since one may pick
  the representative.
* **Distinct** = distinct as elements of `C_w([0,∞);L¹(Ω))`: some `t ≥ 0` with `F₁(t) ≠ F₂(t)`
  in `L¹` (not a.e. equal). The source does not say the difference occurs inside the common
  interval (the remark after the theorem suggests it does); I do not require that.
* **Collision geometry.** `a = ⟪v - v_*, ω⟫`, `v' = v - aω`, `v_*' = v_* + aω`, `ω ∈ S²` the unit
  sphere subtype, with `σ = volume.toSphere` (Mathlib: `σ(A) = 3·vol(cone of radius <1 over A)`,
  which is surface area; total `4π`; consistent with `ν_f = 2π∫|v-w| f(w)dw` since
  `∫_{S²} |(v-w)·ω| dω = 2π|v-w|`).
* **`Q^±` pointwise.** For each `(t,x,v)` they are Lebesgue integrals `∫⁻` in `ℝ≥0∞` of
  nonnegative integrands (`F ≥ 0`), possibly `+∞`; `∫_{ℝ³×S²}` uses the product measure
  `Leb ⊗ σ`. `ν_F` is defined by the paper's formula (eq:frequency) and `Q⁻ = F ν_F`; in `ℝ≥0∞`,
  `0·∞ = 0`, matching the convention that `Q⁻ = 0` where `F = 0`.
* **Clause (ii) integrability.** "`Q^±/(1+G) ∈ L¹([0,T]×Ω)`" = a.e.-measurable (in `ℝ≥0∞`) with
  finite `∫⁻`. Division is by `ofReal(1+G) ≥ 1`, never `0` or `∞`. No `toReal` there.
* **Renormalized equation.** Bochner integrals in `ℝ`. `Q = Q⁺ - Q⁻` is taken as
  `(Q⁺).toReal - (Q⁻).toReal`; `toReal ∞ = 0` can only occur on a null set because clause (ii)
  forces `Q^± < ∞` a.e. on `[0,T]×Ω` for every `T`. Both integrands are explicitly required
  `Integrable` (so Mathlib's junk value `0` for non-integrable functions cannot make the identity
  vacuous); this is implied anyway: `|M β(G)| ≤ C_β F`, `|β'(G) Q^±| ≤ C_β Q^±/(1+G)`, and `φ` is
  bounded with support in `t < T`, `|v| < R`. Same for `M β(F₀/M) φ(0)`.
  `β' := deriv β` evaluated at `G ≥ 0`. The bracketed sum `(∫ bulk) + (∫ init) = 0` is
  parenthesized.
* **Class of `β`.** `C¹` on `ℝ` with `β(0) = 0` and `|β'(z)| ≤ C_β/(1+z)` for `z ≥ 0`; this gives
  exactly the same restrictions to `[0,∞)` as `C¹([0,∞))` (one-sided `C¹` functions extend).
* **Class of `φ`.** `C^∞` on `ℝ × ℝ³ × ℝ³` (smooth up to `t = 0`), periodic in `x`, vanishing for
  `t ≥ T` or `|v| ≥ R` (= compact support in `[0,∞) × ℝ³_v`; nonzero values at `t = 0` allowed,
  which is what produces the initial term). `∂_tφ = Dφ(p)(1,0,0)`, `v·∇_xφ = Dφ(p)(0,v,0)`.
* **Local mass conservation.** Written literally with `ρ = ∫F dv`, `j = ∫vF dv` (Bochner; junk `0`
  only where `F(t,x,·)` or `vF(t,x,·)` is not integrable, a null set of `(t,x)` given (i)), in the
  standard weak form with initial density `ρ₀ = ∫F₀ dv` against smooth periodic `ψ(t,x)` with
  compact support in `[0,∞)`; integrability of both integrands is required explicitly.
* **Momentum.** `∫_Ω v F(t) = ∫_Ω v F₀` (vector Bochner integrals in `ℝ³`) for every `t ≥ 0`, with
  integrability of `vF(t)` required explicitly (implied by (i)); `vF₀` is integrable by the datum
  bound.
* **Energy inequality** as `∫⁻` of the nonnegative `|v|²F` (no junk).
* **`ℋ_M` and `𝒟`** are `ℝ≥0∞`-valued `∫⁻`. `ℋ_M`'s integrand `F log(F/M) - F + M = M h(F/M) ≥ 0`;
  `Real.log 0 = 0` gives `F log(F/M) = 0` at `F = 0` (the correct `0 log 0 = 0`), so `ofReal`
  truncates nothing. `𝒟`'s integrand: `(p-q) log(p/q) ≥ 0` for `p,q > 0`; its lower-semicontinuous
  extension is `0` at `p = q = 0` and `+∞` when exactly one vanishes (`dissIntegrand`); times
  `|a|` in `ℝ≥0∞` (where `|a| = 0` and the other factor is `∞`, `0·∞ = 0`; `{a = 0}` is null).
  The `∫_0^t 𝒟(F(s)) ds` is `∫⁻` over `[0,t]`, parenthesized; `𝒟(F(s))` is measurable in `s` by
  joint measurability of `F`, so the lower-integral semantics of `∫⁻` is not exploited.
* **(i) bounds.** `∫_Ω F(1+|v|²+|log F|)` as `∫⁻` (nonnegative integrand, `0|log 0| = 0` via
  `Real.log 0 = 0`), bounded by a finite `C` uniformly for `t ∈ [0,T]`, every `T`. Weak continuity:
  `t ↦ ∫_Ω F(t)ψ` continuous on `[0,∞)` for every bounded Borel `ψ` on `ℝ³ × ℝ³` (only its values on
  `cube × ℝ³` matter, which is every bounded measurable function on `Ω`); the Bochner integrals
  are of integrable functions for `t ≥ 0` by the (i) bound.
* **Theorem extras.** "Strongly continuous in `L¹` on some common initial interval": `∃ T > 0`,
  `t ↦ F(t)` continuous into `L¹(Ω)` on `[0,T]` (as `∫⁻|F(t)-F(t₀)| → 0` within `[0,T]`).
  "Collision gains and losses integrable in space-time-velocity": `Q^±(F,F) ∈ L¹([0,T]×Ω)`
  (a.e.-measurable, finite `∫⁻`), for both solutions, on the same `T`.
* Not formalized: the local cutoff variants (`P`, superscript `b`), which `thm:main` does not use;
  the remark that the definition "on a finite interval uses tests and traces on that interval"
  (the theorem concerns global solutions).
-/
