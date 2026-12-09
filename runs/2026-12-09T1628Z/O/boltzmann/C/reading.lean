import Mathlib

/-! Blind reading C, target O (hard-sphere Boltzmann, nonuniqueness). See the comment block at the end. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace ReaderBzC

/-- Spatial coordinates in a periodic lift `ℝ³`; the torus `𝕋³` is represented by the unit cube. -/
abbrev Xs : Type := Fin 3 → ℝ

/-- Velocity space `ℝ³` with its Euclidean norm. -/
abbrev Vel : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S²` in velocity space. -/
abbrev Sph : Type := Metric.sphere (0 : Vel) 1

/-- Fundamental domain `[0,1)³` of the torus `𝕋³ = ℝ³/ℤ³`. -/
def cube : Set Xs := Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1)

/-- Phase space `Ω = 𝕋³ × ℝ³` with measure `dx dv`; the torus has volume one. -/
noncomputable def μΩ : Measure (Xs × Vel) :=
  ((volume : Measure Xs).restrict cube).prod (volume : Measure Vel)

/-- Ordinary surface measure on `S²` (`Measure.toSphere` is `dim · vol(ball)` normalised, i.e. area). -/
noncomputable def μS : Measure Sph := Measure.toSphere (volume : Measure Vel)

/-- The collision quantity `a = (v - v_*)·ω`. -/
noncomputable def aC (v vs ω : Vel) : ℝ := inner ℝ (v - vs) ω

/-- `v' = v - a ω`. -/
noncomputable def vPrime (v vs ω : Vel) : Vel := v - aC v vs ω • ω

/-- `v'_* = v_* + a ω`. -/
noncomputable def vStar (v vs ω : Vel) : Vel := vs + aC v vs ω • ω

/-- The Maxwellian `M(v) = (2π)^{-3/2} exp(-|v|²/2)`; strictly positive. -/
noncomputable def Mx (v : Vel) : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖v‖ ^ 2) / 2)

/-- Gain `Q⁺(f,f)(x,v) = ∫ |a| f(v') f(v'_*) dv_* dω` for a time slice `f` on `Ω`.
Values are in `ℝ≥0∞` (Lebesgue integral), so no junk value arises. -/
noncomputable def gainQ (f : Xs × Vel → ℝ) (p : Xs × Vel) : ℝ≥0∞ :=
  ∫⁻ q : Vel × Sph,
      ENNReal.ofReal |aC p.2 q.1 (q.2 : Vel)| *
        ENNReal.ofReal (f (p.1, vPrime p.2 q.1 (q.2 : Vel))) *
        ENNReal.ofReal (f (p.1, vStar p.2 q.1 (q.2 : Vel)))
    ∂((volume : Measure Vel).prod μS)

/-- Loss `Q⁻(f,f) = f ν_f` with `ν_f(v) = 2π ∫ |v - w| f(w) dw`, in `ℝ≥0∞`. -/
noncomputable def lossQ (f : Xs × Vel → ℝ) (p : Xs × Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (f p) *
    (ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ w : Vel, ENNReal.ofReal ‖p.2 - w‖ * ENNReal.ofReal (f (p.1, w)) ∂(volume : Measure Vel))

/-- Real collision operator `Q = Q⁺ - Q⁻`, defined as a difference of `toReal`s.
Only used where both parts are finite; this is guaranteed a.e. by clause (ii) of `IsAdmissible`. -/
noncomputable def Qreal (f : Xs × Vel → ℝ) (p : Xs × Vel) : ℝ :=
  (gainQ f p).toReal - (lossQ f p).toReal

/-- `G = F / M` (`M > 0`, so no division by zero). -/
noncomputable def Gof (f : Xs × Vel → ℝ) (p : Xs × Vel) : ℝ := f p / Mx p.2

/-- The relative entropy `ℋ_M(f) = ∫ (f log(f/M) - f + M)`. The integrand is nonnegative pointwise
and `f log(f/M)` is `0` where `f = 0` (since `0 * _ = 0`). Bochner integral; in clause (iii) it is
only used for `f` satisfying the `L log L` bound in clause (i), so the integrand is integrable. -/
noncomputable def Hent (f : Xs × Vel → ℝ) : ℝ :=
  ∫ p, (f p * Real.log (f p / Mx p.2) - f p + Mx p.2) ∂μΩ

/-- The extended value of `(x - y) log (x/y)` for `x, y ≥ 0`:
`0` when both vanish (`0|log 0| = 0`), `+∞` when exactly one vanishes (the lower-semicontinuous
extension), and the ordinary value otherwise. -/
noncomputable def dlog (x y : ℝ) : ℝ≥0∞ :=
  if x = 0 ∧ y = 0 then 0
  else if x = 0 ∨ y = 0 then ⊤
  else ENNReal.ofReal ((x - y) * Real.log (x / y))

/-- Entropy dissipation `𝒟(f) = (1/4) ∫ |a| (f'f'_* - f f_*) log(f'f'_*/(f f_*))`, in `ℝ≥0∞`.
The integration variable is `((x,v),(v_*,ω))`. -/
noncomputable def Dissip (f : Xs × Vel → ℝ) : ℝ≥0∞ :=
  (4 : ℝ≥0∞)⁻¹ *
    ∫⁻ q : (Xs × Vel) × (Vel × Sph),
        ENNReal.ofReal |aC q.1.2 q.2.1 (q.2.2 : Vel)| *
          dlog (f (q.1.1, vPrime q.1.2 q.2.1 (q.2.2 : Vel)) * f (q.1.1, vStar q.1.2 q.2.1 (q.2.2 : Vel)))
            (f q.1 * f (q.1.1, q.2.1))
      ∂(μΩ.prod ((volume : Measure Vel).prod μS))

/-- Admissible test functions: smooth on `ℝ × 𝕋³ × ℝ³` (the torus part via the periodic lift),
periodic in `x`, and vanishing for large `t` or large `|v|` (compact support in `[0,∞) × ℝ³`). -/
def IsTest (φ : ℝ → Xs → Vel → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Xs × Vel => φ q.1 q.2.1 q.2.2) ∧
  (∀ t x v (i : Fin 3), φ t (x + (Pi.single i 1 : Xs)) v = φ t x v) ∧
  ∃ R : ℝ, ∀ t x v, (R < t ∨ R < ‖v‖) → φ t x v = 0

/-- The transport operator `D_t φ = ∂_t φ + v · ∇_x φ`. -/
noncomputable def Dt (φ : ℝ → Xs → Vel → ℝ) (t : ℝ) (x : Xs) (v : Vel) : ℝ :=
  deriv (fun s => φ s x v) t +
    ∑ i : Fin 3, v i * fderiv ℝ (fun y : Xs => φ t y v) x (Pi.single i 1)

/-- Admissible global solution (`def:admissible`), with `F(t) : Ω → ℝ` for each `t`. -/
def IsAdmissible (F0 : Xs × Vel → ℝ) (F : ℝ → Xs × Vel → ℝ) : Prop :=
  -- joint measurability of `(t,x,v) ↦ F`, and nonnegativity for `t ≥ 0`
  Measurable (fun q : ℝ × (Xs × Vel) => F q.1 q.2) ∧
  (∀ t, 0 ≤ t → ∀ p, 0 ≤ F t p) ∧
  -- (i) `F ∈ C_w([0,∞); L¹)`, `F(0) = F₀` a.e., and the bounds on bounded intervals
  (∀ t, 0 ≤ t → Integrable (F t) μΩ) ∧
  (∀ g : Xs × Vel → ℝ, Measurable g → (∃ C : ℝ, ∀ p, |g p| ≤ C) →
      ContinuousOn (fun t => ∫ p, F t p * g p ∂μΩ) (Ici 0)) ∧
  (F 0 =ᵐ[μΩ] F0) ∧
  (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      (∫⁻ p, ENNReal.ofReal (F t p) *
          ENNReal.ofReal (1 + ‖p.2‖ ^ 2 + |Real.log (F t p)|) ∂μΩ) ≤ ENNReal.ofReal C) ∧
  -- (ii) integrability of `Q^±/(1+G)` on `[0,T] × Ω`
  (∀ T : ℝ, 0 ≤ T →
      (∫⁻ q, gainQ (F q.1) q.2 / (1 + ENNReal.ofReal (Gof (F q.1) q.2))
          ∂((volume.restrict (Icc 0 T)).prod μΩ) < ⊤) ∧
      (∫⁻ q, lossQ (F q.1) q.2 / (1 + ENNReal.ofReal (Gof (F q.1) q.2))
          ∂((volume.restrict (Icc 0 T)).prod μΩ) < ⊤)) ∧
  -- (ii) renormalized weak formulation
  (∀ β : ℝ → ℝ, ContDiff ℝ 1 β → β 0 = 0 →
      (∃ C : ℝ, ∀ z : ℝ, 0 ≤ z → |deriv β z| ≤ C / (1 + z)) →
      ∀ φ : ℝ → Xs → Vel → ℝ, IsTest φ →
        (∫ s, (Mx s.2.2 * β (Gof (F s.1) s.2) * Dt φ s.1 s.2.1 s.2.2 +
                deriv β (Gof (F s.1) s.2) * Qreal (F s.1) s.2 * φ s.1 s.2.1 s.2.2)
            ∂((volume.restrict (Ici (0 : ℝ))).prod μΩ)) +
          (∫ p, Mx p.2 * β (F0 p / Mx p.2) * φ 0 p.1 p.2 ∂μΩ) = 0) ∧
  -- (iii) local mass conservation with initial density (test functions independent of `v`)
  (∀ φ : ℝ → Xs → Vel → ℝ, IsTest φ → (∀ t x v w, φ t x v = φ t x w) →
      (∫ s, F s.1 s.2 * Dt φ s.1 s.2.1 s.2.2
          ∂((volume.restrict (Ici (0 : ℝ))).prod μΩ)) +
        (∫ p, F0 p * φ 0 p.1 p.2 ∂μΩ) = 0) ∧
  -- (iii) total momentum conservation
  (∀ t, 0 ≤ t → (∫ p, F t p • p.2 ∂μΩ) = ∫ p, F0 p • p.2 ∂μΩ) ∧
  -- (iii) energy inequality
  (∀ t, 0 ≤ t →
      (∫⁻ p, ENNReal.ofReal (F t p) * ENNReal.ofReal (‖p.2‖ ^ 2) ∂μΩ) ≤
        ∫⁻ p, ENNReal.ofReal (F0 p) * ENNReal.ofReal (‖p.2‖ ^ 2) ∂μΩ) ∧
  -- (iii) entropy inequality (`ℋ_M ≥ 0` pointwise, so `ofReal` is faithful)
  (∀ t, 0 ≤ t →
      ENNReal.ofReal (Hent (F t)) + (∫⁻ s in Icc 0 t, Dissip (F s)) ≤ ENNReal.ofReal (Hent F0))

/-- Reader C's reading of `thm:main`: there is a nonnegative, measurable datum `F₀` with bounded
velocity support and finite `∫ F₀(1 + |v|² + |log F₀|)`, and two admissible solutions with that datum
that are distinct at some time, and on a common interval `[0,T]` are strongly continuous in `L¹`
and have integrable gains and losses. -/
theorem reading_main :
    ∃ (F0 : Xs × Vel → ℝ) (F1 F2 : ℝ → Xs × Vel → ℝ),
      Measurable F0 ∧
      (∀ p, 0 ≤ F0 p) ∧
      (∃ R : ℝ, ∀ p : Xs × Vel, R < ‖p.2‖ → F0 p = 0) ∧
      (∫⁻ p, ENNReal.ofReal (F0 p) * ENNReal.ofReal (1 + ‖p.2‖ ^ 2 + |Real.log (F0 p)|) ∂μΩ < ⊤) ∧
      IsAdmissible F0 F1 ∧
      IsAdmissible F0 F2 ∧
      (∃ t : ℝ, 0 ≤ t ∧ ¬ (F1 t =ᵐ[μΩ] F2 t)) ∧
      (∃ T : ℝ, 0 < T ∧
        (∀ s ∈ Icc 0 T,
          Tendsto (fun t => ∫⁻ p, ENNReal.ofReal |F1 t p - F1 s p| ∂μΩ) (𝓝[Icc 0 T] s) (𝓝 0) ∧
          Tendsto (fun t => ∫⁻ p, ENNReal.ofReal |F2 t p - F2 s p| ∂μΩ) (𝓝[Icc 0 T] s) (𝓝 0)) ∧
        (∫⁻ q, gainQ (F1 q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod μΩ) < ⊤) ∧
        (∫⁻ q, lossQ (F1 q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod μΩ) < ⊤) ∧
        (∫⁻ q, gainQ (F2 q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod μΩ) < ⊤) ∧
        (∫⁻ q, lossQ (F2 q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod μΩ) < ⊤)) := sorry

/-!
## Comment block: ambiguities and choices (Reader C)

* Torus: functions on `𝕋³` are represented by functions on the lift `ℝ³` (`Xs = Fin 3 → ℝ`), and
  integrals over `𝕋³` are Lebesgue integrals over the fundamental cube `[0,1)³` (`cube`, restricted
  `volume`, total mass 1). Values of `F` off the cube never enter any integral: `Q⁺`, `Q⁻`, `G`, `ℋ`,
  `𝒟` only evaluate `F` at the same `x` in the cube. Periodicity is imposed on test functions
  (`IsTest`), not on `F`. Smoothness of test functions is `ContDiff` on the lift (`(⊤ : ℕ∞)`, i.e. C^∞).
* Velocity: `ℝ³ = EuclideanSpace ℝ (Fin 3)` so `‖·‖` is the Euclidean norm; the Lebesgue measure is
  `volume` on `EuclideanSpace`.
* Collision geometry: `a = inner (v - v_*) ω`, `v' = v - aω`, `v'_* = v_* + aω`, `ω ∈ Metric.sphere 0 1`
  with `μS = Measure.toSphere volume`, i.e. the ordinary area measure (`toSphere_apply_univ` gives
  `3 · vol(B₁) = 4π`). Not checked by a proof here.
* Densities: `F : ℝ → Ω → ℝ` (a pointwise function of `(t, (x,v))`) with joint measurability
  imposed in `IsAdmissible`; each time slice is an element of `L¹(Ω)` by clause (i). Nonnegativity is
  imposed for `t ≥ 0` only (the source is on `[0,∞)`).
* Time: `ℝ`, with all solution clauses quantified over `t ≥ 0` and integrals over `Ici 0`.
* Integrals: Gains, losses, `𝒟`, and the `Q^±/(1+G)` integrability and the `L¹`-continuity are
  `∫⁻` in `ℝ≥0∞` (no junk). `ℋ_M` and the momentum, the renormalized weak form, and the mass form are
  Bochner integrals. A Bochner integral returns `0` for a non-integrable integrand, so these are
  faithful only because the other clauses force integrability (`L log L` bound for `ℋ_M`,
  `|β'(z)| ≤ C/(1+z)` with `|Q| /(1+G) ∈ L¹` for the renormalized term). This is a point a reviewer
  should check.
* `G = F/M` is real with `M > 0` (no division by zero). `Real.log 0 = 0` in Mathlib, so `F log(F/M)`
  is `0` where `F = 0` (since `0 * _ = 0`); this matches `0|log 0| = 0`.
* `Qreal = toReal Q⁺ - toReal Q⁻` is a real function that is wrong only where `Q^±` is `∞`, which is a
  null set by the `L¹` clause (ii). Its use in the renormalized weak form is then the intended one.
* `dlog` implements the lower-semicontinuous extension: `0` for `x = y = 0`, `⊤` when exactly one is `0`,
  and the formula otherwise. The extended value of `|a|·(…)` is `0` when `|a| = 0` by `0 * ⊤ = 0` in
  `ℝ≥0∞`, which agrees with the continuous extension in `a`.
* `𝒟` is `(4 : ℝ≥0∞)⁻¹ * ∫⁻`, with the integrand's domain `Ω × (Vel × Sph)`.
* `ℋ_M` is nonnegative pointwise, so `ENNReal.ofReal (Hent …)` is faithful; the entropy inequality
  is written in `ℝ≥0∞` to avoid `toReal` of `⊤`.
* Test function class `β`: `β : ℝ → ℝ` is `C¹` on all of `ℝ` (not just on `[0,∞)`), with `β 0 = 0`
  and `|β'(z)| ≤ C/(1+z)` for `z ≥ 0`. A `C¹` function on `[0,∞)` extends to a `C¹` function on `ℝ`,
  so this class is the same as the source's up to extension; the values of `β` on `(-∞,0)` never enter.
* Mass conservation: the distributional form `∂_t ρ + ∇·j = 0` with initial density `∫F₀ dv` is
  written as `∫∫ F (∂_t φ + v·∇_x φ) + ∫ F₀ φ(0) = 0` for `v`-independent `φ`. Equivalent for smooth
  `F`, and stated in the same test class.
* "Distinct": `¬ (F₁ t =ᵐ[μΩ] F₂ t)` at some `t ≥ 0`, i.e. distinct as `L¹` elements at some time.
* "Strongly continuous in `L¹` on `[0,T]`": `∫⁻ |F_i(t) - F_i(s)| → 0` as `t → s` within `[0,T]`
  (in `ℝ≥0∞`).
* Positive-measure statements are over `μΩ`; `ℝ≥0∞` truncation never arises (no ℕ subtraction; the
  only subtraction is real).
* `(4 : ℝ≥0∞)⁻¹` is `1/4` in `ℝ≥0∞`; `(2 * Real.pi)` is `2π`; `(2π)^{-3/2}` is `(2π)^(-(3:ℝ)/2)`.
-/

end ReaderBzC
