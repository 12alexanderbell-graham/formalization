import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace ReaderBzB

/-- The torus 𝕋³ = ℝ³/ℤ³ as three copies of `UnitAddCircle = AddCircle 1`; volume is the product
of the Haar measures of total mass 1 (total mass one). -/
abbrev Tor := Fin 3 → UnitAddCircle
/-- Velocity space ℝ³ with Euclidean norm and Lebesgue measure. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)
/-- The unit sphere S². -/
abbrev Sph := Metric.sphere (0 : Vel) 1

/-- Ordinary area measure on S² (Mathlib's `toSphere`: total mass 3·vol(B¹) = 4π). -/
noncomputable def σ : Measure Sph := (volume : Measure Vel).toSphere

/-- Quotient map from the lift ℝ³ (as `Fin 3 → ℝ`) to the torus. -/
def proj (x : Fin 3 → ℝ) : Tor := fun i => ((x i : ℝ) : UnitAddCircle)

/-- translation of a torus point by `ε • v` (v a velocity, lifted). -/
def shift (x : Tor) (v : Vel) (ε : ℝ) : Tor := x + proj (ε • v.ofLp)

/-! ### collision geometry -/
noncomputable def aa (v w : Vel) (nn : Sph) : ℝ := inner ℝ (v - w) (nn : Vel)
noncomputable def vp (v w : Vel) (nn : Sph) : Vel := v - aa v w nn • (nn : Vel)
noncomputable def wp (v w : Vel) (nn : Sph) : Vel := w + aa v w nn • (nn : Vel)

/-- Gain `Q⁺(f,f)(v)` for a nonnegative velocity profile `f` (values in ℝ≥0∞, may be ∞). -/
noncomputable def gain (f : Vel → ℝ) (v : Vel) : ℝ≥0∞ :=
  ∫⁻ p : Vel × Sph,
    ENNReal.ofReal |aa v p.1 p.2| * (ENNReal.ofReal (f (vp v p.1 p.2)) *
      ENNReal.ofReal (f (wp v p.1 p.2))) ∂((volume : Measure Vel).prod σ)

/-- Loss frequency `ν_f(v) = 2π ∫ |v-w| f(w) dw`. -/
noncomputable def nu (f : Vel → ℝ) (v : Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ w : Vel, ENNReal.ofReal (‖v - w‖ * f w)

/-- A density: time, torus point, velocity. -/
abbrev Dens := ℝ → Tor → Vel → ℝ

noncomputable def Qp (F : Dens) (t : ℝ) (x : Tor) (v : Vel) : ℝ≥0∞ := gain (F t x) v
noncomputable def Qm (F : Dens) (t : ℝ) (x : Tor) (v : Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (F t x v) * nu (F t x) v
/-- `Q = Q⁺ - Q⁻` as a real number, used only where both are finite a.e. by (ii). -/
noncomputable def Qr (F : Dens) (t : ℝ) (x : Tor) (v : Vel) : ℝ :=
  (Qp F t x v).toReal - (Qm F t x v).toReal

/-- Maxwellian. -/
noncomputable def M (v : Vel) : ℝ := (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖v‖ ^ 2 / 2)
/-- `G = F / M` (M > 0). -/
noncomputable def Gf (F : Dens) (t : ℝ) (x : Tor) (v : Vel) : ℝ := F t x v / M v

/-- Relative entropy ℋ_M; the integrand is ≥ 0 pointwise, so `ofReal` is exact. -/
noncomputable def HM (f : Tor → Vel → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Tor × Vel, ENNReal.ofReal (f p.1 p.2 * Real.log (f p.1 p.2 / M p.2) - f p.1 p.2 + M p.2)

/-- Lower-semicontinuous extended value of `(A-B) log (A/B)` for `A,B ≥ 0`. -/
noncomputable def dd (A B : ℝ) : ℝ≥0∞ :=
  if A = B then 0 else if A = 0 ∨ B = 0 then ⊤ else ENNReal.ofReal ((A - B) * Real.log (A / B))

/-- Entropy dissipation 𝒟(f). Integration variable `z = (x, v, v_*, ω)`. -/
noncomputable def Dis (f : Tor → Vel → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) * ∫⁻ z : Tor × Vel × Vel × Sph,
    ENNReal.ofReal |aa z.2.1 z.2.2.1 z.2.2.2| *
      dd (f z.1 (vp z.2.1 z.2.2.1 z.2.2.2) * f z.1 (wp z.2.1 z.2.2.1 z.2.2.2))
         (f z.1 z.2.1 * f z.1 z.2.2.1)
      ∂((volume : Measure Tor).prod ((volume : Measure Vel).prod ((volume : Measure Vel).prod σ)))

/-! ### test functions -/

/-- Smooth test φ(t,x,v): smooth on ℝ × ℝ³ × ℝ³ after lifting x, hence periodic in x by
construction; vanishes for t > T or |v| > R. -/
def SmoothTest (φ : ℝ → Tor → Vel → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) × Vel => φ p.1 (proj p.2.1) p.2.2) ∧
  ∃ T R : ℝ, ∀ t x v, (T < t ∨ R < ‖v‖) → φ t x v = 0

/-- Smooth test ψ(t,x), vanishing for t > T. -/
def SmoothTestT (ψ : ℝ → Tor → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) => ψ p.1 (proj p.2)) ∧ ∃ T : ℝ, ∀ t x, T < t → ψ t x = 0

/-- Admissible renormalizing functions β. -/
def GoodBeta (β : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 β (Ici 0) ∧ β 0 = 0 ∧
  ∃ C : ℝ, ∀ z, 0 ≤ z → |derivWithin β (Ici 0) z| ≤ C / (1 + z)

/-- Definition `def:admissible`. -/
def Admissible (F₀ : Tor → Vel → ℝ) (F : Dens) : Prop :=
  -- nonnegative, jointly measurable
  (∀ t x v, 0 ≤ F t x v) ∧ Measurable (fun q : ℝ × Tor × Vel => F q.1 q.2.1 q.2.2) ∧
  -- (i)
  (∀ t, 0 ≤ t → Integrable (fun p : Tor × Vel => F t p.1 p.2)) ∧
  (∀ g : Tor × Vel → ℝ, Measurable g → (∃ C, ∀ p, |g p| ≤ C) →
    ContinuousOn (fun t => ∫ p : Tor × Vel, F t p.1 p.2 * g p) (Ici 0)) ∧
  (F 0 =ᵐ[volume] fun x v => F₀ x v) ∧
  (∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T,
    ∫⁻ p : Tor × Vel, ENNReal.ofReal (F t p.1 p.2 * (1 + ‖p.2‖ ^ 2 + |Real.log (F t p.1 p.2)|))
      ≤ ENNReal.ofReal C) ∧
  -- (ii)
  (∀ T : ℝ,
    (∫⁻ t in Icc 0 T, ∫⁻ p : Tor × Vel,
        Qp F t p.1 p.2 / (1 + ENNReal.ofReal (Gf F t p.1 p.2))) < ⊤ ∧
    (∫⁻ t in Icc 0 T, ∫⁻ p : Tor × Vel,
        Qm F t p.1 p.2 / (1 + ENNReal.ofReal (Gf F t p.1 p.2))) < ⊤) ∧
  (∀ β : ℝ → ℝ, GoodBeta β → ∀ φ : ℝ → Tor → Vel → ℝ, SmoothTest φ →
    ((∫ t in Ioi (0 : ℝ), ∫ p : Tor × Vel,
        (M p.2 * β (Gf F t p.1 p.2) *
            (deriv (fun s => φ s p.1 p.2) t +
              deriv (fun ε : ℝ => φ t (shift p.1 p.2 ε) p.2) 0) +
          derivWithin β (Ici 0) (Gf F t p.1 p.2) * Qr F t p.1 p.2 * φ t p.1 p.2))
      + ∫ p : Tor × Vel, M p.2 * β (F₀ p.1 p.2 / M p.2) * φ 0 p.1 p.2) = 0) ∧
  -- (iii)
  (∀ ψ : ℝ → Tor → ℝ, SmoothTestT ψ →
    ((∫ t in Ioi (0 : ℝ), ∫ x : Tor,
        ((∫ v : Vel, F t x v) * deriv (fun s => ψ s x) t +
          deriv (fun ε : ℝ => ψ t (x + proj (ε • (∫ v : Vel, F t x v • v).ofLp))) 0))
      + ∫ x : Tor, (∫ v : Vel, F₀ x v) * ψ 0 x) = 0) ∧
  (∀ t, 0 ≤ t → ∫ p : Tor × Vel, F t p.1 p.2 • p.2 = ∫ p : Tor × Vel, F₀ p.1 p.2 • p.2) ∧
  (∀ t, 0 ≤ t →
    ∫⁻ p : Tor × Vel, ENNReal.ofReal (‖p.2‖ ^ 2 * F t p.1 p.2) ≤
      ∫⁻ p : Tor × Vel, ENNReal.ofReal (‖p.2‖ ^ 2 * F₀ p.1 p.2)) ∧
  (∀ t, 0 ≤ t →
    HM (F t) + ∫⁻ s in Icc 0 t, Dis (F s) ≤ HM F₀)

/-- Strong L¹ continuity on [0,T₀]. -/
def StrongCont (F : Dens) (T₀ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T₀, Tendsto
    (fun s => ∫⁻ p : Tor × Vel, ENNReal.ofReal |F s p.1 p.2 - F t p.1 p.2|)
    (𝓝[Icc 0 T₀] t) (𝓝 0)

/-- Gain and loss integrable in space-time-velocity on [0,T₀]. -/
def GainLossInt (F : Dens) (T₀ : ℝ) : Prop :=
  (∫⁻ t in Icc 0 T₀, ∫⁻ p : Tor × Vel, Qp F t p.1 p.2) < ⊤ ∧
  (∫⁻ t in Icc 0 T₀, ∫⁻ p : Tor × Vel, Qm F t p.1 p.2) < ⊤

theorem reading_main :
    ∃ F₀ : Tor → Vel → ℝ,
      Measurable (fun p : Tor × Vel => F₀ p.1 p.2) ∧ (∀ x v, 0 ≤ F₀ x v) ∧
      (∃ R : ℝ, ∀ x v, R < ‖v‖ → F₀ x v = 0) ∧
      (∫⁻ p : Tor × Vel,
        ENNReal.ofReal (F₀ p.1 p.2 * (1 + ‖p.2‖ ^ 2 + |Real.log (F₀ p.1 p.2)|))) < ⊤ ∧
      ∃ F₁ F₂ : Dens, Admissible F₀ F₁ ∧ Admissible F₀ F₂ ∧
        (∃ t, 0 ≤ t ∧ ¬ (F₁ t =ᵐ[volume] F₂ t)) ∧
        ∃ T₀ : ℝ, 0 < T₀ ∧ StrongCont F₁ T₀ ∧ StrongCont F₂ T₀ ∧
          GainLossInt F₁ T₀ ∧ GainLossInt F₂ T₀ := sorry

/-
AMBIGUITIES AND CHOICES

* Torus: `Fin 3 → UnitAddCircle`, volume = product of Haar measures, total mass 1.  Smoothness/periodicity
  of tests: tests are functions on the torus, smooth meaning smooth after composing with `proj` from the lift;
  gradient terms v·∇ₓφ are the directional derivative d/dε φ(t, x+εv, v) at ε=0 (no lift section needed).
  Time is ℝ; F is defined for all real t but only t ≥ 0 is constrained (except joint measurability on all
  ℝ × Ω, harmless: extend by 0).
* Density: a function F : ℝ → Tor → Vel → ℝ, nonneg everywhere, jointly Borel measurable (representative),
  F(t) integrable for t≥0. F(0)=F₀ a.e. (as L¹ classes). "Distinct": exists t ≥ 0 with F₁(t) ≠ F₂(t) a.e.
  (different elements of C_w([0,∞);L¹)).
* Q^±: velocity integrals are Lebesgue (∫⁻) in ℝ≥0∞, defined everywhere (possibly ∞), no junk.
  Q⁺ = ∫⁻ |a| F(v')F(v*') over (v_*, ω) w.r.t. volume × σ, σ = Mathlib `toSphere` of Lebesgue (area 4π).
  ν_F = 2π ∫|v-w|F(w)dw as in eq:frequency; Q⁻ = F ν_F.  |a| written via ofReal.
* Q = Q⁺ - Q⁻ in the weak form uses `toReal` of each separately; Q^±/(1+G) integrable forces Q^± < ∞ a.e.
  (1+G finite), so toReal's 0-for-∞ only affects a null set. Integrability of the Bochner integrands of the
  weak formulation (M β(G) ≲ F, β'(G)Q^± ≲ Q^±/(1+G)) follows from (i),(ii); so Bochner junk 0 is not hit.
  Inner ∫ over Ω is Bochner on the product measure, outer over t ∈ (0,∞) (nested as in the source).
* M>0 so G = F/M has no division by zero. F log F at F=0: Real.log 0 = 0 gives 0 = source's convention
  (0|log 0| = 0). In HM, integrand F log(F/M) - F + M ≥ 0 pointwise (M>0), so `ofReal` loses nothing;
  HM ∈ ℝ≥0∞ may be ∞, inequality has no subtraction.
* 𝒟: integrand dd A B with A=F'F'_*, B=FF_*: 0 if A=B (incl. both 0), ⊤ if exactly one is zero (lsc value),
  else (A-B)log(A/B) ≥ 0. Times |a| with 0·∞=0 (when a=0, A=B anyway). Measure on (x,v,v_*,ω) is the
  product measure; 1/4 factor in ℝ≥0∞. Time integral over [0,t] (Icc, same as Ioc).
* Bounds of (i): ∫ F(1+|v|²+|log F|) is lintegral of a nonneg function, bounded by ofReal C for t ∈ [0,T].
* β: ℝ → ℝ with ContDiffOn ℝ 1 on [0,∞), β 0=0, |β'(z)| ≤ C/(1+z) for z ≥ 0 with β' = derivWithin on Ici 0.
  φ: smooth (C^∞) as function on ℝ×ℝ³×ℝ³ after lifting, vanishing for t>T or |v|>R (support in [0,∞)×B_R:
  smooth function on ℝ-extension; equivalent to smooth on [0,∞) by Seeley extension).
* (iii): ρ=∫F dv, j=∫vF dv (Bochner, junk 0 only on a null set of (t,x) since ∫(1+|v|²)F < ∞ a.e.);
  weak form ∫₀^∞∫ρ∂tψ + j·∇ψ + ∫ρ₀ψ(0) = 0 with ψ smooth on [0,∞)×T, compact in time. Momentum: Bochner
  vector integral ∫ v F(t) = ∫ v F₀ (integrable by (i)). Energy/entropy for every t ≥ 0 with lintegrals.
* StrongCont: Tendsto of ∫⁻|F(s)-F(t)| to 0 within Icc 0 T₀ for each t in it. GainLossInt: ∫⁻ over
  [0,T₀]×Ω of Q⁺ and Q⁻ separately < ⊤ (nested Tonelli ∫⁻; Q^± measurable so equals the product integral).
* F₀: measurable, nonneg, supported in |v| ≤ R pointwise, ∫⁻ F₀(1+|v|²+|log F₀|) < ⊤.
-/

end ReaderBzB
