import Mathlib

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace ReaderBzB2

/-- Velocity space ℝ³ with its Euclidean structure and Lebesgue measure. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)
/-- Space variable in the periodic lift ℝ³. -/
abbrev Sp := Fin 3 → ℝ
/-- Phase space (fundamental domain × velocities). -/
abbrev Ph := Sp × Vel
/-- The unit sphere S². -/
abbrev Sph := Metric.sphere (0 : Vel) 1

/-- The fundamental cube [0,1)³ of the torus ℝ³/ℤ³ (volume one). -/
def cube : Set Sp := Set.pi univ (fun _ => Ico (0 : ℝ) 1)

/-- Measure on Ω = 𝕋³ × ℝ³ : Lebesgue on the cube times Lebesgue on ℝ³. -/
noncomputable def Ωμ : Measure Ph := (volume.restrict cube).prod volume

/-- Ordinary area measure on S² (total mass 4π). -/
noncomputable def σ : Measure Sph := (volume : Measure Vel).toSphere

/-- Periodicity in x of a function on the lift. -/
def PerX {α : Type*} (g : Sp → α) : Prop := ∀ x i, g (x + Pi.single i 1) = g x

/-- The Maxwellian. -/
noncomputable def M (v : Vel) : ℝ := (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖v‖ ^ 2) / 2)

/-- Collision quantities. -/
noncomputable def aC (v vs : Vel) (w0 : Sph) : ℝ := inner ℝ (v - vs) (w0 : Vel)
noncomputable def vP (v vs : Vel) (w0 : Sph) : Vel := v - aC v vs w0 • (w0 : Vel)
noncomputable def vsP (v vs : Vel) (w0 : Sph) : Vel := vs + aC v vs w0 • (w0 : Vel)

/-- Gain Q⁺(f,f)(v) in [0,∞] (f ≥ 0 assumed where used). -/
noncomputable def Qplus (f : Vel → ℝ) (v : Vel) : ENNReal :=
  ∫⁻ p : Vel × Sph, ENNReal.ofReal (|aC v p.1 p.2| * f (vP v p.1 p.2) * f (vsP v p.1 p.2))
    ∂(volume.prod σ)

/-- Loss frequency ν_f(v) = 2π ∫ |v-w| f(w) dw. -/
noncomputable def nu (f : Vel → ℝ) (v : Vel) : ENNReal :=
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ w : Vel, ENNReal.ofReal (‖v - w‖ * f w)

/-- Loss Q⁻(f,f)(v) = f(v) ν_f(v). -/
noncomputable def Qminus (f : Vel → ℝ) (v : Vel) : ENNReal := ENNReal.ofReal (f v) * nu f v

/-- Real-valued collision operator; `toReal ∞ = 0` is harmless since clause (ii) forces
finiteness a.e. -/
noncomputable def Qreal (f : Vel → ℝ) (v : Vel) : ℝ := (Qplus f v).toReal - (Qminus f v).toReal

/-- The time-x-slice of a density. -/
def sl (F : ℝ → Ph → ℝ) (t : ℝ) (x : Sp) : Vel → ℝ := fun v => F t (x, v)

/-- Density of the datum. -/
def DatumOK (F₀ : Ph → ℝ) : Prop :=
  Measurable F₀ ∧ (∀ p, 0 ≤ F₀ p) ∧ PerX (fun x => (fun v => F₀ (x, v))) ∧
  (∃ R : ℝ, ∀ x v, R < ‖v‖ → F₀ (x, v) = 0) ∧
  (∫⁻ p, ENNReal.ofReal (F₀ p * (1 + ‖p.2‖ ^ 2 + |Real.log (F₀ p)|)) ∂Ωμ) < ⊤

/-- Relative entropy ℋ_M(F) ∈ [0,∞]; the integrand F log(F/M) - F + M is ≥ 0 (and is M at F = 0). -/
noncomputable def HM (f : Ph → ℝ) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal (f p * Real.log (f p / M p.2) - f p + M p.2) ∂Ωμ

/-- Lower-semicontinuous extension of (A-B) log(A/B) for A,B ≥ 0. -/
noncomputable def Φ (A B : ℝ) : ENNReal :=
  if A = 0 ∧ B = 0 then 0 else if A = 0 ∨ B = 0 then ⊤
  else ENNReal.ofReal ((A - B) * (Real.log A - Real.log B))

/-- Integrand of the entropy dissipation at a point (x,v,v_*,w0), for the density slice. -/
noncomputable def dInt (f : Sp → Vel → ℝ) (q : Ph × (Vel × Sph)) : ENNReal :=
  ENNReal.ofReal |aC q.1.2 q.2.1 q.2.2| *
    Φ (f q.1.1 (vP q.1.2 q.2.1 q.2.2) * f q.1.1 (vsP q.1.2 q.2.1 q.2.2))
      (f q.1.1 q.1.2 * f q.1.1 q.2.1)

/-- Entropy dissipation integrated over the time interval (0,t]:
∫₀ᵗ 𝒟(F(s)) ds, with 𝒟 = ¼ ∫ ... -/
noncomputable def Dint (F : ℝ → Ph → ℝ) (t : ℝ) : ENNReal :=
  (1 / 4 : ENNReal) *
    ∫⁻ r : ℝ × (Ph × (Vel × Sph)), dInt (fun x v => F r.1 (x, v)) r.2
      ∂((volume.restrict (Ioc 0 t)).prod (Ωμ.prod (volume.prod σ)))

/-- Admissible renormalizations β: C¹ on [0,∞), β(0)=0, |β'(z)| ≤ C/(1+z). -/
def BetaOK (β : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 β (Ici 0) ∧ β 0 = 0 ∧
  ∃ C : ℝ, ∀ z, 0 ≤ z → |derivWithin β (Ici 0) z| ≤ C / (1 + z)

/-- Test functions φ(t,x,v): smooth, periodic in x, compact support in [0,∞)×ℝ³_v. -/
def TestOK (φ : ℝ → Sp → Vel → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Sp × Vel => φ p.1 p.2.1 p.2.2) ∧
  (∀ t, PerX (fun x => (fun v => φ t x v))) ∧
  (∃ T : ℝ, ∀ t x v, T ≤ t → φ t x v = 0) ∧
  (∃ R : ℝ, ∀ t x v, R < ‖v‖ → φ t x v = 0)

/-- Test functions ψ(t,x) for local mass conservation. -/
def TestOKx (ψ : ℝ → Sp → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Sp => ψ p.1 p.2) ∧
  (∀ t, PerX (ψ t)) ∧ (∃ T : ℝ, ∀ t x, T ≤ t → ψ t x = 0)

/-- Gain divided by 1+G, and loss divided by 1+G, as functions of (t,x,v). -/
noncomputable def gainW (F : ℝ → Ph → ℝ) (p : ℝ × Ph) : ENNReal :=
  Qplus (sl F p.1 p.2.1) p.2.2 * ENNReal.ofReal (1 / (1 + F p.1 p.2 / M p.2.2))
noncomputable def lossW (F : ℝ → Ph → ℝ) (p : ℝ × Ph) : ENNReal :=
  Qminus (sl F p.1 p.2.1) p.2.2 * ENNReal.ofReal (1 / (1 + F p.1 p.2 / M p.2.2))

/-- Admissible global solution (Definition `def:admissible`), time ranging over t ≥ 0. -/
def Admissible (F₀ : Ph → ℝ) (F : ℝ → Ph → ℝ) : Prop :=
  -- regularity / nonnegativity / periodicity
  Measurable (fun p : ℝ × Ph => F p.1 p.2) ∧
  (∀ t, 0 ≤ t → ∀ p, 0 ≤ F t p) ∧
  (∀ t, 0 ≤ t → PerX (fun x => (fun v => F t (x, v)))) ∧
  -- (i)
  (∀ t, 0 ≤ t → Integrable (F t) Ωμ) ∧
  (F 0 =ᵐ[Ωμ] F₀) ∧
  (∀ ψ : Ph → ℝ, Measurable ψ → (∃ C, ∀ p, |ψ p| ≤ C) →
      ContinuousOn (fun t => ∫ p, F t p * ψ p ∂Ωμ) (Ici 0)) ∧
  (∀ T : ℝ, 0 ≤ T → ∃ C : NNReal, ∀ t ∈ Icc 0 T,
      ∫⁻ p, ENNReal.ofReal (F t p * (1 + ‖p.2‖ ^ 2 + |Real.log (F t p)|)) ∂Ωμ ≤ C) ∧
  -- (ii)
  (∀ T : ℝ, 0 ≤ T →
      AEMeasurable (gainW F) ((volume.restrict (Icc 0 T)).prod Ωμ) ∧
      (∫⁻ p, gainW F p ∂((volume.restrict (Icc 0 T)).prod Ωμ)) < ⊤ ∧
      AEMeasurable (lossW F) ((volume.restrict (Icc 0 T)).prod Ωμ) ∧
      (∫⁻ p, lossW F p ∂((volume.restrict (Icc 0 T)).prod Ωμ)) < ⊤) ∧
  (∀ β : ℝ → ℝ, BetaOK β → ∀ φ : ℝ → Sp → Vel → ℝ, TestOK φ →
      let integrand : ℝ × Ph → ℝ := fun p =>
        M p.2.2 * β (F p.1 p.2 / M p.2.2) *
            (deriv (fun s => φ s p.2.1 p.2.2) p.1 +
              fderiv ℝ (fun y => φ p.1 y p.2.2) p.2.1 (fun i => p.2.2 i)) +
          derivWithin β (Ici 0) (F p.1 p.2 / M p.2.2) *
            Qreal (sl F p.1 p.2.1) p.2.2 * φ p.1 p.2.1 p.2.2
      Integrable integrand ((volume.restrict (Ioi 0)).prod Ωμ) ∧
      (∫ p, integrand p ∂((volume.restrict (Ioi 0)).prod Ωμ)) +
        (∫ p, M p.2 * β (F₀ p / M p.2) * φ 0 p.1 p.2 ∂Ωμ) = 0) ∧
  -- (iii) local mass conservation, with ρ = ∫F dv, j = ∫ v F dv
  (∀ ψ : ℝ → Sp → ℝ, TestOKx ψ →
      let integrand : ℝ × Sp → ℝ := fun q =>
        (∫ v, F q.1 (q.2, v)) * deriv (fun s => ψ s q.2) q.1 +
          fderiv ℝ (fun y => ψ q.1 y) q.2 (fun i => ∫ v : Vel, v i * F q.1 (q.2, v))
      Integrable integrand ((volume.restrict (Ioi 0)).prod (volume.restrict cube)) ∧
      (∫ q, integrand q ∂((volume.restrict (Ioi 0)).prod (volume.restrict cube))) +
        (∫ x in cube, (∫ v, F₀ (x, v)) * ψ 0 x) = 0) ∧
  -- total momentum
  (∀ t, 0 ≤ t → (∫ p, F t p • p.2 ∂Ωμ) = ∫ p, F₀ p • p.2 ∂Ωμ) ∧
  -- energy inequality
  (∀ t, 0 ≤ t →
      (∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2 * F t p) ∂Ωμ) ≤
        ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2 * F₀ p) ∂Ωμ) ∧
  -- entropy inequality
  (∀ t, 0 ≤ t → HM (F t) + Dint F t ≤ HM F₀)

/-- Strong L¹ continuity on [0,T]. -/
def StrongL1On (F : ℝ → Ph → ℝ) (T : ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, Tendsto (fun t => ∫⁻ p, ENNReal.ofReal |F t p - F s p| ∂Ωμ)
    (𝓝[Icc 0 T] s) (𝓝 0)

/-- Gains and losses integrable on [0,T]×Ω (unweighted). -/
def GainLossInt (F : ℝ → Ph → ℝ) (T : ℝ) : Prop :=
  let μT := (volume.restrict (Icc 0 T)).prod Ωμ
  AEMeasurable (fun p : ℝ × Ph => Qplus (sl F p.1 p.2.1) p.2.2) μT ∧
  (∫⁻ p, Qplus (sl F p.1 p.2.1) p.2.2 ∂μT) < ⊤ ∧
  AEMeasurable (fun p : ℝ × Ph => Qminus (sl F p.1 p.2.1) p.2.2) μT ∧
  (∫⁻ p, Qminus (sl F p.1 p.2.1) p.2.2 ∂μT) < ⊤

theorem reading_main :
    ∃ F₀ : Ph → ℝ, DatumOK F₀ ∧
      ∃ F₁ F₂ : ℝ → Ph → ℝ,
        Admissible F₀ F₁ ∧ Admissible F₀ F₂ ∧
        (∃ t, 0 ≤ t ∧ ¬ (F₁ t =ᵐ[Ωμ] F₂ t)) ∧
        ∃ T : ℝ, 0 < T ∧ StrongL1On F₁ T ∧ StrongL1On F₂ T ∧
          GainLossInt F₁ T ∧ GainLossInt F₂ T := sorry

/-
AMBIGUITIES AND CHOICES
* Torus: functions on ℝ³ periodic under ℤ³ (PerX), integrated over the cube [0,1)³ (volume 1).
  Ω-measure Ωμ = (Lebesgue|cube) ⊗ Lebesgue on Vel = EuclideanSpace ℝ (Fin 3). Densities live on the product
  Ph = Sp × Vel, and equality / distinctness is a.e. for Ωμ on the UNCURRIED product (trap 1).
* Density: F : ℝ → Ph → ℝ, pointwise-defined, jointly measurable in (t,x,v) (stronger than a.e. class;
  slices F t are the L¹ classes), nonnegative and periodic for t ≥ 0. Time is ℝ, only t ≥ 0 used.
  F(0)=F₀ is a.e. equality. "Distinct" = for some t ≥ 0 the slices differ on a set of positive Ωμ-measure
  (distinct as elements of C_w([0,∞);L¹)); this implies distinct a.e. in space-time.
* S²: σ = Mathlib's toSphere of Lebesgue (area measure, σ univ = 3·vol(ball) = 4π).
* Q⁺, Q⁻, ν: ENNReal-valued lintegrals of ofReal(nonneg integrands) (F ≥ 0 so no clipping); evaluated pointwise on
  the chosen representative of F(t,x,·). Real Q = toReal Q⁺ − toReal Q⁻ (real subtraction); toReal ∞ = 0 is
  harmless because clause (ii) (finite lintegral of Q^±/(1+G), with AEMeasurable) forces finiteness a.e.
  and the weak formulation only sees a.e. values. 1/(1+G): G = F/M, M > 0, 1+G ≥ 1 so no division by 0.
* ℋ_M, 𝒟: ENNReal-valued lintegrals of ofReal of nonnegative integrands. Φ(A,B) is the lsc extension of
  (A-B)log(A/B): 0 if A=B=0, ⊤ if exactly one vanishes, else (A−B)(log A − log B). F log F at F=0:
  Real.log 0 = 0 so 0·log 0 = 0 (matches 0|log0|=0). The inequality ℋ+∫𝒟 ≤ ℋ₀ uses ENNReal addition (no
  subtraction). ∫₀ᵗ𝒟 is a single joint lintegral over (0,t]×Ω×ℝ³×S² (Tonelli), 𝒟's ¼ factor included.
* β: C¹ on [0,∞) via ContDiffOn ℝ 1 β (Ici 0), β' = derivWithin β (Ici 0); log(1+z) is a nonzero member.
  φ: smooth on ℝ×ℝ³×ℝ³ (restriction of a smooth function to t ≥ 0), periodic, vanishing for t ≥ T and
  |v| > R (nonzero members exist: bump functions). ψ(t,x) for mass: nonzero members exist (bump in t).
  v·∇ₓφ = fderiv in x applied to the vector (v i). Weak formulation integral over (0,∞)×Ω and the integrand is
  required Integrable (it is implied by the other clauses, so this is not an added strength).
* Mass conservation: ρ=∫F dv, j=∫vF dv as Bochner integrals (integrable for a.e. x by (i), so no junk), tested
  against ψ(t,x) only; implies ∫ρ(t) dx = ∫ρ₀ dx. Hence datum 0 forces F=0 a.e.: trivial witness (F₀=0, F₁=0,
  F₂ =0 a.e.) fails distinctness.
* Weak continuity: tested against bounded measurable ψ on Ph (cube × ℝ³), continuity in t ∈ [0,∞) of the Bochner
  integral ∫F(t)ψ (F(t) integrable so no junk). Bounds: lintegral ≤ C on [0,T].
* Energy: lintegral inequality. Momentum: Bochner vector integrals; |v|F ≤ (1+|v|²)F integrable by (i).
* Strong continuity: lintegral of |F t − F s| → 0 within [0,T]. Gains/losses integrable: AEMeasurable and finite
  lintegral over [0,T]×Ω of Q^± (unweighted) for both solutions, some T>0.
-/

end ReaderBzB2
