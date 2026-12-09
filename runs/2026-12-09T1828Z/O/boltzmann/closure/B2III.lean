import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Closure.BTorus
import Closure.BPieces
import Closure.BTest
import Closure.BColl
import Closure.BClauseB
import Closure.AClauseIII

/-!
# W18 `B2III` (run 2026-12-09T1828Z, wave 5): reader B2's clauses (iii)

From a frozen solution `AdmissibleGlobal f₀ F` with a good representative `Ft` (measurable,
nonnegative, `Ft t =ᵐ F t` for `t ≥ 0`) and a datum representative `g₀ =ᵐ f₀`, reader B2's
solution `FB t p = Ft t (liftP p)` with datum `F0B p = g₀ (liftP p)` satisfies the last four
conjuncts of `ReaderBzB2.Admissible F0B FB`: local mass, total momentum, the energy inequality
and the entropy inequality.

## Plan
0. `Ωμ_eq : ReaderBzB2.Ωμ = ReaderBzC.μΩ` (by `rfl`), `σ_eq`, `cube_eq`, `M_eq` (B2's `M` is
   the frozen `maxwellian`), `Φ_eq` (B2's `Φ` is reader C's `dlog`: `log A - log B = log (A/B)`
   when `A, B ≠ 0`, the other cases agree literally).
1. Momentum: `ClosureBz.ClauseB.momentum_clause` after `Ωμ_eq`.
2. Energy: `lintegral_liftP` and `AClauseIII.ofReal_energy'` (whose integrand is B2's
   `ofReal (‖v‖² F)`), then the frozen energy inequality.
3. Entropy: `HM (h ∘ liftP) = ofReal (relativeEntropy h)` (`lintegral_liftP`,
   `AClauseIII.ofReal_relEnt`). For `Dint`, only `≤` is needed, so no measurability:
   `lintegral_prod_le` (Tonelli inequality) splits off the time integral over `Ioc 0 t`; for
   each `s` the inner `(1/4) ∫⁻` is reader C's `Dissip (Ft s ∘ liftP)` (pointwise `Φ_eq`), which
   is `entropyDissipation (Ft s)` (`ClauseB.Dissip_liftP`) `= entropyDissipation (F s)`
   (`entropyDissipation_congr_ae`, `s > 0`); finally `Ioc 0 t ⊆ Icc 0 t`.
4. Local mass. For `ψ` with `TestOKx ψ`, put `G (t, v) = ψ t (ofLp v)` on `ℝ × Velocity`.
   a. `massTest ψ`: the frozen `MassTest` `t x ↦ χ t * ψ t (repX x)`; its lift is `χ t * G`
      (periodicity, `Test.periodic_repX`), so for `t ≥ 0` its transport derivative at `z` is
      `DG (t, torusRepresentative z.1) (1, z.2)`.
   b. `split_G`: `∂ₜψ(t,x) = DG(t,x)(1,0)`, `Dₓψ(t,x) w = DG(t,x)(0,w)` (chain rule). Hence
      B2's integrand equals `bulkB (t,x) = ρ DG(1,0) + DG(0, toLp j)` pointwise.
   c. Frozen integrand `=ᵐ Kf` (`ae_eq_of_ae_slices`), moved by `measurePreserving_liftST`
      to `(vol|Ici 0) × μΩ`, reassociated (`measurePreserving_prodAssoc`) to
      `((vol|Ici 0) × (vol|cube)) × vol`: integrand `fK ((t,x),v) = Ft t (liftP (x,v)) DG(t,x)(1,v)`.
   d. Fubini: `∫ fK((t,x),v) dv = bulkB (t,x)` for `t ≥ 0`, a.e. `x` (`AClauseIII.fiber_split`,
      fibers of `Ft t ∘ liftP` and `(Ft t ∘ liftP) • v` integrable a.e.; `j` via
      `EuclideanSpace.proj`), so `bulkB =ᵐ ∫ fK dv`.
   e. `Ioi 0` and `Ici 0` give the same restricted measure.
   f. Initial term: `∫_cube (∫ g₀(liftP(x,v)) dv) ψ 0 x = ∫ f₀ · massTest.toFun 0` (Fubini,
      periodicity, `integral_liftP`; integrability since `ψ 0` is bounded on the cube).
   g. Combine with `hA.local_mass (massTest ψ)`.
-/

noncomputable section

namespace ClosureBz.B2III

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness ClosureBz.Torus
open scoped ENNReal

/-! ## Step 0: identifications -/

theorem Ωμ_eq : ReaderBzB2.Ωμ = ReaderBzC.μΩ := rfl

theorem cube_eq : ReaderBzB2.cube = ReaderBzC.cube := rfl

theorem σ_eq : ReaderBzB2.σ = ReaderBzC.μS := rfl

instance sFinite_Ωμ : SFinite ReaderBzB2.Ωμ := by
  unfold ReaderBzB2.Ωμ
  infer_instance

instance sFinite_σ : SFinite ReaderBzB2.σ := by
  unfold ReaderBzB2.σ
  infer_instance

theorem M_eq (v : Velocity) : ReaderBzB2.M v = maxwellian v := rfl

theorem Φ_eq (A B : ℝ) : ReaderBzB2.Φ A B = ReaderBzC.dlog A B := by
  unfold ReaderBzB2.Φ ReaderBzC.dlog
  by_cases h1 : A = 0 ∧ B = 0
  · simp only [h1, and_self, ↓reduceIte]
  · by_cases h2 : A = 0 ∨ B = 0
    · simp only [h1, h2, ↓reduceIte]
    · have hA : A ≠ 0 := fun h => h2 (Or.inl h)
      have hB : B ≠ 0 := fun h => h2 (Or.inr h)
      simp only [h1, h2, ↓reduceIte, Real.log_div hA hB]

/-! ## Momentum and energy -/

section Clauses

variable {f₀ : Density} {F : Evolution} {Ft : Evolution} {g₀ : Density}

theorem momentum_clause (hA : AdmissibleGlobal f₀ F)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ t, 0 ≤ t →
      (∫ p, (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t p • p.2
          ∂(ReaderBzB2.Ωμ)) =
        ∫ p, (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) p • p.2 ∂(ReaderBzB2.Ωμ) := by
  rw [Ωμ_eq]
  exact ClosureBz.ClauseB.momentum_clause hA hFe hgf

theorem energy_lift (h : Density) :
    (∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2 * h (liftP p)) ∂(ReaderBzB2.Ωμ)) =
      ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * h z) := by
  rw [Ωμ_eq]
  exact lintegral_liftP (fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 2 * h z))

theorem energy_clause (hA : AdmissibleGlobal f₀ F)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ t, 0 ≤ t →
      (∫⁻ p, ENNReal.ofReal
          (‖p.2‖ ^ 2 * (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t p)
          ∂(ReaderBzB2.Ωμ)) ≤
        ∫⁻ p, ENNReal.ofReal
          (‖p.2‖ ^ 2 * (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) p)
          ∂(ReaderBzB2.Ωμ) := by
  intro t ht
  beta_reduce
  rw [energy_lift, energy_lift,
    ClosureBz.AClauseIII.ofReal_energy' (hA.finite_each_time t ht) (hFe t ht),
    ClosureBz.AClauseIII.ofReal_energy' hA.datum hgf]
  exact ENNReal.ofReal_le_ofReal (hA.energy_inequality t ht)

/-! ## Entropy -/

theorem HM_lift (h : Density) :
    ReaderBzB2.HM (fun p => h (liftP p)) =
      ∫⁻ z, ENNReal.ofReal (h z * Real.log (h z / maxwellian z.2) - h z + maxwellian z.2) := by
  unfold ReaderBzB2.HM
  rw [Ωμ_eq]
  exact lintegral_liftP
    (fun z : Phase => ENNReal.ofReal (h z * Real.log (h z / maxwellian z.2) - h z + maxwellian z.2))

/-- The inner integral of `Dint` at a fixed time is reader C's dissipation along the lift. -/
theorem dInt_lift (h : Density) (hh : ∀ z, 0 ≤ h z) :
    (1 / 4 : ℝ≥0∞) * ∫⁻ q, ReaderBzB2.dInt (fun x v => h (liftP (x, v))) q
        ∂(ReaderBzB2.Ωμ.prod ((volume : Measure ReaderBzB2.Vel).prod ReaderBzB2.σ)) =
      entropyDissipation h := by
  rw [← ClosureBz.ClauseB.Dissip_liftP h hh]
  unfold ReaderBzC.Dissip
  rw [one_div, Ωμ_eq, σ_eq]
  congr 1
  refine lintegral_congr fun q => ?_
  unfold ReaderBzB2.dInt
  rw [Φ_eq]
  rfl

theorem Dint_le (hF0 : ∀ t z, 0 ≤ Ft t z) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (t : ℝ) :
    ReaderBzB2.Dint (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t ≤
      ∫⁻ s in Icc 0 t, entropyDissipation (F s) := by
  unfold ReaderBzB2.Dint
  have h1 := lintegral_prod_le (μ := (volume : Measure ℝ).restrict (Ioc 0 t))
    (ν := ReaderBzB2.Ωμ.prod ((volume : Measure ReaderBzB2.Vel).prod ReaderBzB2.σ))
    (fun r : ℝ × (ReaderBzB2.Ph × (ReaderBzB2.Vel × ReaderBzB2.Sph)) =>
      ReaderBzB2.dInt (fun x v => Ft r.1 (liftP (x, v))) r.2)
  refine (mul_le_mul_of_nonneg_left h1 (zero_le)).trans ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  have e : ∀ s ∈ Ioc 0 t, (1 / 4 : ℝ≥0∞) * ∫⁻ q, ReaderBzB2.dInt (fun x v => Ft s (liftP (x, v))) q
        ∂(ReaderBzB2.Ωμ.prod ((volume : Measure ReaderBzB2.Vel).prod ReaderBzB2.σ)) =
      entropyDissipation (F s) := by
    intro s hs
    rw [dInt_lift (Ft s) (hF0 s), ClosureBz.entropyDissipation_congr_ae (hFe s hs.1.le)]
  rw [setLIntegral_congr_fun measurableSet_Ioc e]
  exact lintegral_mono_set Ioc_subset_Icc_self

theorem entropy_clause (hA : AdmissibleGlobal f₀ F) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ t, 0 ≤ t →
      ReaderBzB2.HM ((fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t) +
          ReaderBzB2.Dint (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t ≤
        ReaderBzB2.HM (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) := by
  intro t ht
  have hH1 : ReaderBzB2.HM (fun p => Ft t (liftP p)) = ENNReal.ofReal (relativeEntropy (F t)) := by
    rw [HM_lift, ClosureBz.AClauseIII.ofReal_relEnt (hA.finite_each_time t ht) (hFe t ht)]
  have hH0 : ReaderBzB2.HM (fun p => g₀ (liftP p)) = ENNReal.ofReal (relativeEntropy f₀) := by
    rw [HM_lift, ClosureBz.AClauseIII.ofReal_relEnt hA.datum hgf]
  rw [hH1, hH0]
  exact (add_le_add le_rfl (Dint_le hF0 hFe t)).trans (hA.entropy_inequality t ht)

end Clauses

/-! ## Local mass -/

section Mass

variable {ψ : ℝ → ReaderBzB2.Sp → ℝ}

/-- `ψ` on `ℝ × Velocity`. -/
def Gψ (ψ : ℝ → ReaderBzB2.Sp → ℝ) (p : ℝ × Velocity) : ℝ := ψ p.1 (WithLp.ofLp p.2)

theorem contDiff_G (hψ : ReaderBzB2.TestOKx ψ) : ContDiff ℝ (⊤ : ℕ∞) (Gψ ψ) :=
  hψ.1.comp (contDiff_fst.prodMk (PiLp.contDiff_ofLp.comp contDiff_snd))

theorem continuous_dG (hψ : ReaderBzB2.TestOKx ψ) :
    Continuous (fun q : (ℝ × Velocity) × (ℝ × Velocity) => fderiv ℝ (Gψ ψ) q.1 q.2) :=
  (contDiff_G hψ).continuous_fderiv_apply (by simp)

theorem periodic (hψ : ReaderBzB2.TestOKx ψ) (t : ℝ) (y : ReaderBzB2.Sp) :
    ψ t (repX (piX y)) = ψ t y :=
  ClosureBz.Test.periodic_repX (φ := fun t x (_ : ReaderBzC.Vel) => ψ t x)
    (fun t x _ i => hψ.2.1 t x i) t y 0

theorem split_G (hψ : ReaderBzB2.TestOKx ψ) (t : ℝ) (x : ReaderBzB2.Sp) :
    deriv (fun s => ψ s x) t = fderiv ℝ (Gψ ψ) (t, WithLp.toLp 2 x) (1, 0) ∧
    ∀ w : ReaderBzB2.Sp, fderiv ℝ (fun y => ψ t y) x w =
      fderiv ℝ (Gψ ψ) (t, WithLp.toLp 2 x) (0, WithLp.toLp 2 w) := by
  have hHd : Differentiable ℝ (Gψ ψ) := (contDiff_G hψ).differentiable (by simp)
  have hH := (hHd (t, WithLp.toLp 2 x)).hasFDerivAt
  constructor
  · have hγ : HasDerivAt (fun s : ℝ => ((s, WithLp.toLp 2 x) : ℝ × Velocity)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    have h0 := hH.comp_hasDerivAt t hγ
    have h1 : HasDerivAt (fun s => ψ s x) (fderiv ℝ (Gψ ψ) (t, WithLp.toLp 2 x) (1, 0)) t := h0
    exact h1.deriv
  · intro w
    have hγ : HasFDerivAt (fun y : ReaderBzB2.Sp => ((t, WithLp.toLp 2 y) : ℝ × Velocity))
        ((0 : ReaderBzB2.Sp →L[ℝ] ℝ).prod
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap) x :=
      (hasFDerivAt_const t x).prodMk (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 x)
    have h2 : HasFDerivAt (fun y => ψ t y) ((fderiv ℝ (Gψ ψ) (t, WithLp.toLp 2 x)).comp
        ((0 : ReaderBzB2.Sp →L[ℝ] ℝ).prod
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap)) x := by
      have h0 := hH.comp x hγ
      exact h0
    rw [h2.fderiv]
    rfl

/-! ### The mass test -/

def massFun (ψ : ℝ → ReaderBzB2.Sp → ℝ) (t : ℝ) (x : Position) : ℝ :=
  ClosureBz.Test.chi t * ψ t (repX x)

theorem massFun_lift (hψ : ReaderBzB2.TestOKx ψ) :
    (fun p : ℝ × Velocity => massFun ψ p.1 (torusProjection p.2)) =
      fun p => ClosureBz.Test.chi p.1 * Gψ ψ p := by
  funext p
  show ClosureBz.Test.chi p.1 * ψ p.1 (repX (piX (WithLp.ofLp p.2))) = _
  rw [periodic hψ]
  rfl

def massTest (ψ : ℝ → ReaderBzB2.Sp → ℝ) (hψ : ReaderBzB2.TestOKx ψ) : MassTest where
  toFun := massFun ψ
  regular := by
    rw [massFun_lift hψ]
    exact (ClosureBz.Test.contDiff_chi.comp contDiff_fst).mul (contDiff_G hψ)
  compact_time := by
    obtain ⟨T, hT⟩ := hψ.2.2
    refine ⟨max |T| 2, lt_max_of_lt_right two_pos, fun t x h => ?_⟩
    simp only [massFun]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h
      rw [hT t _ (le_trans (le_abs_self T) (le_trans (le_max_left _ _) h.le)), mul_zero]
    · rw [abs_of_neg ht] at h
      rw [ClosureBz.Test.chi_eq_zero (by linarith [le_max_right |T| 2]), zero_mul]

theorem massTest_toFun_zero (hψ : ReaderBzB2.TestOKx ψ) (x : Position) :
    (massTest ψ hψ).toFun 0 x = ψ 0 (repX x) := by
  show ClosureBz.Test.chi 0 * _ = _
  rw [ClosureBz.Test.chi_eq_one (by norm_num), one_mul]

theorem massTest_transport (hψ : ReaderBzB2.TestOKx ψ) (t : ℝ) (ht : 0 ≤ t) (z : Phase) :
    (massTest ψ hψ).transportDerivative t z =
      fderiv ℝ (Gψ ψ) (t, torusRepresentative z.1) (1, z.2) := by
  show fderiv ℝ (fun p : ℝ × Velocity => massFun ψ p.1 (torusProjection p.2))
    (t, torusRepresentative z.1) (1, z.2) = _
  rw [massFun_lift hψ]
  have hev : (fun p : ℝ × Velocity => ClosureBz.Test.chi p.1 * Gψ ψ p)
      =ᶠ[nhds (t, torusRepresentative z.1)] Gψ ψ := by
    have hm : {p : ℝ × Velocity | -1 < p.1} ∈ nhds (t, torusRepresentative z.1) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by show (-1 : ℝ) < t; linarith)
    filter_upwards [hm] with p hp
    simp only [ClosureBz.Test.chi_eq_one hp.le, one_mul]
  rw [hev.fderiv_eq]

/-! ### Integrands -/

/-- Frozen-side integrand with `Ft`. -/
def Kf (Ft : Evolution) (ψ : ℝ → ReaderBzB2.Sp → ℝ) (p : SpaceTimePhase) : ℝ :=
  Ft p.1 p.2 * fderiv ℝ (Gψ ψ) (p.1, torusRepresentative p.2.1) (1, p.2.2)

/-- Reader-side integrand on `((t, x), v)`. -/
def fK (Ft : Evolution) (ψ : ℝ → ReaderBzB2.Sp → ℝ) (w : (ℝ × ReaderBzB2.Sp) × Velocity) : ℝ :=
  Ft w.1.1 (liftP (w.1.2, w.2)) * fderiv ℝ (Gψ ψ) (w.1.1, WithLp.toLp 2 w.1.2) (1, w.2)

/-- Reader B2's local-mass integrand, rewritten with `DG`. -/
def bulkB (Ft : Evolution) (ψ : ℝ → ReaderBzB2.Sp → ℝ) (a : ℝ × ReaderBzB2.Sp) : ℝ :=
  (∫ v, Ft a.1 (liftP (a.2, v))) * fderiv ℝ (Gψ ψ) (a.1, WithLp.toLp 2 a.2) (1, 0) +
    fderiv ℝ (Gψ ψ) (a.1, WithLp.toLp 2 a.2)
      (0, WithLp.toLp 2 (fun i => ∫ v : Velocity, v i * Ft a.1 (liftP (a.2, v))))

/-- Reader B2's local-mass integrand with `F := FB`, verbatim. -/
def intB (Ft : Evolution) (ψ : ℝ → ReaderBzB2.Sp → ℝ) : ℝ × ReaderBzB2.Sp → ℝ := fun q =>
  (∫ v, (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q.1 (q.2, v)) *
      deriv (fun s => ψ s q.2) q.1 +
    fderiv ℝ (fun y => ψ q.1 y) q.2
      (fun i => ∫ v : ReaderBzB2.Vel,
        v i * (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q.1 (q.2, v))

theorem intB_eq (hψ : ReaderBzB2.TestOKx ψ) (Ft : Evolution) : intB Ft ψ = bulkB Ft ψ := by
  funext q
  simp only [intB, bulkB]
  rw [(split_G hψ q.1 q.2).1, (split_G hψ q.1 q.2).2]

/-- Space-time measure (closed time half-line). -/
abbrev νB : Measure (ℝ × ReaderBzB2.Sp) :=
  ((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod
    ((volume : Measure ReaderBzB2.Sp).restrict ReaderBzC.cube)

theorem meas_eq :
    ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
      ((volume : Measure ReaderBzB2.Sp).restrict ReaderBzB2.cube) = νB := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, cube_eq]

theorem measurable_torusRep : Measurable torusRepresentative :=
  (PiLp.continuous_toLp 2 _).measurable.comp measurable_repX

theorem measurable_Kf {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hψ : ReaderBzB2.TestOKx ψ) : Measurable (Kf Ft ψ) := by
  have hm : Measurable (fun p : SpaceTimePhase =>
      (((p.1, torusRepresentative p.2.1) : ℝ × Velocity), ((1 : ℝ), p.2.2))) :=
    (measurable_fst.prodMk (measurable_torusRep.comp measurable_snd.fst)).prodMk
      (measurable_const.prodMk measurable_snd.snd)
  exact hFm.mul ((continuous_dG hψ).measurable.comp hm)

theorem measurable_FtB {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable (fun w : (ℝ × ReaderBzB2.Sp) × Velocity => Ft w.1.1 (liftP (w.1.2, w.2))) :=
  hFm.comp (measurable_fst.fst.prodMk (measurable_liftP.comp (measurable_fst.snd.prodMk
    measurable_snd)))

theorem measurable_fK {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hψ : ReaderBzB2.TestOKx ψ) : Measurable (fK Ft ψ) := by
  have hm : Measurable (fun w : (ℝ × ReaderBzB2.Sp) × Velocity =>
      (((w.1.1, WithLp.toLp 2 w.1.2) : ℝ × Velocity), ((1 : ℝ), w.2))) :=
    (measurable_fst.fst.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp measurable_fst.snd)).prodMk
      (measurable_const.prodMk measurable_snd)
  exact (measurable_FtB hFm).mul ((continuous_dG hψ).measurable.comp hm)

theorem measurable_bulkB {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hψ : ReaderBzB2.TestOKx ψ) : Measurable (bulkB Ft ψ) := by
  have hrho : Measurable (fun a : ℝ × ReaderBzB2.Sp => ∫ v, Ft a.1 (liftP (a.2, v))) :=
    ((measurable_FtB hFm).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Velocity))).measurable
  have hj : Measurable (fun a : ℝ × ReaderBzB2.Sp =>
      (fun i => ∫ v : Velocity, v i * Ft a.1 (liftP (a.2, v)) : ReaderBzB2.Sp)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    exact ((((measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp
      measurable_snd)).mul (measurable_FtB hFm)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Velocity))).measurable
  have hc := (continuous_dG hψ).measurable
  have hp : Measurable (fun a : ℝ × ReaderBzB2.Sp => ((a.1, WithLp.toLp 2 a.2) : ℝ × Velocity)) :=
    measurable_fst.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp measurable_snd)
  have h1 : Measurable (fun a : ℝ × ReaderBzB2.Sp =>
      fderiv ℝ (Gψ ψ) (a.1, WithLp.toLp 2 a.2) (1, 0)) :=
    hc.comp (hp.prodMk measurable_const)
  have h2 : Measurable (fun a : ℝ × ReaderBzB2.Sp =>
      fderiv ℝ (Gψ ψ) (a.1, WithLp.toLp 2 a.2)
        (0, WithLp.toLp 2 (fun i => ∫ v : Velocity, v i * Ft a.1 (liftP (a.2, v))))) :=
    hc.comp (hp.prodMk (measurable_const.prodMk
      ((PiLp.continuous_toLp 2 _).measurable.comp hj)))
  exact (hrho.mul h1).add h2

section Steps

variable {f₀ : Density} {F : Evolution} {Ft : Evolution} {g₀ : Density}

/-! ### Step c: frozen integrand, transport, reassociation -/

theorem frozen_ae_eq (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hψ : ReaderBzB2.TestOKx ψ) :
    (fun p : SpaceTimePhase => F p.1 p.2 * (massTest ψ hψ).transportDerivative p.1 p.2)
      =ᵐ[(volume : Measure SpaceTimePhase).restrict nonnegativeTimes] Kf Ft ψ := by
  have hmF : AEMeasurable
      (fun p : SpaceTimePhase => F p.1 p.2 * (massTest ψ hψ).transportDerivative p.1 p.2)
      ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes) :=
    (hA.local_mass_integrable (massTest ψ hψ)).aestronglyMeasurable.aemeasurable
  rw [ClosureBz.AClauseIII.restrict_nonneg_eq] at hmF ⊢
  refine ClosureBz.AClauseIII.ae_eq_of_ae_slices hmF (measurable_Kf hFm hψ).aemeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  filter_upwards [hFe t ht] with z hz
  simp only [Kf, massTest_transport hψ t ht, hz]

theorem Kf_lift_ae :
    (fun q : ℝ × (ReaderBzB2.Sp × Velocity) => Kf Ft ψ (q.1, liftP q.2))
      =ᵐ[((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ]
        fun q => fK Ft ψ ((q.1, q.2.1), q.2.2) := by
  have h2 : ∀ᵐ q ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ),
      q.2.1 ∈ ReaderBzC.cube :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae ae_mem_cube)
  filter_upwards [h2] with q hq
  have e : torusRepresentative (piX q.2.1) = WithLp.toLp 2 q.2.1 := by
    show WithLp.toLp 2 (repX (piX q.2.1)) = _
    rw [repX_piX hq]
  simp only [Kf, fK, liftP, e]

theorem integral_assoc (h : (ℝ × ReaderBzB2.Sp) × Velocity → ℝ) :
    (∫ q, h ((q.1, q.2.1), q.2.2) ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod
      ReaderBzC.μΩ)) = ∫ w, h w ∂(νB.prod volume) := by
  have := (measurePreserving_prodAssoc ((volume : Measure ℝ).restrict (Ici (0 : ℝ)))
    ((volume : Measure ReaderBzB2.Sp).restrict ReaderBzC.cube)
    (volume : Measure Velocity)).integral_comp'
    (fun q : ℝ × (ReaderBzB2.Sp × Velocity) => h ((q.1, q.2.1), q.2.2))
  exact this.symm

theorem integrable_assoc {h : (ℝ × ReaderBzB2.Sp) × Velocity → ℝ}
    (hh : Integrable (fun q : ℝ × (ReaderBzB2.Sp × Velocity) => h ((q.1, q.2.1), q.2.2))
      (((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) :
    Integrable h (νB.prod volume) := by
  have e := (measurePreserving_prodAssoc ((volume : Measure ℝ).restrict (Ici (0 : ℝ)))
    ((volume : Measure ReaderBzB2.Sp).restrict ReaderBzC.cube)
    (volume : Measure Velocity)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)
    (g := fun q : ℝ × (ReaderBzB2.Sp × Velocity) => h ((q.1, q.2.1), q.2.2))
  exact e.2 hh

theorem frozen_bulk_eq (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hψ : ReaderBzB2.TestOKx ψ) :
    (∫ p in nonnegativeTimes, F p.1 p.2 * (massTest ψ hψ).transportDerivative p.1 p.2) =
      ∫ w, fK Ft ψ w ∂(νB.prod volume) := by
  have hmp := measurePreserving_liftST
  calc _ = ∫ p in nonnegativeTimes, Kf Ft ψ p := integral_congr_ae (frozen_ae_eq hA hFm hFe hψ)
    _ = ∫ p, Kf Ft ψ p ∂(Measure.map (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) =>
          (q.1, liftP q.2)) (((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) := by
        rw [hmp.map_eq]
    _ = ∫ q, Kf Ft ψ (q.1, liftP q.2)
          ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) :=
        integral_map hmp.measurable.aemeasurable (measurable_Kf hFm hψ).aestronglyMeasurable
    _ = ∫ q, fK Ft ψ ((q.1, q.2.1), q.2.2)
          ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) :=
        integral_congr_ae Kf_lift_ae
    _ = _ := integral_assoc (fK Ft ψ)

theorem integrable_fK (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hψ : ReaderBzB2.TestOKx ψ) :
    Integrable (fK Ft ψ) (νB.prod volume) := by
  have hmp := measurePreserving_liftST
  have h1 : Integrable (Kf Ft ψ) ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes) :=
    (hA.local_mass_integrable (massTest ψ hψ)).congr (frozen_ae_eq hA hFm hFe hψ)
  rw [← hmp.map_eq] at h1
  have h2 : Integrable (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => Kf Ft ψ (q.1, liftP q.2))
      (((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) :=
    (integrable_map_measure (measurable_Kf hFm hψ).aestronglyMeasurable
      hmp.measurable.aemeasurable).1 h1
  exact integrable_assoc (h2.congr Kf_lift_ae)

/-! ### Step d: the velocity integral -/

theorem j_eq {g : Velocity → ℝ} (hgv : Integrable (fun v => g v • v)) :
    WithLp.toLp 2 (fun i => ∫ v : Velocity, v i * g v) = ∫ v, g v • v := by
  ext i
  have h := (EuclideanSpace.proj i : Velocity →L[ℝ] ℝ).integral_comp_comm hgv
  calc (WithLp.toLp 2 (fun i => ∫ v : Velocity, v i * g v)).ofLp i
        = ∫ v, (EuclideanSpace.proj i : Velocity →L[ℝ] ℝ) (g v • v) := by
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          simp [mul_comm]
    _ = (EuclideanSpace.proj i : Velocity →L[ℝ] ℝ) (∫ v, g v • v) := h
    _ = _ := rfl

theorem bulkB_ae_eq (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hψ : ReaderBzB2.TestOKx ψ) :
    bulkB Ft ψ =ᵐ[νB] fun a => ∫ v, fK Ft ψ (a, v) := by
  have hint := (integrable_fK hA hFm hFe hψ).integral_prod_left
  refine ClosureBz.AClauseIII.ae_eq_of_ae_slices (measurable_bulkB hFm hψ).aemeasurable
    hint.aestronglyMeasurable.aemeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  have h1 : Integrable (fun p : ReaderBzB2.Sp × Velocity => Ft t (liftP p)) ReaderBzC.μΩ :=
    (integrable_liftP_iff (Ft t)).2 (ClosureBz.AClauseIII.integrable_Ft_of hA hFe t ht)
  have h2 : Integrable (fun p : ReaderBzB2.Sp × Velocity => Ft t (liftP p) • p.2) ReaderBzC.μΩ :=
    (integrable_liftP_iff (fun z : Phase => Ft t z • z.2)).2
      (ClosureBz.AClauseIII.integrable_Ftv_of hA hFe t ht)
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x hx1 hx2
  have hs := ClosureBz.AClauseIII.fiber_split (fderiv ℝ (Gψ ψ) (t, WithLp.toLp 2 x)) hx1 hx2
  simp only [bulkB, fK]
  rw [hs, j_eq hx2]

/-! ### Step f: the initial term -/

theorem bound_rep {g : ReaderBzB2.Sp → ℝ} (hg : Continuous g) :
    ∃ B : ℝ, ∀ x : Position, ‖g (repX x)‖ ≤ B := by
  have hK : IsCompact (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨B, fun x => hB _ fun i _ => Ico_subset_Icc_self (repX_mem_cube x i (mem_univ i))⟩

theorem init_eq (hA : AdmissibleGlobal f₀ F) (hgf : g₀ =ᵐ[volume] f₀)
    (hψ : ReaderBzB2.TestOKx ψ) :
    (∫ x in ReaderBzB2.cube, (∫ v, (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) (x, v)) *
        ψ 0 x) = ∫ z, f₀ z * (massTest ψ hψ).toFun 0 z.1 := by
  set h : Phase → ℝ := fun z => g₀ z * ψ 0 (repX z.1) with hhdef
  have hJ : (fun p : ReaderBzB2.Sp × Velocity => g₀ (liftP p) * ψ 0 p.1) =
      fun p => h (liftP p) := by
    funext p
    simp only [hhdef, liftP, periodic hψ]
  have hc : Continuous (ψ 0) :=
    hψ.1.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := bound_rep hc
  have hh : Integrable h := by
    refine (ClosureBz.AClauseIII.integrable_g₀ hA hgf).mul_bdd (c := B) ?_
      (Eventually.of_forall fun z => hB z.1)
    exact (hc.measurable.comp (measurable_repX.comp measurable_fst)).aestronglyMeasurable
  have hJi : Integrable (fun p : ReaderBzB2.Sp × Velocity => g₀ (liftP p) * ψ 0 p.1)
      ReaderBzC.μΩ := by
    rw [hJ]
    exact (integrable_liftP_iff h).2 hh
  have einit : (fun x : ReaderBzB2.Sp => (∫ v, g₀ (liftP (x, v))) * ψ 0 x) =
      fun x => ∫ v, g₀ (liftP (x, v)) * ψ 0 x := by
    funext x
    rw [integral_mul_const]
  show (∫ x in ReaderBzC.cube, (∫ v, g₀ (liftP (x, v))) * ψ 0 x) = _
  rw [einit, ← integral_prod _ hJi]
  change (∫ p, g₀ (liftP p) * ψ 0 p.1 ∂(ReaderBzC.μΩ)) = _
  rw [hJ, integral_liftP h]
  refine integral_congr_ae ?_
  filter_upwards [hgf] with z hz
  simp only [hhdef, massTest_toFun_zero, hz]

/-! ### Local mass -/

theorem local_mass (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ ψ : ℝ → ReaderBzB2.Sp → ℝ, ReaderBzB2.TestOKx ψ →
      let integrand : ℝ × ReaderBzB2.Sp → ℝ := fun q =>
        (∫ v, (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q.1 (q.2, v)) *
            deriv (fun s => ψ s q.2) q.1 +
          fderiv ℝ (fun y => ψ q.1 y) q.2
            (fun i => ∫ v : ReaderBzB2.Vel,
              v i * (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q.1 (q.2, v))
      Integrable integrand ((volume.restrict (Ioi 0)).prod (volume.restrict ReaderBzB2.cube)) ∧
      (∫ q, integrand q ∂((volume.restrict (Ioi 0)).prod (volume.restrict ReaderBzB2.cube))) +
        (∫ x in ReaderBzB2.cube,
          (∫ v, (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) (x, v)) * ψ 0 x) = 0 := by
  intro ψ hψ
  show Integrable (intB Ft ψ) _ ∧ (∫ q, intB Ft ψ q ∂_) + _ = 0
  rw [intB_eq hψ, meas_eq]
  have hb := bulkB_ae_eq hA hFm hFe hψ
  have hfK := integrable_fK hA hFm hFe hψ
  have hbulkI : Integrable (bulkB Ft ψ) νB := hfK.integral_prod_left.congr hb.symm
  have hbulkE : (∫ p, bulkB Ft ψ p ∂νB) =
      ∫ p in nonnegativeTimes, F p.1 p.2 * (massTest ψ hψ).transportDerivative p.1 p.2 := by
    rw [integral_congr_ae hb, ← integral_prod _ hfK, frozen_bulk_eq hA hFm hFe hψ]
  refine ⟨hbulkI, ?_⟩
  rw [hbulkE, init_eq hA hgf hψ]
  exact hA.local_mass (massTest ψ hψ)

/-! ## The target -/

/-- The last four conjuncts of `ReaderBzB2.Admissible F0B FB` (local mass, momentum, energy,
entropy), for `FB t p = Ft t (liftP p)` and `F0B p = g₀ (liftP p)`, in the order and form of
`ReaderBzB2.Admissible`. -/
theorem clauseIII (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (hgf : g₀ =ᵐ[volume] f₀) :
    (∀ ψ : ℝ → ReaderBzB2.Sp → ℝ, ReaderBzB2.TestOKx ψ →
      let integrand : ℝ × ReaderBzB2.Sp → ℝ := fun q =>
        (∫ v, (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q.1 (q.2, v)) *
            deriv (fun s => ψ s q.2) q.1 +
          fderiv ℝ (fun y => ψ q.1 y) q.2
            (fun i => ∫ v : ReaderBzB2.Vel,
              v i * (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q.1 (q.2, v))
      Integrable integrand ((volume.restrict (Ioi 0)).prod (volume.restrict ReaderBzB2.cube)) ∧
      (∫ q, integrand q ∂((volume.restrict (Ioi 0)).prod (volume.restrict ReaderBzB2.cube))) +
        (∫ x in ReaderBzB2.cube,
          (∫ v, (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) (x, v)) * ψ 0 x) = 0) ∧
    (∀ t, 0 ≤ t →
      (∫ p, (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t p • p.2
          ∂(ReaderBzB2.Ωμ)) =
        ∫ p, (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) p • p.2 ∂(ReaderBzB2.Ωμ)) ∧
    (∀ t, 0 ≤ t →
      (∫⁻ p, ENNReal.ofReal
          (‖p.2‖ ^ 2 * (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t p)
          ∂(ReaderBzB2.Ωμ)) ≤
        ∫⁻ p, ENNReal.ofReal
          (‖p.2‖ ^ 2 * (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) p)
          ∂(ReaderBzB2.Ωμ)) ∧
    (∀ t, 0 ≤ t →
      ReaderBzB2.HM ((fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t) +
          ReaderBzB2.Dint (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t ≤
        ReaderBzB2.HM (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p))) :=
  ⟨local_mass hA hFm hFe hgf, momentum_clause hA hFe hgf, energy_clause hA hFe hgf,
    entropy_clause hA hF0 hFe hgf⟩

/-- Fit check: `clauseIII` is exactly the tail of `ReaderBzB2.Admissible` at `F := FB`,
`F₀ := F0B`. -/
example (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (hgf : g₀ =ᵐ[volume] f₀)
    (P : ReaderBzB2.Admissible (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p))
      (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p))) :
    ReaderBzB2.Admissible (fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p))
      (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) :=
  ⟨P.1, P.2.1, P.2.2.1, P.2.2.2.1, P.2.2.2.2.1, P.2.2.2.2.2.1, P.2.2.2.2.2.2.1,
    P.2.2.2.2.2.2.2.1, P.2.2.2.2.2.2.2.2.1, clauseIII hA hFm hF0 hFe hgf⟩

end Steps

end Mass

end ClosureBz.B2III

#print axioms ClosureBz.B2III.Ωμ_eq
#print axioms ClosureBz.B2III.Φ_eq
#print axioms ClosureBz.B2III.momentum_clause
#print axioms ClosureBz.B2III.energy_clause
#print axioms ClosureBz.B2III.dInt_lift
#print axioms ClosureBz.B2III.Dint_le
#print axioms ClosureBz.B2III.entropy_clause
#print axioms ClosureBz.B2III.massTest
#print axioms ClosureBz.B2III.split_G
#print axioms ClosureBz.B2III.frozen_bulk_eq
#print axioms ClosureBz.B2III.integrable_fK
#print axioms ClosureBz.B2III.bulkB_ae_eq
#print axioms ClosureBz.B2III.init_eq
#print axioms ClosureBz.B2III.local_mass
#print axioms ClosureBz.B2III.clauseIII
