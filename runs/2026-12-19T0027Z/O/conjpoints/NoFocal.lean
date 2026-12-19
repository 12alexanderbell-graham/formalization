import Closure.ConjPointsA2

/-!
# O143 reader A's sentence "no focal points implies no conjugate points" (run 2026-12-19T0027Z)

Reader A's `reading_noFocal_implies_noConj`. Argument: a reader-A Jacobi field `J` vanishing at
`t₁ ≠ t₂` along a reader-A geodesic `γ`. If `γ` has speed zero it is constant and `J`'s coordinates
are affine, so `J = 0`. Otherwise reparametrize affinely (`geodesic_affine`, `jacobi_affine`) to unit
speed with the zeros at `0` and `T > 0`; on the frozen side (`noConj_of_agrees`'s transfer, with the
backward-bridge metric of `ClosureA2.lean`) OpenAI's `jacobi_velocity_pairing` makes `J` normal; the
no-focal hypothesis then makes `|J|²` strictly increasing on `(0, ∞)`, contradicting `|J(T)|² = 0`.
-/

open scoped ContDiff Manifold Topology
open Set

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option synthInstance.maxHeartbeats 200000

namespace CPBridge

open OAI.ThreeManifold

theorem deriv_affine {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) (k a r : ℝ) :
    deriv (fun r => f (k * r + a)) r = k • deriv f (k * r + a) := by
  have h1 := deriv_comp_mul_left k (fun y => f (y + a)) r
  rw [h1, deriv_comp_add_const]

theorem deriv2_affine {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) (k a r : ℝ) :
    deriv (deriv (fun r => f (k * r + a))) r = (k * k) • deriv (deriv f) (k * r + a) := by
  have h : deriv (fun r => f (k * r + a)) = k • fun r => deriv f (k * r + a) := by
    funext r; rw [deriv_affine]; rfl
  rw [h, deriv_const_smul_field, deriv_affine, smul_smul]

theorem contDiffOn_affine {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    {U : Set ℝ} (hf : ContDiffOn ℝ 2 f U) (k a : ℝ) :
    ContDiffOn ℝ 2 (fun r => f (k * r + a)) ((fun r => k * r + a) ⁻¹' U) :=
  hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn (fun _ hr => hr)

theorem bil_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) (u w : EE) :
    ReaderA.ConjPoints.bil A (k • u) (k • w) = k * k * ReaderA.ConjPoints.bil A u w := by
  unfold ReaderA.ConjPoints.bil
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem bil_zero_left (A : Matrix (Fin 3) (Fin 3) ℝ) (w : EE) : ReaderA.ConjPoints.bil A 0 w = 0 := by
  simp [ReaderA.ConjPoints.bil]

/-! ## Affine reparametrization of reader-A geodesics and Jacobi fields -/

section Affine
variable {M : Type} [TopologicalSpace M] [ChartedSpace EE M]
variable {G : ReaderA.ConjPoints.MetricCoords M}

theorem geodesic_affine {γ : ℝ → M} (hγ : ReaderA.ConjPoints.IsGeodesic G γ) (k a : ℝ) :
    ReaderA.ConjPoints.IsGeodesic G (fun r => γ (k * r + a)) where
  cont := hγ.cont.comp ((continuous_const.mul continuous_id).add continuous_const)
  smooth e he := contDiffOn_affine (hγ.smooth e he) k a
  eqn e he r hr i := by
    have h := hγ.eqn e he (k * r + a) hr i
    have hc : ReaderA.ConjPoints.coordCurve e (fun r => γ (k * r + a)) =
        fun r => ReaderA.ConjPoints.coordCurve e γ (k * r + a) := rfl
    rw [hc, deriv2_affine, deriv_affine]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hB : ∀ (X : Fin 3 → Fin 3 → ℝ) (u w : EE),
        ∑ x, ∑ j, X x j * (k * u x) * (k * w j) = k * k * ∑ x, ∑ j, X x j * u x * w j := by
      intro X u w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hB]
    linear_combination (k * k) * h

theorem jacobi_affine {γ : ℝ → M} {J : ReaderA.ConjPoints.FieldAlong M}
    (hJ : ReaderA.ConjPoints.IsJacobiField G γ J) (k a : ℝ) :
    ReaderA.ConjPoints.IsJacobiField G (fun r => γ (k * r + a)) (fun e r => J e (k * r + a)) where
  compat e he e' he' r h1 h2 := hJ.compat e he e' he' (k * r + a) h1 h2
  smooth e he := contDiffOn_affine (hJ.smooth e he) k a
  eqn e he r hr i := by
    have h := hJ.eqn e he (k * r + a) hr i
    have hc : ReaderA.ConjPoints.coordCurve e (fun r => γ (k * r + a)) =
        fun r => ReaderA.ConjPoints.coordCurve e γ (k * r + a) := rfl
    rw [hc, deriv2_affine, deriv_affine, deriv_affine (J e)]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hB : ∀ (X : Fin 3 → Fin 3 → ℝ) (u w : EE),
        ∑ x, ∑ j, X x j * (k * u x) * (k * w j) = k * k * ∑ x, ∑ j, X x j * u x * w j := by
      intro X u w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hB, hB]
    linear_combination (k * k) * h

theorem velAt_affine (γ : ℝ → M) (k a r : ℝ) :
    ReaderA.ConjPoints.velAt (fun r => γ (k * r + a)) r = k • ReaderA.ConjPoints.velAt γ (k * r + a) := by
  unfold ReaderA.ConjPoints.velAt
  exact deriv_affine (ReaderA.ConjPoints.coordCurve (chartAt EE (γ (k * r + a))) γ) k a r

end Affine

/-! ## Frozen identifications -/

section Frozen
attribute [local instance] euclCharts euclCharts_isManifold
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
variable {g : SmoothMetric M} {G : ReaderA.ConjPoints.MetricCoords M}

theorem mfderiv_chartAt_self' (p : M) (v : E3) :
    mfderiv I3 I3 (chartAt E3 p) p v = v :=
  fc_chartAt (fun _ : ℝ => p) (fun _ => v) 0

theorem mfderiv_chartAt_symm_self (p : M) (v : E3) :
    mfderiv I3 I3 (chartAt E3 p).symm (chartAt E3 p p) v = v := by
  have h := mfderiv_chart_symm_comp (E := E3) p (mem_chart_source E3 p) v
  rwa [mfderiv_chartAt_self'] at h

theorem bil_gAt_pt (hA : Agrees g G) (p : M) (u w : EE) :
    ReaderA.ConjPoints.bil (G (chartAt EE p) (chartAt EE p p)) u w = fform g p u w := by
  have h1 : G (chartAt EE p) (chartAt EE p p) = metricMatrix g (chartAt E3 p) (chartAt E3 p p) :=
    hA (chartAt E3 p) (chart_mem_atlas E3 p) (chartAt E3 p p)
      ((chartAt E3 p).map_source (mem_chart_source E3 p))
  rw [h1, bil_eq_chartBilin]
  have hcb : RiemannianCoordinates.chartBilin g (chartAt E3 p) (chartAt E3 p p) (Lin.symm u)
      (Lin.symm w) =
      fform g ((chartAt E3 p).symm (chartAt E3 p p))
        (Lin (mfderiv I3 I3 (chartAt E3 p).symm (chartAt E3 p p) (Lin.symm u)))
        (Lin (mfderiv I3 I3 (chartAt E3 p).symm (chartAt E3 p p) (Lin.symm w))) := by
    simp only [fform]; rfl
  rw [hcb]
  refine fform_congr g ((chartAt E3 p).left_inv (mem_chart_source E3 p)) ?_ ?_
  · rw [mfderiv_chartAt_symm_self]; simp
  · rw [mfderiv_chartAt_symm_self]; simp

theorem bil_gAt (hA : Agrees g G) (γ : ℝ → M) (t : ℝ) (u w : EE) :
    ReaderA.ConjPoints.bil (ReaderA.ConjPoints.gAt G γ t) u w = fform g (γ t) u w :=
  bil_gAt_pt hA (γ t) u w

theorem fform_nonneg (q : M) (u : EE) : 0 ≤ fform g q u u := by
  by_cases h : Lin.symm u = 0
  · show 0 ≤ g.inner q (Lin.symm u) (Lin.symm u)
    rw [h]
    exact le_of_eq (by erw [map_zero])
  · exact (g.pos q _ h).le

theorem velAt_eq {γ : ℝ → M} {t : ℝ} (hs : ContMDiffAt 𝓘(ℝ, ℝ) I3 ∞ γ t) :
    ReaderA.ConjPoints.velAt γ t = Lin (RiemannianCoordinates.velocity γ t) := by
  show deriv (ReaderA.ConjPoints.coordCurve (chartAt E3 (γ t) ≫ₕ Lh) γ) t = _
  rw [coordCurve_eq, deriv_Lin_comp]
  simp only
  congr 1
  rw [← RiemannianCoordinates.velocity_coordinates hs (chart_mem_atlas E3 (γ t))
    (mem_chart_source E3 (γ t)), fc_chartAt]

section Speed
variable {γ : ℝ → M} (hA : Agrees g G) (hγ : ReaderA.ConjPoints.IsGeodesic G γ)
include hA hγ

theorem cmd_at (r : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) I3 ∞ γ r :=
  ((geo2_frozen hA hγ).1 r (mem_univ r)).contMDiffAt Filter.univ_mem

theorem speedF (r : ℝ) :
    ReaderA.ConjPoints.bil (ReaderA.ConjPoints.gAt G γ r) (ReaderA.ConjPoints.velAt γ r)
      (ReaderA.ConjPoints.velAt γ r) =
      g.inner (γ r) (RiemannianCoordinates.velocity γ r) (RiemannianCoordinates.velocity γ r) := by
  rw [bil_gAt hA, velAt_eq (cmd_at hA hγ r)]
  simp only [fform]
  erw [ContinuousLinearEquiv.symm_apply_apply]

theorem speed_const (r s : ℝ) :
    ReaderA.ConjPoints.bil (ReaderA.ConjPoints.gAt G γ r) (ReaderA.ConjPoints.velAt γ r)
      (ReaderA.ConjPoints.velAt γ r) =
    ReaderA.ConjPoints.bil (ReaderA.ConjPoints.gAt G γ s) (ReaderA.ConjPoints.velAt γ s)
      (ReaderA.ConjPoints.velAt γ s) := by
  rw [speedF hA hγ, speedF hA hγ]
  have hd : ∀ x, HasDerivAt (fun r => g.inner (γ r) (RiemannianCoordinates.velocity γ r)
      (RiemannianCoordinates.velocity γ r)) 0 x := fun x =>
    RiemannianCoordinates.geodesic_speed_hasDerivAt g isOpen_univ (geo2_frozen hA hγ) (mem_univ x)
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) r s

end Speed


section Main
variable {γ : ℝ → M} {J : ReaderA.ConjPoints.FieldAlong M}

theorem zero_speed_case (hA : Agrees g G) (hγ : ReaderA.ConjPoints.IsGeodesic G γ)
    (hJ : ReaderA.ConjPoints.IsJacobiField G γ J)
    (hz : ∀ r, ReaderA.ConjPoints.bil (ReaderA.ConjPoints.gAt G γ r) (ReaderA.ConjPoints.velAt γ r)
      (ReaderA.ConjPoints.velAt γ r) = 0)
    {t₁ t₂ : ℝ} (h12 : t₁ ≠ t₂) (h1 : ReaderA.ConjPoints.Jat J γ t₁ = 0)
    (h2 : ReaderA.ConjPoints.Jat J γ t₂ = 0) (t : ℝ) : ReaderA.ConjPoints.Jat J γ t = 0 := by
  have hv0 : ∀ r, RiemannianCoordinates.velocity γ r = 0 := by
    intro r
    have h := hz r
    rw [speedF hA hγ] at h
    by_contra hne
    exact (g.pos _ _ hne).ne' h
  have hloc : IsLocallyConstant γ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hc : chartAt E3 (γ t) ∈ atlas E3 M := chart_mem_atlas E3 (γ t)
    have hU := geo2_open hγ (chartAt E3 (γ t))
    have ht : t ∈ {s | γ s ∈ (chartAt E3 (γ t)).source} := mem_chart_source E3 (γ t)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU t ht
    have hdiff : DifferentiableOn ℝ (chartAt E3 (γ t) ∘ γ) (Metric.ball t ε) :=
      ((geo2_smooth hγ hc).differentiableOn (by norm_num)).mono hball
    have hder : EqOn (deriv (chartAt E3 (γ t) ∘ γ)) 0 (Metric.ball t ε) := by
      intro s hs
      rw [← RiemannianCoordinates.velocity_coordinates (cmd_at hA hγ s) hc (hball hs)]
      simp only [fieldCoordinates, hv0 s, map_zero, Pi.zero_apply]
      rfl
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected hdiff
      hder hs (Metric.mem_ball_self hε)
    exact (chartAt E3 (γ t)).injOn (hball hs) ht this
  have hcst : ∀ r, γ r = γ t₁ := fun r =>
    hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ r) (mem_univ t₁)
  have he0 : chartAt EE (γ t₁) ∈ atlas EE M := chart_mem_atlas EE (γ t₁)
  have hsrc : ∀ r, γ r ∈ (chartAt EE (γ t₁)).source := fun r => by
    rw [hcst r]; exact mem_chart_source EE (γ t₁)
  have hJat : ∀ r, ReaderA.ConjPoints.Jat J γ r = J (chartAt EE (γ t₁)) r := fun r => by
    show J (chartAt EE (γ r)) r = _
    rw [hcst r]
  have hU : {r | γ r ∈ (chartAt EE (γ t₁)).source} = univ := eq_univ_of_forall hsrc
  have hξ2 : ContDiffOn ℝ 2 (J (chartAt EE (γ t₁))) univ := by
    have := hJ.smooth _ he0; rwa [hU] at this
  have hcc : ReaderA.ConjPoints.coordCurve (chartAt EE (γ t₁)) γ =
      fun _ => chartAt EE (γ t₁) (γ t₁) := by
    funext r; show chartAt EE (γ t₁) (γ r) = _; rw [hcst r]
  have heq : ∀ r, deriv (deriv (J (chartAt EE (γ t₁)))) r = 0 := by
    intro r; ext i
    have h := hJ.eqn _ he0 r (hsrc r) i
    rw [hcc] at h
    simpa using h
  have hd2 : ∀ r, HasDerivAt (deriv (J (chartAt EE (γ t₁)))) 0 r := fun r => by
    have := (hasDerivAt_of_C2 isOpen_univ hξ2 (mem_univ r)).2; rwa [heq r] at this
  have hb : ∀ r, deriv (J (chartAt EE (γ t₁))) r = deriv (J (chartAt EE (γ t₁))) 0 := fun r =>
    is_const_of_deriv_eq_zero (fun x => (hd2 x).differentiableAt) (fun x => (hd2 x).deriv) r 0
  set ξ := J (chartAt EE (γ t₁)) with hξ
  set b := deriv ξ 0 with hbdef
  have hF : ∀ r, HasDerivAt (fun r => ξ r - r • b) 0 r := fun r => by
    have h1 := (hasDerivAt_of_C2 isOpen_univ hξ2 (mem_univ r)).1
    have h2 := (hasDerivAt_id r).smul_const b
    have := h1.sub h2
    rw [hb r, one_smul, sub_self] at this
    exact this
  have hlin : ∀ r, ξ r = ξ 0 + r • b := fun r => by
    have := is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt) (fun x => (hF x).deriv) r 0
    simp only [zero_smul, sub_zero] at this
    rw [← this]; abel
  rw [hJat] at h1 h2
  rw [hJat, hlin]
  rw [hlin] at h1 h2
  have hbz : b = 0 := by
    have : (t₂ - t₁) • b = 0 := by
      rw [sub_smul]
      calc t₂ • b - t₁ • b = (ξ 0 + t₂ • b) - (ξ 0 + t₁ • b) := by abel
        _ = 0 := by rw [h1, h2, sub_zero]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12.symm)
  rw [hbz, smul_zero, add_zero] at h1 ⊢
  exact h1

/-- **No focal points implies no conjugate points**, for a reader-A metric agreeing with a frozen one. -/
theorem noConj_of_noFocal (hA : Agrees g G) (hF : ReaderA.ConjPoints.NoFocalPoints G) :
    ReaderA.ConjPoints.NoConjugatePoints G := by
  intro γ hγ J hJ t₁ t₂ h12 h1 h2 t
  by_contra hne
  set w := ReaderA.ConjPoints.bil (ReaderA.ConjPoints.gAt G γ t₁) (ReaderA.ConjPoints.velAt γ t₁)
    (ReaderA.ConjPoints.velAt γ t₁) with hw
  have hw0 : 0 ≤ w := by rw [hw, bil_gAt hA]; exact fform_nonneg _ _
  rcases hw0.lt_or_eq with hpos | hzero
  swap
  · exact hne (zero_speed_case hA hγ hJ (fun r => by rw [speed_const hA hγ r t₁]; exact hzero.symm)
      h12 h1 h2 t)
  set σ : ℝ := if t₁ < t₂ then 1 else -1 with hσ
  have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσT : 0 < σ * (t₂ - t₁) := by
    rcases lt_or_gt_of_ne h12 with h | h
    · rw [hσ, if_pos h]; linarith
    · rw [hσ, if_neg (by linarith)]; linarith
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ2; norm_num at hσ2
  have hsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw0
  have hsqpos : 0 < Real.sqrt w := Real.sqrt_pos.2 hpos
  set k : ℝ := σ / Real.sqrt w with hkdef
  have hk : k ≠ 0 := div_ne_zero hσ0 hsqpos.ne'
  have hkk : k * k * w = 1 := by
    rw [hkdef, div_mul_div_comm, hsq, div_mul_cancel₀ _ hpos.ne', hσ2]
  set T : ℝ := (t₂ - t₁) / k with hTdef
  have hkT : k * T + t₁ = t₂ := by rw [hTdef, mul_div_cancel₀ _ hk]; ring
  have hT : 0 < T := by
    have hT' : T * k = t₂ - t₁ := by rw [hTdef, div_mul_cancel₀ _ hk]
    have hkσ : 0 < k * σ := by
      rw [hkdef, div_mul_eq_mul_div, hσ2]; positivity
    have hpos' : 0 < T * (k * σ) := by
      rw [← mul_assoc, hT']; linarith [hσT]
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle hkσ.le
    linarith
  have hγ' := geodesic_affine hγ k t₁
  have hJ' := jacobi_affine hJ k t₁
  have hunit : ∀ r, ReaderA.ConjPoints.bil (ReaderA.ConjPoints.gAt G (fun r => γ (k * r + t₁)) r)
      (ReaderA.ConjPoints.velAt (fun r => γ (k * r + t₁)) r)
      (ReaderA.ConjPoints.velAt (fun r => γ (k * r + t₁)) r) = 1 := by
    intro r
    rw [speed_const hA hγ' r 0, velAt_affine]
    show ReaderA.ConjPoints.bil (ReaderA.ConjPoints.gAt G γ (k * 0 + t₁))
      (k • ReaderA.ConjPoints.velAt γ (k * 0 + t₁)) (k • ReaderA.ConjPoints.velAt γ (k * 0 + t₁)) = 1
    rw [bil_smul, mul_zero, zero_add, ← hw, hkk]
  have hJ0 : ReaderA.ConjPoints.Jat (fun e r => J e (k * r + t₁)) (fun r => γ (k * r + t₁)) 0 = 0 := by
    show ReaderA.ConjPoints.Jat J γ (k * 0 + t₁) = 0
    rw [mul_zero, zero_add]; exact h1
  have hJT : ReaderA.ConjPoints.Jat (fun e r => J e (k * r + t₁)) (fun r => γ (k * r + t₁)) T = 0 := by
    show ReaderA.ConjPoints.Jat J γ (k * T + t₁) = 0
    rw [hkT]; exact h2
  have hgeoF := geo2_frozen hA hγ'
  have hjacF := jac2_frozen hJ' hA hγ'
  have hJF0 : JOf (fun r => γ (k * r + t₁)) (fun e r => J e (k * r + t₁)) 0 = 0 := by
    show (Lin.symm (ReaderA.ConjPoints.Jat (fun e r => J e (k * r + t₁)) (fun r => γ (k * r + t₁)) 0) : E3) = 0
    rw [hJ0, map_zero]
  have hpair := RiemannianCoordinates.jacobi_velocity_pairing g hgeoF hjacF hJF0
  have hC := hpair T
  have hJFT : JOf (fun r => γ (k * r + t₁)) (fun e r => J e (k * r + t₁)) T = 0 := by
    show (Lin.symm (ReaderA.ConjPoints.Jat (fun e r => J e (k * r + t₁)) (fun r => γ (k * r + t₁)) T) : E3) = 0
    rw [hJT, map_zero]
  rw [hJFT] at hC
  erw [map_zero] at hC
  have hC0 := (mul_eq_zero.mp (Eq.symm hC)).resolve_left hT.ne'
  have hnorm : ∀ r, ReaderA.ConjPoints.bil (ReaderA.ConjPoints.gAt G (fun r => γ (k * r + t₁)) r)
      (ReaderA.ConjPoints.Jat (fun e r => J e (k * r + t₁)) (fun r => γ (k * r + t₁)) r)
      (ReaderA.ConjPoints.velAt (fun r => γ (k * r + t₁)) r) = 0 := by
    intro r
    rw [bil_gAt hA, velAt_eq (cmd_at hA hγ' r)]
    have h := hpair r
    rw [hC0, mul_zero] at h
    simp only [fform]
    erw [ContinuousLinearEquiv.symm_apply_apply]
    exact h
  have hex : ∃ r, ReaderA.ConjPoints.Jat (fun e r => J e (k * r + t₁)) (fun r => γ (k * r + t₁)) r ≠ 0 :=
    ⟨(t - t₁) / k, by
      show ReaderA.ConjPoints.Jat J γ (k * ((t - t₁) / k) + t₁) ≠ 0
      rwa [mul_div_cancel₀ _ hk, sub_add_cancel]⟩
  have hmono := hF _ hγ' hunit _ hJ' hnorm hJ0 hex
  have hcont : ContinuousOn (fun r => ReaderA.ConjPoints.bil
      (ReaderA.ConjPoints.gAt G (fun r => γ (k * r + t₁)) r)
      (ReaderA.ConjPoints.Jat (fun e r => J e (k * r + t₁)) (fun r => γ (k * r + t₁)) r)
      (ReaderA.ConjPoints.Jat (fun e r => J e (k * r + t₁)) (fun r => γ (k * r + t₁)) r)) (Ioi 0) :=
    fun x hx => by
      obtain ⟨D, _, hd⟩ := hmono x hx
      exact hd.continuousAt.continuousWithinAt
  have hsm := strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont (fun x hx => by
    rw [interior_Ioi] at hx
    obtain ⟨D, hD, hd⟩ := hmono x hx
    rw [hd.deriv]; exact hD)
  have hlt := hsm (half_pos hT) hT (half_lt_self hT)
  simp only at hlt
  rw [hJT, bil_zero_left, bil_gAt hA] at hlt
  linarith [fform_nonneg (g := g) ((fun r => γ (k * r + t₁)) (T / 2))
    (ReaderA.ConjPoints.Jat (fun e r => J e (k * r + t₁)) (fun r => γ (k * r + t₁)) (T / 2))]

end Main

end Frozen

/-- The sentence for manifolds whose reader charts are transported frozen charts. -/
theorem noFocal_noConj_frozen (M : Type) [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] (G : ReaderA.ConjPoints.MetricCoords M) :
    letI := euclCharts M
    ReaderA.ConjPoints.IsSmoothMetric G → ReaderA.ConjPoints.NoFocalPoints G →
      ReaderA.ConjPoints.NoConjugatePoints G := by
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  intro hG hF
  exact noConj_of_noFocal (agrees_rOfA hG) hF

/-- **Reader A's sentence "no focal points implies no conjugate points", closed.** -/
theorem closure_A_reading_noFocal_implies_noConj :
    type_of% @ReaderA.ConjPoints.reading_noFocal_implies_noConj := by
  intro M _ inst hM G hG hK
  letI F : ChartedSpace E3 M := fCharts M
  haveI : IsManifold I3 ∞ M := fCharts_isManifold
  have e : @euclCharts M _ F = inst := euclCharts_fCharts inst
  revert hG hK
  rw [← e]
  exact noFocal_noConj_frozen M G

end CPBridge

#print axioms CPBridge.closure_A_reading_noFocal_implies_noConj
