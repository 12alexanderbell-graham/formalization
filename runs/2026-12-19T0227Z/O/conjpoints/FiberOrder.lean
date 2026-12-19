import Closure.CPCat0Closure

/-!
# O143: OpenAI's fiber classes have infinite order (run 2026-12-19T0227Z)

`CPCat0.FiberInfiniteOrder`, the one input of `closure_B_reading_no_cat0_action`, from OpenAI's
library: the `n`-th power of a fiber class is the loop of the fiber geodesic run `n` times, which is a
closed geodesic of OpenAI's metric without conjugate points, hence not null-homotopic
(OpenAI's `closedGeodesic_essential`).

* `geodesic_scale`, `velocity_scale`: `t ↦ γ (k t)` is a frozen geodesic with velocity `k • γ'(0)`.
* `cpath n`: the loop `t ↦ 6 n t` of `AddCircle 6`; `circleClass ^ n = ⟦cpath n⟧` (straight-line
  homotopy of lifts to `ℝ`).
* `pair_pow`: `(pair 1 b) ^ n = pair 1 (b ^ n)`.
* `fiberInfiniteOrder`, then `closure_B_reading_no_cat0_action_outright`.
-/

open Set
open scoped ContDiff Manifold Topology unitInterval

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace CPCat0

open OAI.ThreeManifold

section Scale
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
  (g : SmoothMetric M)

theorem connection_smul (c : OpenPartialHomeomorph M E3) (x u : E3) (k : ℝ) :
    connectionTerm g c x (k • u) (k • u) = (k * k) • connectionTerm g c x u u := by
  rw [← RiemannianCoordinates.connectionBilin_apply, ← RiemannianCoordinates.connectionBilin_apply]
  simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_smul]

/-- An affine (linear) time change of a frozen geodesic is a frozen geodesic. -/
theorem geodesic_scale {γ : ℝ → M} (hγ : IsGeodesicOn g γ univ) (k : ℝ) :
    IsGeodesicOn g (fun t => γ (k * t)) univ := by
  refine ⟨?_, fun d hd s _ hs => ?_⟩
  · have hm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => k * t) univ :=
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn
    exact hγ.1.comp hm (fun _ _ => mem_univ _)
  · have e1 : (fun r => (d ∘ fun t => γ (k * t)) r) = fun r => (d ∘ γ) (k * r) := rfl
    have hd1 : deriv (d ∘ fun t => γ (k * t)) = k • fun r => deriv (d ∘ γ) (k * r) := by
      funext r; exact deriv_comp_mul_left k (d ∘ γ) r
    have hd2 : deriv (deriv (d ∘ fun t => γ (k * t))) s =
        (k * k) • deriv (deriv (d ∘ γ)) (k * s) := by
      rw [hd1, deriv_const_smul_field, deriv_comp_mul_left, smul_smul]
    have h0 := hγ.2 d hd (k * s) (mem_univ _) hs
    simp only [alongDerivative] at h0 ⊢
    rw [hd2, hd1]
    simp only [Function.comp_apply, Pi.smul_apply]
    rw [connection_smul]
    rw [← smul_add]
    simp only [Function.comp_apply] at h0
    rw [h0, smul_zero]

theorem velocity_scale {γ : ℝ → M} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I3 γ 0) (k : ℝ) :
    (RiemannianCoordinates.velocity (fun t => γ (k * t)) 0 : E3) =
      k • (RiemannianCoordinates.velocity γ 0 : E3) := by
  unfold RiemannianCoordinates.velocity
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => k * t) 0 :=
    ((differentiable_id.const_mul k) 0).mdifferentiableAt
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) I3 γ ((fun t : ℝ => k * t) 0) := by simpa using hγ
  have hc : (fun t => γ (k * t)) = γ ∘ (fun t : ℝ => k * t) := rfl
  have h1 : (fderiv ℝ (fun t : ℝ => k * t) 0) 1 = k • (1 : ℝ) := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul k).hasFDerivAt
    rw [show (fun t : ℝ => k * t) = fun y => k * id y from rfl, this.fderiv]
    simp
  rw [hc, mfderiv_comp_of_eq hγ hm (by simp), ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
  have key : ∀ z : ℝ, z = 0 → ((mfderiv 𝓘(ℝ, ℝ) I3 γ z : ℝ →L[ℝ] E3) (k • (1 : ℝ))) =
      k • ((mfderiv 𝓘(ℝ, ℝ) I3 γ 0 : ℝ →L[ℝ] E3) 1) := by
    rintro z rfl; exact ContinuousLinearMap.map_smul _ k (1 : ℝ)
  erw [h1]
  exact key _ (mul_zero k)

end Scale

section Loops
open GluedConstruction CompactMetric HyperbolicCore

theorem coe_add_six_mul (a : ℝ) (m : ℕ) :
    (((a + 6 * m : ℝ)) : AddCircle (6 : ℝ)) = (a : AddCircle (6 : ℝ)) := by
  rw [QuotientAddGroup.eq]
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨-(m : ℤ), by push_cast; simp; ring⟩

/-- The loop `t ↦ 6 n t` of the circle `ℝ / 6ℤ`. -/
noncomputable def cpath (n : ℕ) : Path (0 : GluedConstruction.Circle) 0 where
  toFun t := ((6 * n * (t : ℝ) : ℝ) : AddCircle (6 : ℝ))
  continuous_toFun := (AddCircle.continuous_mk' (6 : ℝ)).comp (by fun_prop)
  source' := by simp
  target' := by
    have := coe_add_six_mul 0 n
    simp only [zero_add] at this
    simp only [Set.Icc.coe_one, mul_one]
    rw [this]; rfl

/-- Paths of the circle with lifts to `ℝ` that agree at the ends are homotopic (straight line). -/
noncomputable def liftHomotopy {x y : AddCircle (6 : ℝ)} (p q : Path x y) (P Q : ℝ → ℝ)
    (hP : Continuous P) (hQ : Continuous Q) (hp : ∀ t : I, p t = (P t : AddCircle (6 : ℝ)))
    (hq : ∀ t : I, q t = (Q t : AddCircle (6 : ℝ))) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) :
    Path.Homotopy p q where
  toFun z := (((1 - (z.1 : ℝ)) * P z.2 + (z.1 : ℝ) * Q z.2 : ℝ) : AddCircle (6 : ℝ))
  continuous_toFun := (AddCircle.continuous_mk' (6 : ℝ)).comp (by fun_prop)
  map_zero_left z := by simp [hp]
  map_one_left z := by simp [hq]
  prop' t z hz := by
    rcases hz with hz | hz
    · rw [hz]; simp only [Set.Icc.coe_zero, ContinuousMap.coe_mk]
      rw [← h0, ← add_mul, sub_add_cancel, one_mul]
      have := hp 0; simp only [Set.Icc.coe_zero] at this; exact this.symm
    · rw [Set.mem_singleton_iff] at hz
      rw [hz]; simp only [Set.Icc.coe_one, ContinuousMap.coe_mk]
      rw [← h1, ← add_mul, sub_add_cancel, one_mul]
      have := hp 1; simp only [Set.Icc.coe_one] at this; exact this.symm

theorem cpath_succ (n : ℕ) : ((cpath n).trans circlePath).Homotopic (cpath (n + 1)) := by
  refine ⟨liftHomotopy _ _ (fun t => 6 * n * min (2 * t) 1 + 6 * max (2 * t - 1) 0)
    (fun t => 6 * (n + 1 : ℕ) * t) (by fun_prop) (by fun_prop) (fun t => ?_) (fun t => rfl) ?_ ?_⟩
  · rw [Path.trans_apply]
    split_ifs with h
    · have e1 : min (2 * (t : ℝ)) 1 = 2 * t := min_eq_left (by linarith)
      have e2 : max (2 * (t : ℝ) - 1) 0 = 0 := max_eq_right (by linarith)
      rw [e1, e2]
      show ((6 * n * (2 * (t : ℝ)) : ℝ) : AddCircle (6 : ℝ)) = _
      congr 1; ring
    · have e1 : min (2 * (t : ℝ)) 1 = 1 := min_eq_right (by linarith)
      have e2 : max (2 * (t : ℝ) - 1) 0 = 2 * t - 1 := max_eq_left (by linarith)
      rw [e1, e2]
      show ((6 * (2 * (t : ℝ) - 1) : ℝ) : AddCircle (6 : ℝ)) = _
      rw [← coe_add_six_mul (6 * (2 * (t : ℝ) - 1)) n]
      congr 1; ring
  · simp
  · simp; push_cast; ring

theorem circle_pow (n : ℕ) :
    (circleClass ^ n : FundamentalGroup GluedConstruction.Circle 0) = Path.Homotopic.Quotient.mk (cpath n) := by
  induction n with
  | zero =>
    rw [pow_zero, FundamentalGroup.one_def]
    have : cpath 0 = Path.refl (0 : GluedConstruction.Circle) := by
      ext t; simp [cpath]
    rw [this]; rfl
  | succ n ih =>
    rw [pow_succ', FundamentalGroup.mul_def, ih]
    show (Path.Homotopic.Quotient.mk (cpath n)).trans (Path.Homotopic.Quotient.mk circlePath) = _
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact Quotient.sound (cpath_succ n)

theorem pair_pow {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (b : FundamentalGroup Y y) (n : ℕ) :
    (LoopTopology.pair (1 : FundamentalGroup X x) b) ^ n = LoopTopology.pair 1 (b ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, FundamentalGroup.one_def, FundamentalGroup.one_def,
      FundamentalGroup.one_def]
    show _ = Path.Homotopic.prod (Path.Homotopic.Quotient.mk (Path.refl x))
      (Path.Homotopic.Quotient.mk (Path.refl y))
    rw [Path.Homotopic.prod_lift]
    rfl
  | succ n ih =>
    rw [pow_succ', FundamentalGroup.mul_def, ih, pow_succ', FundamentalGroup.mul_def]
    show Path.Homotopic.Quotient.trans
      (Path.Homotopic.prod (Path.Homotopic.Quotient.refl x) (b ^ n))
      (Path.Homotopic.prod (Path.Homotopic.Quotient.refl x) b) = _
    rw [Path.Homotopic.comp_prod_eq_prod_comp]
    have : Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.refl x)
        (Path.Homotopic.Quotient.refl x) = Path.Homotopic.Quotient.refl x :=
      Path.Homotopic.Quotient.refl_trans _
    erw [this]; rfl

/-- **The powers of OpenAI's fiber classes are nontrivial.** -/
theorem fiber_pow_ne_one (i : Bool) (n : ℕ) (hn : 0 < n) : fiberClass i ^ n ≠ 1 := by
  obtain ⟨δ, hδ, hhalf, hnc⟩ := exists_uniform_compact_noConjugatePoints
  have hd : δ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hδ, hhalf⟩
  let γ := inclusion i ∘ pieceFiber lowPoint lowPoint_core
  have hγ : ∀ t, γ t = blockMap i (projection lowPoint, ((6 * t : ℝ) : GluedConstruction.Circle)) :=
    fun t => (blockMap_low i t).symm
  have hg := compact_fiber_geodesic hd i
  have hgn := geodesic_scale (realCompactMetric hd) hg (n : ℝ)
  have hc : Continuous (fun t => γ ((n : ℝ) * t)) := continuousOn_univ.1 hgn.1.continuousOn
  have hper : (fun t => γ ((n : ℝ) * t)) 1 = (fun t => γ ((n : ℝ) * t)) 0 := by
    simp only [hγ, mul_one, mul_zero]
    try (have := coe_add_six_mul 0 n; simp only [zero_add] at this; rw [this])
  have hvel : RiemannianCoordinates.velocity (fun t => γ ((n : ℝ) * t)) 0 ≠ 0 := by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I3 γ 0 :=
      ((hg.1 0 (mem_univ 0)).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
    intro h0
    have h1 := velocity_scale hmd (n : ℝ)
    have h2 := compact_fiber_velocity hd i
    have : (n : ℝ) • (RiemannianCoordinates.velocity γ 0 : E3) = 0 := by rw [← h1]; exact h0
    rcases smul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast hn.ne')
    · exact h2 h
  have hess := RiemannianCoordinates.closedGeodesic_essential (realCompactMetric hd)
    (hnc δ hd le_rfl) hgn hper hvel
  intro hnull
  have hnull' : blockHom i ((LoopTopology.pair 1 circleClass) ^ n) = 1 := by
    rw [map_pow]; exact hnull
  rw [pair_pow, circle_pow] at hnull'
  haveI := ChartedSpace.locallyPathConnectedSpace ℂ Surface
  haveI : PathConnectedSpace Surface := PathConnectedSpace.of_locallyPathConnectedSpace
  have hb := (LoopTopology.mapOfEq_eq_one_iff (blockMap i) (blockMap_base i)
    (LoopTopology.pair 1 (Path.Homotopic.Quotient.mk (cpath n)))).mp hnull'
  have hlow := (LoopTopology.fiber_null_transfer (blockMap i)
    (PathConnectedSpace.somePath (projection lowPoint) baseSurface)
    (Path.Homotopic.Quotient.mk (cpath n))).mpr hb
  have hbase : blockMap i (projection lowPoint, 0) = (fun t => γ ((n : ℝ) * t)) 0 := by
    simp only [hγ, mul_zero]; rfl
  have hpath : ((Path.refl (projection lowPoint)).prod (cpath n)).map (blockMap i).continuous =
      (RiemannianCoordinates.closedCurvePath hc hper).cast hbase hbase := by
    ext t
    simp only [Path.map_coe, Function.comp_apply, Path.prod_coe, Path.refl_apply, Path.cast_coe,
      RiemannianCoordinates.closedCurvePath]
    show blockMap i (projection lowPoint, ((6 * n * (t : ℝ) : ℝ) : AddCircle (6 : ℝ))) =
      γ ((n : ℝ) * t)
    rw [hγ]; congr 3; ring
  have he : Path.Homotopic.Quotient.mk
      (((Path.refl (projection lowPoint)).prod (cpath n)).map (blockMap i).continuous) =
      Path.Homotopic.Quotient.mk ((RiemannianCoordinates.closedCurvePath hc hper).cast hbase hbase) := by
    rw [hpath]
  exact hess ((LoopTopology.loop_cast_eq_one_iff hbase _).mp (he.symm.trans hlow))

/-- `FiberInfiniteOrder` holds. -/
theorem fiberInfiniteOrder : FiberInfiniteOrder := by
  intro i h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact fiber_pow_ne_one i n hn h1

/-- **Reader B's CAT(0) corollary, closed outright.** -/
theorem closure_B_reading_no_cat0_action_outright :
    type_of% @ReaderB.Conj.reading_no_cat0_action :=
  closure_B_reading_no_cat0_action fiberInfiniteOrder

end Loops

end CPCat0

#print axioms CPCat0.fiberInfiniteOrder
#print axioms CPCat0.closure_B_reading_no_cat0_action_outright
