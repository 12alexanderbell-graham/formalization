import Readings.conductivity
import ComparatorChallenges.Conductivity

/-!
# Closure of the `conductivity` family (target O, challenge `Conductivity`, scope document 365)

Readings: `Readings.conductivity` (readers A, B, C). Frozen statement:
`OAI.ScalarConductivity.main_nonuniqueness : MainStatement` (used by name only).

## Model gap and how it is bridged

The frozen statement works with `H1Space`, the `L²(B;ℝ⁴)`-closure of jets `(f, ∇f)` of smooth
`f : ℝ³ → ℝ` (a "H" space), `H10` the closure of jets of test functions, the trace space
`H1 ⧸ H10`, and a continuous Dirichlet-to-Neumann operator `Λ` given by
`IsDirichletToNeumann` (unique harmonic representative of each trace, energy pairing). The readers
use weak-gradient pairs `(u, G)` (a "W" space), `H¹₀` as test-function limits, and state
`Λ_{γ₀} = Λ_{γ₁}` as equality of energy pairings for solutions with `u₀ - u₁ ∈ H¹₀`.

Proved here (no sorry): `core_energy_eq` (two harmonic representatives with `H10` difference
have equal energies against every `V`, from `IsDirichletToNeumann` uniqueness), the passage from
readers' pairs to frozen jets (`memLp_jet`, `mem_zeroTrace_of_tendsto`: readers' `H¹₀` lies in the
frozen `H10`), harmonicity from testing against test functions only (`harmonic_of_tests`, via the
energy as an `L²` inner product and continuity), integration by parts for test functions
(`ibp_test`: test functions are readers' `H¹₀` pairs), and choice of representatives equal to `1`
pointwise near the sphere (`modify`, `frozen_reps`). The theorem `transfer` assembles these.

## Named missing facts (Props; each reading is proved modulo them)

* `DensityBridge` (all readers): a weak-gradient pair `(u, G)` in `L²(B)` has its jet in the
  frozen `H1Space`, i.e. `W^{1,2}(B) = H^{1,2}(B)` (smooth functions on `ℝ³` are dense in
  `W^{1,2}` of the ball: dilation plus mollification). Mathlib has no Sobolev spaces and no such
  density theorem. Only this inclusion direction is needed.
* `WeakGradUnique` (reader C only): reader C's `IsH10 U (u0 - u1)` carries its own weak gradient,
  which must equal `g0 - g1` a.e. True by `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`
  after linearity of the integrals; not written out in the time box.
* `BallLipschitzA/B/C` (the "uniqueness fails" readings): `B(0,3)` is a bounded connected Lipschitz
  domain in the reader's sense. True, elementary but long (local graph `√(9 - |y'|²)` truncated to
  a globally Lipschitz function). Not part of any frozen statement.

## Links (reader theorem → status)

Reader A
* `reading_thm_1_1` → closed modulo `DensityBridge`: `closure_A_reading_thm_1_1`
  (from `main_nonuniqueness`; "`γ = 1` on `U ∩ Ω`" pointwise via modified representatives).
* `reading_not_dim_three`, `reading_not_forall_n` → closed modulo `DensityBridge` and
  `BallLipschitzA`: `closure_A_reading_not_dim_three`, `closure_A_reading_not_forall_n`.
* `reading_cor_1_2` → open (c): no frozen statement (Corollary 1.2, localized nonuniqueness on
  arbitrary Lipschitz domains with `2^m` conductivities); its first conjunct is
  `reading_thm_1_1`. Not mentioned in scope document 365: undisclosed omission.

Reader B
* `reading_thm11`, `reading_thm11_i`, `reading_thm11_items` → closed modulo `DensityBridge`:
  `closure_B_reading_thm11`, `closure_B_reading_thm11_i`, `closure_B_reading_thm11_items`.
* `reading_not_uniqueness_all_n` → closed modulo `DensityBridge` and `BallLipschitzB`.
* `reading_cor12` → open (c): no frozen statement (Corollary 1.2); undisclosed omission.

Reader C
* `reading_thm1_1` → closed modulo `DensityBridge` and `WeakGradUnique`: `closure_C_reading_thm1_1`.
* `reading_not_for_every_n_ge_3` → closed modulo `DensityBridge`, `WeakGradUnique`, `BallLipschitzC`.
* `reading_cor1_2` → open (c): no frozen statement (Corollary 1.2); undisclosed omission.

## Degeneracy checks

The frozen `IsDirichletToNeumann` is not weak: it asserts existence and uniqueness of harmonic
representatives for every trace (the scope's "weak solutions exist uniquely"), and the readers'
`SameDtoN`/`SameDN` are not vacuous (e.g. `u = 0, G = 0` is a weak solution for every `γ`, and
every `H¹` test `v` is quantified). The closure goes frozen ⇒ reading, so the frozen statement's
"H"-type `H1Space` is the only place where a model difference enters, and it is the
`DensityBridge`. The scope document's heading ("Joint metric and connection recovery from one
boundary patch") does not match its body or the paper (scalar conductivity nonuniqueness).
-/

namespace ConductivityClosure

open MeasureTheory Filter Topology
open OAI.ScalarConductivity

noncomputable section

/-! ## Frozen side: the core consequence of `IsDirichletToNeumann` -/

theorem core_energy_eq {γ₀ γ₁ : R3 → ℝ} {Λ : DNOperator}
    (h₀ : IsDirichletToNeumann γ₀ Λ) (h₁ : IsDirichletToNeumann γ₁ Λ)
    (U₀ U₁ V : H1) (hU₀ : Harmonic γ₀ U₀) (hU₁ : Harmonic γ₁ U₁) (hd : U₀ - U₁ ∈ H10) :
    energy γ₀ U₀ V = energy γ₁ U₁ V := by
  obtain ⟨u, -, -, huniq, hΛ⟩ := h₀ (trace U₀)
  obtain ⟨u', -, -, huniq', hΛ'⟩ := h₁ (trace U₀)
  have e0 : U₀ = u := huniq U₀ rfl hU₀
  have htr : trace U₁ = trace U₀ := by
    show H10.mkQ U₁ = H10.mkQ U₀
    rw [eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact hd
  have e1 : U₁ = u' := huniq' U₁ htr hU₁
  rw [e0, e1, ← hΛ, ← hΛ']

/-! ## Jets of pairs `(u, G)` -/

/-- The jet `(u, G)` of a function and a vector field, as a map into `ℝ⁴`. -/
def jet (u : R3 → ℝ) (G : R3 → R3) (x : R3) : JetFiber :=
  WithLp.toLp 2 (Fin.cases (u x) (fun i => G x i))

theorem smoothJet_eq_jet (f : R3 → ℝ) : smoothJet f = jet f (gradient f) := rfl

theorem jet_apply_zero (u : R3 → ℝ) (G : R3 → R3) (x : R3) : jet u G x 0 = u x := rfl

theorem jet_apply_succ (u : R3 → ℝ) (G : R3 → R3) (x : R3) (i : Fin 3) :
    jet u G x i.succ = G x i := rfl

theorem jet_sub (u u' : R3 → ℝ) (G G' : R3 → R3) :
    jet (u - u') (G - G') = jet u G - jet u' G' := by
  funext x
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [jet_apply_zero]
  · simp [jet_apply_succ]

theorem norm_sq_jet (u : R3 → ℝ) (G : R3 → R3) (x : R3) :
    ‖jet u G x‖ ^ 2 = u x ^ 2 + ‖G x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [jet_apply_zero, jet_apply_succ]

theorem norm_jet_le (u : R3 → ℝ) (G : R3 → R3) (x : R3) :
    ‖jet u G x‖ ≤ ‖u x‖ + ‖G x‖ := by
  have h := norm_sq_jet u G x
  have h1 := norm_nonneg (jet u G x)
  have h2 := norm_nonneg (G x)
  have h3 : ‖u x‖ ^ 2 = u x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  have h4 := norm_nonneg (u x)
  nlinarith

theorem memLp_of_components {n : ℕ} {μ : Measure R3} (F : R3 → EuclideanSpace ℝ (Fin n))
    (h : ∀ i, MemLp (fun x => F x i) 2 μ) : MemLp F 2 μ := by
  have hF : F = fun x => ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single i (1 : ℝ))) (F x i) := by
    funext x
    ext j
    simp [Pi.single_apply]
  rw [hF]
  exact memLp_finset_sum (f := fun i x => (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single i (1 : ℝ))) (F x i)) Finset.univ (fun i _ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp_memLp' (h i))

theorem memLp_jet {μ : Measure R3} {u : R3 → ℝ} {G : R3 → R3} (hu : MemLp u 2 μ)
    (hG : MemLp G 2 μ) : MemLp (jet u G) 2 μ := by
  apply memLp_of_components
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hu
  · exact (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).comp_memLp' hG

instance ballMeasure_isFinite : IsFiniteMeasure ballMeasure :=
  ⟨by rw [ballMeasure, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

/-! ## Test functions and the closure `zeroTraceAmbient` -/

/-- Smooth compactly supported functions with support in the ball (the frozen generators). -/
def IsTest (f : R3 → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball

theorem gradient_eq_comp (f : R3 → ℝ) :
    gradient f = fun x => (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ f x) := rfl

theorem continuous_gradient_of_test {f : R3 → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    Continuous (gradient f) := by
  rw [gradient_eq_comp]
  exact (InnerProductSpace.toDual ℝ R3).symm.continuous.comp
    (hf.continuous_fderiv (by first | simp | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))

theorem hasCompactSupport_gradient {f : R3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  rw [gradient_eq_comp]
  exact (hf.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ R3).symm) (map_zero _)

theorem memLp_smoothJet_of_test {f : R3 → ℝ} (hf : IsTest f) :
    MemLp (smoothJet f) 2 ballMeasure :=
  memLp_jet (hf.1.continuous.memLp_of_hasCompactSupport hf.2.1)
    ((continuous_gradient_of_test hf.1).memLp_of_hasCompactSupport (hasCompactSupport_gradient hf.2.1))

theorem toLp_test_mem {f : R3 → ℝ} (hf : IsTest f) (h : MemLp (smoothJet f) 2 ballMeasure) :
    h.toLp (smoothJet f) ∈ zeroTraceAmbient :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf.1, hf.2.1, hf.2.2, h, rfl⟩)

/-- A jet that is an `L²` limit of jets of test functions lies in `zeroTraceAmbient`. -/
theorem mem_zeroTrace_of_tendsto (w : R3 → ℝ) (Gw : R3 → R3)
    (hw : MemLp (jet w Gw) 2 ballMeasure) (φ : ℕ → R3 → ℝ) (hφ : ∀ k, IsTest (φ k))
    (hlim : Tendsto (fun k => eLpNorm (jet (φ k) (gradient (φ k)) - jet w Gw) 2 ballMeasure)
      atTop (𝓝 0)) :
    hw.toLp _ ∈ zeroTraceAmbient := by
  have hm : ∀ k, MemLp (smoothJet (φ k)) 2 ballMeasure := fun k => memLp_smoothJet_of_test (hφ k)
  have htend : Tendsto (fun k => (hm k).toLp (smoothJet (φ k))) atTop (𝓝 (hw.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have : ∀ k, ‖(hm k).toLp (smoothJet (φ k)) - hw.toLp (jet w Gw)‖ =
        (eLpNorm (jet (φ k) (gradient (φ k)) - jet w Gw) 2 ballMeasure).toReal := by
      intro k
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
      rfl
    simp_rw [this]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  exact (Submodule.isClosed_topologicalClosure (Submodule.span ℝ compactSmoothJets)).mem_of_tendsto
    htend (Eventually.of_forall fun k => toLp_test_mem (hφ k) (hm k))

/-! ## The energy as an `L²` inner product, and harmonicity from test functions -/

def projL : JetFiber →ₗ[ℝ] JetFiber where
  toFun v := WithLp.toLp 2 (Fin.cases 0 (fun i => v i.succ))
  map_add' a b := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' r a := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

def proj : JetFiber →L[ℝ] JetFiber := LinearMap.toContinuousLinearMap projL

/-- The weak-gradient part of a jet. -/
def wgJ (z : JetSpace) (x : R3) : R3 := WithLp.toLp 2 (fun i => z x i.succ)

theorem inner_proj (v w : JetFiber) :
    inner ℝ (proj v) w =
      inner ℝ (WithLp.toLp 2 (fun i : Fin 3 => v i.succ) : R3)
        (WithLp.toLp 2 (fun i : Fin 3 => w i.succ) : R3) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp [proj, projL]

theorem memLp_T {γ : R3 → ℝ} (hγm : Measurable γ) {C : ℝ} (hC : ∀ᵐ x ∂ballMeasure, |γ x| ≤ C)
    (U : JetSpace) : MemLp (fun x => γ x • proj (U x)) 2 ballMeasure := by
  refine MemLp.of_le ((Lp.memLp U).const_smul (C * ‖proj‖)) ?_ ?_
  · exact hγm.aestronglyMeasurable.smul
      (proj.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
  · filter_upwards [hC] with x hx
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hx
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC0 (norm_nonneg _))]
    calc |γ x| * ‖proj (U x)‖ ≤ C * (‖proj‖ * ‖U x‖) :=
          mul_le_mul hx (proj.le_opNorm _) (norm_nonneg _) hC0
      _ = C * ‖proj‖ * ‖U x‖ := by ring

theorem inner_T {γ : R3 → ℝ} (hγm : Measurable γ) {C : ℝ} (hC : ∀ᵐ x ∂ballMeasure, |γ x| ≤ C)
    (U z : JetSpace) :
    inner ℝ ((memLp_T hγm hC U).toLp _) z =
      ∫ x, γ x * inner ℝ (wgJ U x) (wgJ z x) ∂ballMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_T hγm hC U).coeFn_toLp] with x hx
  rw [hx, real_inner_smul_left, inner_proj]
  rfl

theorem harmonic_of_tests {γ : R3 → ℝ} (hγm : Measurable γ) {C : ℝ}
    (hC : ∀ᵐ x ∂ballMeasure, |γ x| ≤ C) (U : H1)
    (h : ∀ f, IsTest f → ∫ x, γ x * inner ℝ (wgJ U.val x) (gradient f x) ∂ballMeasure = 0) :
    Harmonic γ U := by
  intro w hw
  have e : energy γ U w = inner ℝ ((memLp_T hγm hC U.val).toLp _) w.val := by
    rw [inner_T hγm hC]
    rfl
  rw [e]
  have hle : zeroTraceAmbient ≤
      LinearMap.ker (((innerSL ℝ ((memLp_T hγm hC U.val).toLp _) : JetSpace →L[ℝ] ℝ)) :
        JetSpace →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
    rw [Submodule.span_le]
    rintro z ⟨f, hf1, hf2, hf3, hfm, rfl⟩
    have key := h f ⟨hf1, hf2, hf3⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    show inner ℝ ((memLp_T hγm hC U.val).toLp _) (hfm.toLp _) = 0
    rw [inner_T hγm hC, ← key]
    apply integral_congr_ae
    filter_upwards [hfm.coeFn_toLp] with x hx
    simp only [wgJ, hx]
    rfl
  exact hle hw

/-! ## The missing bridge (W = H on the ball) and the transfer theorem -/

/-- **Missing bridge** (stated, not proved): on the ball `B(0,3)`, a pair `(u, G)` with
`u, G ∈ L²(B)` and `G` the weak gradient of `u` (coordinate directions, smooth compactly
supported tests) has its jet in the frozen `H1Space` (the `L²`-closure of the jets of smooth
functions on `ℝ³`). This is the density of `C^∞(ℝ³)|_B` in `W^{1,2}(B)` (Meyers–Serrin plus the
segment property of the ball: dilate `u` to `u(t·)` on `B(0,3/t)`, then mollify). Mathlib has no
Sobolev spaces and no such density theorem. -/
def DensityBridge : Prop :=
  ∀ (u : R3 → ℝ) (G : R3 → R3) (h : MemLp (jet u G) 2 ballMeasure),
    MemLp u 2 ballMeasure → MemLp G 2 ballMeasure →
    (∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, u x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, G x j * ψ x) →
    h.toLp _ ∈ H1Space

theorem wgJ_toLp {u : R3 → ℝ} {G : R3 → R3} (h : MemLp (jet u G) 2 ballMeasure) :
    wgJ (h.toLp _) =ᵐ[ballMeasure] G := by
  filter_upwards [h.coeFn_toLp] with x hx
  simp only [wgJ, hx]
  rfl

theorem transfer (hW : DensityBridge) {γ₀ γ₁ γ₀' γ₁' : R3 → ℝ} {Λ : DNOperator}
    (h₀ : IsDirichletToNeumann γ₀ Λ) (h₁ : IsDirichletToNeumann γ₁ Λ)
    (hm₀ : Measurable γ₀) (hm₁ : Measurable γ₁) {C : ℝ}
    (hC₀ : ∀ᵐ x ∂ballMeasure, |γ₀ x| ≤ C) (hC₁ : ∀ᵐ x ∂ballMeasure, |γ₁ x| ≤ C)
    (he₀ : γ₀' =ᵐ[ballMeasure] γ₀) (he₁ : γ₁' =ᵐ[ballMeasure] γ₁)
    {u₀ u₁ v : R3 → ℝ} {G₀ G₁ Gv : R3 → R3}
    (hu₀ : MemLp u₀ 2 ballMeasure) (hG₀ : MemLp G₀ 2 ballMeasure)
    (hu₁ : MemLp u₁ 2 ballMeasure) (hG₁ : MemLp G₁ 2 ballMeasure)
    (hv : MemLp v 2 ballMeasure) (hGv : MemLp Gv 2 ballMeasure)
    (wg₀ : ∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, u₀ x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, G₀ x j * ψ x)
    (wg₁ : ∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, u₁ x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, G₁ x j * ψ x)
    (wgv : ∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, v x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, Gv x j * ψ x)
    (hs₀ : ∀ f, IsTest f → ∫ x in ball, γ₀' x * inner ℝ (G₀ x) (gradient f x) = 0)
    (hs₁ : ∀ f, IsTest f → ∫ x in ball, γ₁' x * inner ℝ (G₁ x) (gradient f x) = 0)
    (φ : ℕ → R3 → ℝ) (hφ : ∀ k, IsTest (φ k))
    (hlim : Tendsto (fun k => eLpNorm (jet (φ k) (gradient (φ k)) - jet (u₀ - u₁) (G₀ - G₁)) 2
      ballMeasure) atTop (𝓝 0)) :
    ∫ x in ball, γ₀' x * inner ℝ (G₀ x) (Gv x) = ∫ x in ball, γ₁' x * inner ℝ (G₁ x) (Gv x) := by
  have m₀ := memLp_jet hu₀ hG₀
  have m₁ := memLp_jet hu₁ hG₁
  have mv := memLp_jet hv hGv
  let U₀ : H1 := ⟨m₀.toLp _, hW _ _ m₀ hu₀ hG₀ wg₀⟩
  let U₁ : H1 := ⟨m₁.toLp _, hW _ _ m₁ hu₁ hG₁ wg₁⟩
  let V : H1 := ⟨mv.toLp _, hW _ _ mv hv hGv wgv⟩
  have harm : ∀ {γ γ' : R3 → ℝ} (hm : Measurable γ) (hC : ∀ᵐ x ∂ballMeasure, |γ x| ≤ C)
      (he : γ' =ᵐ[ballMeasure] γ) {u : R3 → ℝ} {G : R3 → R3} (m : MemLp (jet u G) 2 ballMeasure)
      (hU : m.toLp _ ∈ H1Space)
      (hs : ∀ f, IsTest f → ∫ x in ball, γ' x * inner ℝ (G x) (gradient f x) = 0),
      Harmonic γ ⟨m.toLp _, hU⟩ := by
    intro γ γ' hm hC he u G m hU hs
    refine harmonic_of_tests hm hC _ (fun f hf => ?_)
    rw [← hs f hf]
    apply integral_congr_ae
    filter_upwards [wgJ_toLp m, he] with x hx hx'
    simp only [hx, hx']
  have H₀ : Harmonic γ₀ U₀ := harm hm₀ hC₀ he₀ m₀ _ hs₀
  have H₁ : Harmonic γ₁ U₁ := harm hm₁ hC₁ he₁ m₁ _ hs₁
  have hd : U₀ - U₁ ∈ H10 := by
    have md := memLp_jet (hu₀.sub hu₁) (hG₀.sub hG₁)
    have hmem := mem_zeroTrace_of_tendsto _ _ md φ hφ hlim
    show (U₀ - U₁).val ∈ zeroTraceAmbient
    have : (U₀ - U₁).val = md.toLp _ := by
      show m₀.toLp _ - m₁.toLp _ = md.toLp _
      rw [← MemLp.toLp_sub]
      exact (MemLp.toLp_eq_toLp_iff _ _).2 (EventuallyEq.of_eq (jet_sub _ _ _ _).symm)
    rw [this]
    exact hmem
  have key := core_energy_eq h₀ h₁ U₀ U₁ V H₀ H₁ hd
  have en : ∀ {γ γ' : R3 → ℝ} (he : γ' =ᵐ[ballMeasure] γ) {u : R3 → ℝ} {G : R3 → R3}
      (m : MemLp (jet u G) 2 ballMeasure) (hU : m.toLp _ ∈ H1Space),
      energy γ ⟨m.toLp _, hU⟩ V = ∫ x in ball, γ' x * inner ℝ (G x) (Gv x) := by
    intro γ γ' he u G m hU
    apply integral_congr_ae
    filter_upwards [wgJ_toLp m, wgJ_toLp mv, he] with x hx hxv hx'
    show γ x * inner ℝ (wgJ _ x) (wgJ _ x) = _
    rw [hx, hxv, hx']
  rw [← en he₀ m₀, ← en he₁ m₁]
  exact key

/-! ## Test functions are `H¹₀` pairs in the readers' sense (integration by parts) -/

theorem test_zero_outside {f : R3 → ℝ} (hf : IsTest f) {x : R3} (hx : x ∉ ball) : f x = 0 := by
  by_contra h
  exact hx (hf.2.2 (subset_tsupport _ h))

theorem inner_gradient (f : R3 → ℝ) (x v : R3) :
    inner ℝ (gradient f x) v = fderiv ℝ f x v := by
  rw [gradient_eq_comp]
  exact InnerProductSpace.toDual_symm_apply

theorem continuous_fderiv_apply_of_test {f : R3 → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (v : R3) :
    Continuous (fun x => fderiv ℝ f x v) :=
  (hf.continuous_fderiv (by first | simp | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).clm_apply
    continuous_const

theorem ibp_test {f ψ : R3 → ℝ} (hf : IsTest f) (hψ : IsTest ψ) (v : R3) :
    ∫ x in ball, f x * fderiv ℝ ψ x v = -∫ x in ball, inner ℝ (gradient f x) v * ψ x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [test_zero_outside hf hx, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [test_zero_outside hψ hx, mul_zero])]
  simp_rw [inner_gradient]
  have hdf : ∀ x, DifferentiableAt ℝ f x := fun x =>
    (hf.1.differentiable (by first | simp | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) x
  have hdψ : ∀ x, DifferentiableAt ℝ ψ x := fun x =>
    (hψ.1.differentiable (by first | simp | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) x
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_fderiv_apply_of_test hf.1 v).mul hψ.1.continuous).integrable_of_hasCompactSupport
      (hψ.2.1.mul_left)
  · exact (hf.1.continuous.mul (continuous_fderiv_apply_of_test hψ.1 v)).integrable_of_hasCompactSupport
      (hf.2.1.mul_right)
  · exact (hf.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport (hf.2.1.mul_right)
  all_goals first
    | exact fun x _ => hdf x
    | exact fun x _ => hdψ x
    | exact fun x => hdf x
    | exact fun x => hdψ x

theorem memLp_test {f : R3 → ℝ} (hf : IsTest f) : MemLp f 2 ballMeasure :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2.1

theorem memLp_gradient_test {f : R3 → ℝ} (hf : IsTest f) : MemLp (gradient f) 2 ballMeasure :=
  (continuous_gradient_of_test hf.1).memLp_of_hasCompactSupport (hasCompactSupport_gradient hf.2.1)

theorem readerA_isH10_test {f : R3 → ℝ} (hf : IsTest f) :
    ReaderA.IsH10 ReaderA.Ω₃ f (gradient f) := by
  refine ⟨⟨memLp_test hf, memLp_gradient_test hf, fun ψ hψ v => ibp_test hf hψ v⟩,
    fun _ => f, fun _ => hf, ?_, ?_⟩ <;> simp

theorem readerB_isH10_test {f : R3 → ℝ} (hf : IsTest f) :
    ReaderB.IsH10 ReaderB.ball3 f (gradient f) := by
  refine ⟨⟨memLp_test hf, memLp_gradient_test hf, fun ψ hψ v => ibp_test hf hψ v⟩,
    fun _ => f, fun _ => hf, ?_, ?_⟩ <;> simp

/-! ## Choosing representatives equal to `1` near the boundary -/

theorem modify {γ : R3 → ℝ} (hm : Measurable γ) {r₀ r : ℝ} (hr : r₀ ≤ r)
    (he : ∀ᵐ x ∂ballMeasure, r₀ < ‖x‖ → γ x = 1) :
    Measurable (fun x : R3 => if r < ‖x‖ then (1 : ℝ) else γ x) ∧
      (fun x : R3 => if r < ‖x‖ then (1 : ℝ) else γ x) =ᵐ[ballMeasure] γ ∧
      ∀ x : R3, r < ‖x‖ → (if r < ‖x‖ then (1 : ℝ) else γ x) = 1 := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_const hm,
    ?_, fun x hx => if_pos hx⟩
  filter_upwards [he] with x hx
  by_cases h : r < ‖x‖
  · rw [if_pos h, hx (lt_of_le_of_lt hr h)]
  · rw [if_neg h]

theorem abs_le_of_bounds {γ : R3 → ℝ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ᵐ x ∂ballMeasure, c ≤ γ x ∧ γ x ≤ C) : ∀ᵐ x ∂ballMeasure, |γ x| ≤ C := by
  filter_upwards [hb] with x hx
  exact abs_le.2 ⟨by linarith [hx.1, hx.2], hx.2⟩

theorem weakGrad_coord {u : R3 → ℝ} {G : R3 → R3}
    (h : ∀ ψ : R3 → ℝ, IsTest ψ → ∀ v : R3,
      ∫ x in ball, u x * fderiv ℝ ψ x v = -∫ x in ball, inner ℝ (G x) v * ψ x) :
    ∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, u x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, G x j * ψ x := by
  intro ψ hψ j
  rw [h ψ hψ]
  simp [EuclideanSpace.inner_single_right]

theorem ballMeasure_set_pos {γ₀ γ₁ γ₀' γ₁' : R3 → ℝ} (he₀ : γ₀' =ᵐ[ballMeasure] γ₀)
    (he₁ : γ₁' =ᵐ[ballMeasure] γ₁) (h : 0 < ballMeasure {x | γ₀ x ≠ γ₁ x}) :
    0 < volume {x : R3 | x ∈ Metric.ball (0 : R3) 3 ∧ γ₀' x ≠ γ₁' x} := by
  have e : {x : R3 | x ∈ Metric.ball (0 : R3) 3 ∧ γ₀' x ≠ γ₁' x} =
      {x | γ₀' x ≠ γ₁' x} ∩ Metric.ball (0 : R3) 3 := by
    ext x; simp [and_comm]
  rw [e, ← Measure.restrict_apply' measurableSet_ball]
  have : {x | γ₀' x ≠ γ₁' x} =ᵐ[ballMeasure] {x | γ₀ x ≠ γ₁ x} := by
    filter_upwards [he₀, he₁] with x h0 h1
    simp [h0, h1]
  rw [show volume.restrict (Metric.ball (0 : R3) 3) = ballMeasure from rfl, measure_congr this]
  exact h

/-! ## `L²` convergence of jets from the readers' convergence statements -/

theorem eLpNorm_jet_le {a : R3 → ℝ} {b : R3 → R3} (ha : MemLp a 2 ballMeasure)
    (hb : MemLp b 2 ballMeasure) :
    eLpNorm (jet a b) 2 ballMeasure ≤ eLpNorm a 2 ballMeasure + eLpNorm b 2 ballMeasure := by
  have hj : AEStronglyMeasurable (jet a b) ballMeasure := (memLp_jet ha hb).aestronglyMeasurable
  have h : ∀ x, ‖jet a b x‖ ≤ ‖((fun x => ‖a x‖) + fun x => ‖b x‖) x‖ := fun x => by
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_jet_le a b x
  have na : eLpNorm (fun x => ‖a x‖) 2 ballMeasure = eLpNorm a 2 ballMeasure := by
    first | exact eLpNorm_norm a ha.aestronglyMeasurable | exact eLpNorm_norm a
  have nb : eLpNorm (fun x => ‖b x‖) 2 ballMeasure = eLpNorm b 2 ballMeasure := by
    first | exact eLpNorm_norm b hb.aestronglyMeasurable | exact eLpNorm_norm b
  calc eLpNorm (jet a b) 2 ballMeasure
      ≤ eLpNorm ((fun x => ‖a x‖) + fun x => ‖b x‖) 2 ballMeasure := by
        first | exact eLpNorm_mono hj h | exact eLpNorm_mono h
    _ ≤ eLpNorm (fun x => ‖a x‖) 2 ballMeasure + eLpNorm (fun x => ‖b x‖) 2 ballMeasure := by
        first
          | exact eLpNorm_add_le ha.aestronglyMeasurable.norm hb.aestronglyMeasurable.norm
              (by norm_num)
          | exact eLpNorm_add_le (by norm_num)
    _ = _ := by rw [na, nb]

theorem tendsto_jet {φ : ℕ → R3 → ℝ} (hφ : ∀ k, IsTest (φ k)) {w : R3 → ℝ} {Gw : R3 → R3}
    (hw : MemLp w 2 ballMeasure) (hGw : MemLp Gw 2 ballMeasure)
    (h1 : Tendsto (fun k => eLpNorm (φ k - w) 2 ballMeasure) atTop (𝓝 0))
    (h2 : Tendsto (fun k => eLpNorm (gradient (φ k) - Gw) 2 ballMeasure) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (jet (φ k) (gradient (φ k)) - jet w Gw) 2 ballMeasure)
      atTop (𝓝 0) := by
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun k => by positivity)
    (fun k => ?_)
  rw [← jet_sub]
  exact eLpNorm_jet_le ((memLp_test (hφ k)).sub hw) ((memLp_gradient_test (hφ k)).sub hGw)

theorem tendsto_eLpNorm_of_integral_sq {E : Type*} [NormedAddCommGroup E] {F : ℕ → R3 → E}
    (hF : ∀ k, MemLp (F k) 2 ballMeasure)
    (h : Tendsto (fun k => ∫ x, ‖F k x‖ ^ 2 ∂ballMeasure) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) 2 ballMeasure) atTop (𝓝 0) := by
  have e : ∀ k, eLpNorm (F k) 2 ballMeasure =
      ENNReal.ofReal ((∫ x, ‖F k x‖ ^ 2 ∂ballMeasure) ^ (2 : ℝ)⁻¹) := by
    intro k
    rw [(hF k).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  simp_rw [e]
  have hc : Continuous (fun t : ℝ => ENNReal.ofReal (t ^ (2 : ℝ)⁻¹)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by norm_num))
  have := (hc.tendsto 0).comp h
  rwa [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at this

/-! ## Reader A -/

/-- The frozen theorem with representatives equal to `1` pointwise near the boundary. -/
theorem frozen_reps : ∃ (γ₀ γ₁ γ₀' γ₁' : R3 → ℝ) (c C r : ℝ) (Λ : DNOperator),
    0 < c ∧ c < C ∧ r < 3 ∧ Measurable γ₀ ∧ Measurable γ₁ ∧ Measurable γ₀' ∧ Measurable γ₁' ∧
    (∀ᵐ x ∂ballMeasure, c ≤ γ₀ x ∧ γ₀ x ≤ C) ∧ (∀ᵐ x ∂ballMeasure, c ≤ γ₁ x ∧ γ₁ x ≤ C) ∧
    γ₀' =ᵐ[ballMeasure] γ₀ ∧ γ₁' =ᵐ[ballMeasure] γ₁ ∧
    (∀ x : R3, r < ‖x‖ → γ₀' x = 1 ∧ γ₁' x = 1) ∧
    0 < ballMeasure {x | γ₀ x ≠ γ₁ x} ∧
    IsDirichletToNeumann γ₀ Λ ∧ IsDirichletToNeumann γ₁ Λ := by
  obtain ⟨γ₀, γ₁, c, C, Λ, hc, hcC, hm₀, hm₁, -, -, hb₀, hb₁, ⟨r₀, -, hr₀3, he₀⟩,
    ⟨r₁, -, hr₁3, he₁⟩, hpos, hD₀, hD₁⟩ := main_nonuniqueness
  obtain ⟨hm₀', hae₀, hone₀⟩ := modify hm₀ (le_max_left r₀ r₁) he₀
  obtain ⟨hm₁', hae₁, hone₁⟩ := modify hm₁ (le_max_right r₀ r₁) he₁
  exact ⟨γ₀, γ₁, _, _, c, C, max r₀ r₁, Λ, hc, hcC, max_lt hr₀3 hr₁3, hm₀, hm₁, hm₀', hm₁',
    hb₀, hb₁, hae₀, hae₁, fun x hx => ⟨hone₀ x hx, hone₁ x hx⟩, hpos, hD₀, hD₁⟩

theorem ae_bounds_congr {γ γ' : R3 → ℝ} {c C : ℝ} (he : γ' =ᵐ[ballMeasure] γ)
    (hb : ∀ᵐ x ∂ballMeasure, c ≤ γ x ∧ γ x ≤ C) : ∀ᵐ x ∂ballMeasure, c ≤ γ' x ∧ γ' x ≤ C := by
  filter_upwards [he, hb] with x hx hb
  rw [hx]
  exact hb

theorem closure_A_reading_thm_1_1 (hW : DensityBridge) : type_of% @ReaderA.reading_thm_1_1 := by
  obtain ⟨γ₀, γ₁, γ₀', γ₁', c, C, r, Λ, hc, hcC, hr3, hm₀, hm₁, hm₀', hm₁', hb₀, hb₁, hae₀, hae₁,
    hone, hpos, hD₀, hD₁⟩ := frozen_reps
  refine ⟨c, C, hc, hcC, γ₀', γ₁', ⟨hm₀'.aestronglyMeasurable, ae_bounds_congr hae₀ hb₀⟩,
    ⟨hm₁'.aestronglyMeasurable, ae_bounds_congr hae₁ hb₁⟩, ?_, ballMeasure_set_pos hae₀ hae₁ hpos, ?_⟩
  · refine ⟨{x | r < ‖x‖}, isOpen_lt continuous_const continuous_norm, ?_,
      fun x hx => hone x hx.1⟩
    rw [ReaderA.Ω₃, frontier_ball _ (by norm_num)]
    intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    show r < ‖x‖
    rw [hx]
    exact hr3
  · intro u₀ G₀ u₁ G₁ hs₀ hs₁ hd v Gv hv
    obtain ⟨φ, hφ, hl1, hl2⟩ := hd.2
    exact transfer hW hD₀ hD₁ hm₀ hm₁ (abs_le_of_bounds hc hb₀) (abs_le_of_bounds hc hb₁) hae₀ hae₁
      hs₀.1.1 hs₀.1.2.1 hs₁.1.1 hs₁.1.2.1 hv.1 hv.2.1 (weakGrad_coord hs₀.1.2.2)
      (weakGrad_coord hs₁.1.2.2) (weakGrad_coord hv.2.2)
      (fun f hf => hs₀.2 f (gradient f) (readerA_isH10_test hf))
      (fun f hf => hs₁.2 f (gradient f) (readerA_isH10_test hf))
      φ hφ (tendsto_jet hφ (hs₀.1.1.sub hs₁.1.1) (hs₀.1.2.1.sub hs₁.1.2.1) hl1 hl2)

/-- **Missing bridge** (reader A): the ball `B(0,3)` is a bounded connected Lipschitz domain in
reader A's sense. True (near `p` with `‖p‖ = 3`, take `ν = p/3` and `g` a Lipschitz truncation of
`y ↦ √(9 - ‖y - ⟪y,ν⟫ν‖²)`), not proved here. -/
def BallLipschitzA : Prop := ReaderA.IsBCLDomain ReaderA.Ω₃

theorem closure_A_reading_not_dim_three (hW : DensityBridge) (hL : BallLipschitzA) :
    type_of% @ReaderA.reading_not_dim_three := by
  intro hU
  obtain ⟨c, C, hc, hcC, γ₀, γ₁, h₀, h₁, -, hpos, hS⟩ := closure_A_reading_thm_1_1 hW
  have := hU ReaderA.Ω₃ hL c C hc hcC.le γ₀ γ₁ h₀ h₁ hS
  rw [this] at hpos
  exact lt_irrefl _ hpos

theorem closure_A_reading_not_forall_n (hW : DensityBridge) (hL : BallLipschitzA) :
    type_of% @ReaderA.reading_not_forall_n :=
  fun h => closure_A_reading_not_dim_three hW hL (h 3 le_rfl)

/-! ## Reader B -/

theorem closure_B_reading_thm11 (hW : DensityBridge) : type_of% @ReaderB.reading_thm11 := by
  obtain ⟨γ₀, γ₁, c, C, Λ, hc, hcC, hm₀, hm₁, -, -, hb₀, hb₁, ⟨r₀, -, hr₀3, he₀⟩,
    ⟨r₁, -, hr₁3, he₁⟩, hpos, hD₀, hD₁⟩ := main_nonuniqueness
  have one : ∀ {γ : R3 → ℝ} {r : ℝ}, r < 3 → (∀ᵐ x ∂ballMeasure, r < ‖x‖ → γ x = 1) →
      ReaderB.OneNearBoundary ReaderB.ball3 γ := by
    intro γ r hr he
    have hU : MeasurableSet {x : R3 | r < ‖x‖} := measurableSet_lt measurable_const measurable_norm
    refine ⟨{x | r < ‖x‖}, isOpen_lt continuous_const continuous_norm, ?_, ?_⟩
    · rw [ReaderB.ball3, frontier_ball _ (by norm_num)]
      intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      show r < ‖x‖
      rw [hx]
      exact hr
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left he,
        ae_restrict_mem (measurableSet_ball.inter hU)] with x h1 h2
      exact h1 h2.2
  refine ⟨c, C, hc, hcC, γ₀, γ₁, ⟨hc, hcC, hm₀.aestronglyMeasurable, hb₀⟩,
    ⟨hc, hcC, hm₁.aestronglyMeasurable, hb₁⟩, one hr₀3 he₀, one hr₁3 he₁,
    ballMeasure_set_pos (EventuallyEq.refl _ _) (EventuallyEq.refl _ _) hpos, ?_⟩
  intro u₀ u₁ v g₀ g₁ gv hs₀ hs₁ hd hv
  obtain ⟨φ, hφ, hl1, hl2⟩ := hd.2
  have md0 := (hs₀.1.1.sub hs₁.1.1)
  have md1 := (hs₀.1.2.1.sub hs₁.1.2.1)
  have t1 : Tendsto (fun k => eLpNorm (φ k - (u₀ - u₁)) 2 ballMeasure) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_integral_sq (fun k => (memLp_test (hφ k)).sub md0) ?_
    refine hl1.congr (fun k => ?_)
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have t2 : Tendsto (fun k => eLpNorm (gradient (φ k) - (g₀ - g₁)) 2 ballMeasure) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_integral_sq (fun k => (memLp_gradient_test (hφ k)).sub md1) ?_
    refine hl2.congr (fun k => ?_)
    rfl
  exact transfer hW hD₀ hD₁ hm₀ hm₁ (abs_le_of_bounds hc hb₀) (abs_le_of_bounds hc hb₁)
    (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
    hs₀.1.1 hs₀.1.2.1 hs₁.1.1 hs₁.1.2.1 hv.1 hv.2.1 (weakGrad_coord hs₀.1.2.2)
    (weakGrad_coord hs₁.1.2.2) (weakGrad_coord hv.2.2)
    (fun f hf => hs₀.2 f (gradient f) (readerB_isH10_test hf))
    (fun f hf => hs₁.2 f (gradient f) (readerB_isH10_test hf))
    φ hφ (tendsto_jet hφ md0 md1 t1 t2)

theorem closure_B_reading_thm11_i (hW : DensityBridge) : type_of% @ReaderB.reading_thm11_i := by
  obtain ⟨c, C, hc, hcC, γ₀, γ₁, h₀, h₁, -⟩ := closure_B_reading_thm11 hW
  exact ⟨c, C, hc, hcC, γ₀, γ₁, h₀, h₁⟩

theorem closure_B_reading_thm11_items (hW : DensityBridge) :
    type_of% @ReaderB.reading_thm11_items := by
  obtain ⟨c, C, hc, hcC, γ₀, γ₁, h₀, h₁, o₀, o₁, hp, hS⟩ := closure_B_reading_thm11 hW
  exact ⟨c, C, hc, hcC, γ₀, γ₁, ⟨h₀, h₁⟩, ⟨o₀, o₁⟩, hp, hS⟩

/-- **Missing bridge** (reader B): the ball is a Lipschitz domain in reader B's sense. -/
def BallLipschitzB : Prop := ReaderB.IsLipschitzDomain ReaderB.ball3

theorem not_ae_of_pos {Ω : Set R3} (hΩ : MeasurableSet Ω) {γ₀ γ₁ : R3 → ℝ}
    (hpos : 0 < volume {x | x ∈ Ω ∧ γ₀ x ≠ γ₁ x}) : ¬ (∀ᵐ x ∂(volume.restrict Ω), γ₀ x = γ₁ x) := by
  intro h
  rw [ae_restrict_iff' hΩ, ae_iff] at h
  have e : {x | ¬(x ∈ Ω → γ₀ x = γ₁ x)} = {x | x ∈ Ω ∧ γ₀ x ≠ γ₁ x} := by
    ext x; simp
  rw [e] at h
  rw [h] at hpos
  exact lt_irrefl _ hpos

theorem closure_B_reading_not_uniqueness_all_n (hW : DensityBridge) (hL : BallLipschitzB) :
    type_of% @ReaderB.reading_not_uniqueness_all_n := by
  intro h
  obtain ⟨c, C, -, -, γ₀, γ₁, h₀, h₁, -, -, hp, hS⟩ := closure_B_reading_thm11 hW
  exact not_ae_of_pos measurableSet_ball hp (h 3 le_rfl ReaderB.ball3 c C γ₀ γ₁ hL h₀ h₁ hS)

/-! ## Reader C -/

/-- **Missing bridge** (reader C only): uniqueness of weak gradients on the ball. Reader C's
`IsH10 U (u0 - u1)` carries its own weak gradient `W` of `u0 - u1`, which must be identified with
`g0 - g1` a.e. True: it follows from `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`
(the `L²` gradients are locally integrable on the ball) after splitting the integrals; not
written out here. -/
def WeakGradUnique : Prop :=
  ∀ (u₀ u₁ : R3 → ℝ) (G₀ G₁ W : R3 → R3),
    MemLp u₀ 2 ballMeasure → MemLp u₁ 2 ballMeasure →
    MemLp G₀ 2 ballMeasure → MemLp G₁ 2 ballMeasure → MemLp W 2 ballMeasure →
    (∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, u₀ x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, G₀ x j * ψ x) →
    (∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, u₁ x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, G₁ x j * ψ x) →
    (∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, (u₀ x - u₁ x) * fderiv ℝ ψ x (EuclideanSpace.single j 1) =
        -∫ x in ball, W x j * ψ x) →
    W =ᵐ[ballMeasure] G₀ - G₁

theorem gradient_apply (f : R3 → ℝ) (x : R3) (j : Fin 3) :
    gradient f x j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [← inner_gradient, EuclideanSpace.inner_single_right]
  simp

theorem inner_toLp_sum (a b : Fin 3 → ℝ) :
    inner ℝ (WithLp.toLp 2 a : R3) (WithLp.toLp 2 b : R3) = ∑ j, a j * b j := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

theorem closure_C_reading_thm1_1 (hW : DensityBridge) (hU : WeakGradUnique) :
    type_of% @ReaderC.reading_thm1_1 := by
  obtain ⟨γ₀, γ₁, γ₀', γ₁', c, C, r, Λ, hc, hcC, hr3, hm₀, hm₁, hm₀', hm₁', hb₀, hb₁, hae₀, hae₁,
    hone, hpos, hD₀, hD₁⟩ := frozen_reps
  refine ⟨γ₀', γ₁', c, C, hc, hcC, ⟨hm₀', ae_bounds_congr hae₀ hb₀⟩,
    ⟨hm₁', ae_bounds_congr hae₁ hb₁⟩, ⟨max r 0, le_max_right _ _, max_lt hr3 (by norm_num),
      fun x _ hx => hone x (lt_of_le_of_lt (le_max_left _ _) hx)⟩,
    ballMeasure_set_pos hae₀ hae₁ hpos, ?_⟩
  intro u0 u1 g0 g1 hs₀ hs₁ hd v gv hv
  obtain ⟨-, φ, gw, hφ, hgw, hlim⟩ := hd
  let T : (R3 → Fin 3 → ℝ) → R3 → R3 := fun g x => WithLp.toLp 2 (g x)
  have mT : ∀ {g : R3 → Fin 3 → ℝ}, (∀ j, MemLp (fun x => g x j) 2 ballMeasure) →
      MemLp (T g) 2 ballMeasure := fun h => memLp_of_components _ h
  have hs : ∀ {γ : R3 → ℝ} {u : R3 → ℝ} {g : R3 → Fin 3 → ℝ}, ReaderC.IsWeakSol γ ball u g →
      ∀ f, IsTest f → ∫ x in ball, γ x * inner ℝ (T g x) (gradient f x) = 0 := by
    intro γ u g h f hf
    rw [← h.2 f hf]
    congr 1
    funext x
    rw [show gradient f x = WithLp.toLp 2 (fun j => gradient f x j) from rfl, inner_toLp_sum]
    simp only [gradient_apply]
    rfl
  have hwg : ∀ {u : R3 → ℝ} {g : R3 → Fin 3 → ℝ}, ReaderC.IsH1Grad ball u g →
      ∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
        ∫ x in ball, u x * fderiv ℝ ψ x (EuclideanSpace.single j 1) =
          -∫ x in ball, T g x j * ψ x := fun h ψ hψ j => h.2.2 ψ hψ j
  have mg0 := mT hs₀.1.2.1
  have mg1 := mT hs₁.1.2.1
  have mgw := mT hgw.2.1
  have hWe : T gw =ᵐ[ballMeasure] T g0 - T g1 :=
    hU u0 u1 _ _ _ hs₀.1.1 hs₁.1.1 mg0 mg1 mgw (hwg hs₀.1) (hwg hs₁.1) (hwg hgw)
  have md0 := hs₀.1.1.sub hs₁.1.1
  have tl : Tendsto (fun k => eLpNorm (jet (φ k) (gradient (φ k)) - jet (u0 - u1) (T g0 - T g1)) 2
      ballMeasure) atTop (𝓝 0) := by
    have t0 : Tendsto (fun k => eLpNorm (jet (φ k) (gradient (φ k)) - jet (u0 - u1) (T gw)) 2
        ballMeasure) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_integral_sq (fun k => (memLp_smoothJet_of_test (hφ k)).sub
        (memLp_jet md0 mgw)) ?_
      refine hlim.congr (fun k => ?_)
      congr 1
      funext x
      rw [← jet_sub, norm_sq_jet, EuclideanSpace.norm_sq_eq]
      simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      first
        | (rw [PiLp.sub_apply, gradient_apply]; rfl)
        | (simp only [WithLp.ofLp_sub, Pi.sub_apply, gradient_apply]; rfl)
    refine t0.congr (fun k => eLpNorm_congr_ae ?_)
    filter_upwards [hWe] with x hx
    simp only [Pi.sub_apply, jet, hx]
  have key := transfer hW hD₀ hD₁ hm₀ hm₁ (abs_le_of_bounds hc hb₀) (abs_le_of_bounds hc hb₁)
    hae₀ hae₁ hs₀.1.1 mg0 hs₁.1.1 mg1 hv.1 (mT hv.2.1) (hwg hs₀.1) (hwg hs₁.1) (hwg hv)
    (hs hs₀) (hs hs₁) φ hφ tl
  simp only [T, inner_toLp_sum] at key
  exact key

/-- **Missing bridge** (reader C): the ball is a Lipschitz domain in reader C's sense. -/
def BallLipschitzC : Prop := ReaderC.IsLipschitzDomain (Metric.ball (0 : ReaderC.Rn 3) 3)

theorem closure_C_reading_not_for_every_n_ge_3 (hW : DensityBridge) (hU : WeakGradUnique)
    (hL : BallLipschitzC) : type_of% @ReaderC.reading_not_for_every_n_ge_3 := by
  intro h
  obtain ⟨γ₀, γ₁, c, C, hc, hcC, h₀, h₁, -, hp, hS⟩ := closure_C_reading_thm1_1 hW hU
  exact not_ae_of_pos measurableSet_ball hp (h 3 le_rfl _ hL c C hc hcC.le γ₀ γ₁ h₀ h₁ hS)

end

end ConductivityClosure

#print axioms ConductivityClosure.closure_A_reading_thm_1_1
#print axioms ConductivityClosure.closure_A_reading_not_dim_three
#print axioms ConductivityClosure.closure_A_reading_not_forall_n
#print axioms ConductivityClosure.closure_B_reading_thm11
#print axioms ConductivityClosure.closure_B_reading_thm11_i
#print axioms ConductivityClosure.closure_B_reading_thm11_items
#print axioms ConductivityClosure.closure_B_reading_not_uniqueness_all_n
#print axioms ConductivityClosure.closure_C_reading_thm1_1
#print axioms ConductivityClosure.closure_C_reading_not_for_every_n_ge_3
#print axioms ConductivityClosure.core_energy_eq
#print axioms ConductivityClosure.transfer
