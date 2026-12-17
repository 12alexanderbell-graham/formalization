import Closure.ConductivityDensity
import Closure.ConductivityGlueA3

/-!
# O125, reader A: `GoodOn` on the ball `B(0,3)` from the frozen theorem (run 2026-12-17T1827Z)

For two frozen conductivities with the same frozen Dirichlet-to-Neumann operator `Λ`
(`IsDirichletToNeumann γa Λ`, `IsDirichletToNeumann γb Λ`), every reader-A `γa`-weak solution on
`Ω₃ = B(0,3)` has a `γb` partner with the same trace and the same energy pairings: the frozen
`IsDirichletToNeumann γb Λ` gives the partner (existence), `DensityBridge` (proved) brings reader
pairs into the frozen `H1`, and the partner's representative is read back as a reader pair.
-/

namespace BallA

open MeasureTheory Filter Topology Set
open OAI.ScalarConductivity ConductivityClosure GlueA
open scoped ENNReal

theorem meas_eq : volume.restrict ReaderA.Ω₃ = ballMeasure := rfl

/-! ## Compact smooth jets: closed under the vector operations, so `H10` is a sequential closure -/

theorem gradient_add' {f g : R3 → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) : gradient (f + g) = gradient f + gradient g := by
  ext1 x
  simp only [gradient, Pi.add_apply]
  rw [fderiv_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x), map_add]

theorem gradient_smul' (a : ℝ) {f : R3 → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    gradient (a • f) = a • gradient f := by
  ext1 x
  simp only [gradient, Pi.smul_apply]
  rw [fderiv_const_smul ((hf.differentiable (by simp)) x), map_smul]

theorem smoothJet_add {f g : R3 → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) : smoothJet (f + g) = smoothJet f + smoothJet g := by
  funext x
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [smoothJet]
  · simp [smoothJet, gradient_add' hf hg]

theorem smoothJet_smul (a : ℝ) {f : R3 → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    smoothJet (a • f) = a • smoothJet f := by
  funext x
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [smoothJet]
  · simp [smoothJet, gradient_smul' a hf]

theorem span_subset :
    (Submodule.span ℝ compactSmoothJets : Set JetSpace) ⊆ compactSmoothJets := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z h => exact h
  | zero =>
    have h0 : smoothJet (0 : R3 → ℝ) = 0 := by
      funext x; ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [smoothJet]
      · have : gradient (0 : R3 → ℝ) = 0 := by ext1 x; simp [gradient]
        simp [smoothJet, this]
    have hm : MemLp (smoothJet (0 : R3 → ℝ)) 2 ballMeasure := by rw [h0]; exact MemLp.zero
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp [tsupport], hm, ?_⟩
    rw [eq_comm, MemLp.toLp_eq_toLp_iff (g := 0) hm MemLp.zero |>.2 (by rw [h0])]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨f, hf1, hf2, hf3, hfm, rfl⟩ := hx
    obtain ⟨g, hg1, hg2, hg3, hgm, rfl⟩ := hy
    have hm : MemLp (smoothJet (f + g)) 2 ballMeasure := by
      rw [smoothJet_add hf1 hg1]; exact hfm.add hgm
    refine ⟨f + g, hf1.add hg1, hf2.add hg2, (tsupport_add f g).trans (union_subset hf3 hg3), hm, ?_⟩
    rw [← MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (EventuallyEq.of_eq (smoothJet_add hf1 hg1).symm)
  | smul a x _ hx =>
    obtain ⟨f, hf1, hf2, hf3, hfm, rfl⟩ := hx
    have hm : MemLp (smoothJet (a • f)) 2 ballMeasure := by
      rw [smoothJet_smul a hf1]; exact hfm.const_smul a
    refine ⟨a • f, hf1.const_smul a, hf2.smul_left,
      (fun x hx => hf3 (tsupport_smul_subset_right (fun _ : R3 => a) f hx)),
      hm, ?_⟩
    rw [← MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (EventuallyEq.of_eq (smoothJet_smul a hf1).symm)

theorem zeroTrace_seq {z : JetSpace} (hz : z ∈ zeroTraceAmbient) :
    ∃ φ : ℕ → R3 → ℝ, (∀ k, IsTest (φ k)) ∧
      Tendsto (fun k => eLpNorm (smoothJet (φ k) - (z : R3 → JetFiber)) 2 ballMeasure) atTop (𝓝 0) := by
  have hcl : z ∈ closure (compactSmoothJets : Set JetSpace) :=
    closure_mono span_subset hz
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose f hf1 hf2 hf3 hfm hfe using hy
  refine ⟨f, fun k => ⟨hf1 k, hf2 k, hf3 k⟩, ?_⟩
  have h := (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
  have e : ∀ k, ‖y k - z‖ = (eLpNorm (smoothJet (f k) - (z : R3 → JetFiber)) 2 ballMeasure).toReal := by
    intro k
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (y k) z, (hfm k).coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply, hfe k, h2]
  simp_rw [e] at h
  have hfin : ∀ k, eLpNorm (smoothJet (f k) - (z : R3 → JetFiber)) 2 ballMeasure ≠ ⊤ := fun k =>
    ((hfm k).sub (Lp.memLp z)).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal (a := 0) ENNReal.zero_ne_top]
  have := (ENNReal.continuous_ofReal.tendsto 0).comp h
  simp only [ENNReal.toReal_zero]
  refine this.congr (fun k => ?_)
  simp [Function.comp, ENNReal.ofReal_toReal (hfin k)]

/-! ## Reader pairs of `L²` jets -/

theorem jet_of_Lp (z : JetSpace) : jet (fun x => z x 0) (wgJ z) = ⇑z := by
  funext x; ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem eLpNorm_fst_le {a : R3 → ℝ} (b : R3 → R3) {μ : Measure R3}
    (ha : AEStronglyMeasurable a μ) : eLpNorm a 2 μ ≤ eLpNorm (jet a b) 2 μ := by
  refine eLpNorm_mono ha fun x => ?_
  have h := norm_sq_jet a b x
  have : ‖a x‖ ^ 2 ≤ ‖jet a b x‖ ^ 2 := by
    rw [h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖b x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem eLpNorm_snd_le (a : R3 → ℝ) {b : R3 → R3} {μ : Measure R3}
    (hb : AEStronglyMeasurable b μ) : eLpNorm b 2 μ ≤ eLpNorm (jet a b) 2 μ := by
  refine eLpNorm_mono hb fun x => ?_
  have h := norm_sq_jet a b x
  have : ‖b x‖ ^ 2 ≤ ‖jet a b x‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg (a x)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem memLp_fst (z : JetSpace) : MemLp (fun x => z x 0) 2 ballMeasure := by
  have hm : AEStronglyMeasurable (fun x => z x 0) ballMeasure :=
    (EuclideanSpace.proj (0 : Fin 4)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable z)
  show eLpNorm _ 2 ballMeasure < ⊤
  calc eLpNorm (fun x => z x 0) 2 ballMeasure
      ≤ eLpNorm (jet (fun x => z x 0) (wgJ z)) 2 ballMeasure := eLpNorm_fst_le _ hm
    _ = eLpNorm z 2 ballMeasure := by rw [jet_of_Lp]
    _ < ⊤ := Lp.memLp z

theorem memLp_wgJ (z : JetSpace) : MemLp (wgJ z) 2 ballMeasure := by
  let L : JetFiber →ₗ[ℝ] R3 :=
    { toFun := fun v => WithLp.toLp 2 (fun i => v i.succ)
      map_add' := by intro v w; ext i; simp
      map_smul' := by intro a v; ext i; simp }
  have hm : AEStronglyMeasurable (wgJ z) ballMeasure :=
    (LinearMap.toContinuousLinearMap L).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable z)
  show eLpNorm _ 2 ballMeasure < ⊤
  calc eLpNorm (wgJ z) 2 ballMeasure
      ≤ eLpNorm (jet (fun x => z x 0) (wgJ z)) 2 ballMeasure := eLpNorm_snd_le _ hm
    _ = eLpNorm z 2 ballMeasure := by rw [jet_of_Lp]
    _ < ⊤ := Lp.memLp z

end BallA
