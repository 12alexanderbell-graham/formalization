import Closure.ConductivityBallA

/-!
# O125, reader A: `GoodOn Ω₃ γa γb` from the frozen operator (run 2026-12-17T1827Z)
-/

namespace GlueA

open ReaderA MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- An `L²` limit of test functions (with gradients) satisfies the weak-gradient identity. -/
theorem isWeakGrad_of_tendsto {U : Set (E n)} {w : E n → ℝ} {Gw : E n → E n}
    (hw : MemLp w 2 (volume.restrict U)) (hGw : MemLp Gw 2 (volume.restrict U))
    {φ : ℕ → E n → ℝ} (hφ : ∀ k, IsTestFn U (φ k))
    (h1 : Tendsto (fun k => eLpNorm (φ k - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun k => eLpNorm (gradient (φ k) - Gw) 2 (volume.restrict U)) atTop (𝓝 0)) :
    IsWeakGrad U w Gw := by
  intro ψ hψ v
  have hL : Tendsto (fun k => ∫ x in U, φ k x * fderiv ℝ ψ x v) atTop
      (𝓝 (∫ x in U, w x * fderiv ℝ ψ x v)) :=
    tendsto_integral_mul (fun k => memLp_test (hφ k) _) hw (memLp_fderiv_test hψ v _) h1
  have hR : Tendsto (fun k => ∫ x in U, inner ℝ (gradient (φ k) x) v * ψ x) atTop
      (𝓝 (∫ x in U, inner ℝ (Gw x) v * ψ x)) := by
    refine tendsto_integral_mul (fun k => (memLp_gradient_test (hφ k) _).inner_const v)
      (hGw.inner_const v) (memLp_test hψ _) ?_
    have hle : ∀ k, eLpNorm ((fun x => inner ℝ (gradient (φ k) x) v) -
        fun x => inner ℝ (Gw x) v) 2 (volume.restrict U) ≤
        ‖v‖₊ • eLpNorm (gradient (φ k) - Gw) 2 (volume.restrict U) := by
      intro k
      have e : ((fun x => inner ℝ (gradient (φ k) x) v) - fun x => inner ℝ (Gw x) v) =
          fun x => inner ℝ ((gradient (φ k) - Gw) x) v := by
        ext x; simp [inner_sub_left]
      rw [e]
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        ((((memLp_gradient_test (hφ k) _).sub hGw).inner_const v).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_) 2
      rw [← NNReal.coe_le_coe]
      push_cast
      have := norm_inner_le_norm (𝕜 := ℝ) ((gradient (φ k) - Gw) x) v
      linarith [mul_comm ‖v‖ ‖(gradient (φ k) - Gw) x‖]
    have h0 : Tendsto (fun k => ‖v‖₊ • eLpNorm (gradient (φ k) - Gw) 2
        (volume.restrict U)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top) (a := (‖v‖₊ : ℝ≥0∞))
      simpa [ENNReal.smul_def] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) hle
  have hk : ∀ k, ∫ x in U, φ k x * fderiv ℝ ψ x v =
      -∫ x in U, inner ℝ (gradient (φ k) x) v * ψ x := fun k => ibp_test (hφ k) hψ v
  simp_rw [hk] at hL
  exact tendsto_nhds_unique hL hR.neg

end GlueA

namespace BallA

open MeasureTheory Filter Topology Set
open OAI.ScalarConductivity ConductivityClosure GlueA
open scoped ENNReal

theorem wg_coord {v : R3 → ℝ} {Gv : R3 → R3} (hv : ReaderA.IsH1 ReaderA.Ω₃ v Gv) :
    ∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, v x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, Gv x j * ψ x := by
  intro ψ hψ j
  have := hv.2.2 ψ hψ (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_right, one_mul, map_one, RCLike.conj_to_real] at this
  exact this

/-- **Local partner on the ball.** -/
theorem goodOn_ball {γa γb : R3 → ℝ} {Λ : DNOperator} (ha : IsDirichletToNeumann γa Λ)
    (hb : IsDirichletToNeumann γb Λ) (hma : Measurable γa) {C : ℝ}
    (hCa : ∀ᵐ x ∂ballMeasure, |γa x| ≤ C) : GoodOn ReaderA.Ω₃ γa γb := by
  intro u G hs
  have hu : MemLp u 2 ballMeasure := hs.1.1
  have hG : MemLp G 2 ballMeasure := hs.1.2.1
  have m := memLp_jet hu hG
  let U : H1 := ⟨m.toLp _, ConductivityDensity.densityBridge _ _ m hu hG (wg_coord hs.1)⟩
  have hU : Harmonic γa U := by
    refine harmonic_of_tests hma hCa U (fun f hf => ?_)
    have h0 := hs.2 f (gradient f) (readerA_isH10_test hf)
    unfold ReaderA.energy at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [wgJ_toLp m] with x hx
    show γa x * inner ℝ (wgJ (m.toLp _) x) (gradient f x) = _
    rw [hx]
  obtain ⟨u₀', -, -, huniq, hΛ₀⟩ := ha (trace U)
  obtain ⟨u₁, htr, -, -, hΛ₁⟩ := hb (trace U)
  have e0 : U = u₀' := huniq U rfl hU
  have hen : ∀ V : H1, energy γa U V = energy γb u₁ V := by
    intro V; rw [← hΛ₁, hΛ₀, e0]
  refine ⟨fun x => (u₁ : JetSpace) x 0, wgJ (u₁ : JetSpace), ?_, ?_⟩
  · have hd : ((u₁ - U : H1) : JetSpace) ∈ zeroTraceAmbient := by
      have : u₁ - U ∈ H10 := by
        have h := htr
        unfold trace at h
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
        exact h
      exact this
    obtain ⟨φ, hφ, hlim⟩ := zeroTrace_seq hd
    set a : R3 → ℝ := (fun x => (u₁ : JetSpace) x 0) - u with ha_def
    set b : R3 → R3 := wgJ (u₁ : JetSpace) - G with hb_def
    have ha' : MemLp a 2 ballMeasure := (memLp_fst _).sub hu
    have hb' : MemLp b 2 ballMeasure := (memLp_wgJ _).sub hG
    have hjet : ∀ k, jet (φ k - a) (gradient (φ k) - b) =ᵐ[ballMeasure]
        smoothJet (φ k) - (((u₁ - U : H1) : JetSpace) : R3 → JetFiber) := by
      intro k
      have hc : ((u₁ - U : H1) : JetSpace) = (u₁ : JetSpace) - (U : JetSpace) := rfl
      rw [hc]
      filter_upwards [Lp.coeFn_sub (u₁ : JetSpace) (U : JetSpace), m.coeFn_toLp] with x h1 h2
      have hU' : (U : JetSpace) x = jet u G x := h2
      rw [Pi.sub_apply, h1, Pi.sub_apply, hU', jet_sub, ha_def, hb_def, jet_sub, jet_of_Lp,
        smoothJet_eq_jet]
      simp
    have hj : ∀ k, eLpNorm (jet (φ k - a) (gradient (φ k) - b)) 2 ballMeasure =
        eLpNorm (smoothJet (φ k) - (((u₁ - U : H1) : JetSpace) : R3 → JetFiber)) 2 ballMeasure :=
      fun k => eLpNorm_congr_ae (hjet k)
    have h1 : Tendsto (fun k => eLpNorm (φ k - a) 2 ballMeasure) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
        (fun k => ?_)
      rw [← hj k]
      exact eLpNorm_fst_le _ ((memLp_test (hφ k) _).sub ha').aestronglyMeasurable
    have h2 : Tendsto (fun k => eLpNorm (gradient (φ k) - b) 2 ballMeasure) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
        (fun k => ?_)
      rw [← hj k]
      exact eLpNorm_snd_le _ ((memLp_gradient_test (hφ k) _).sub hb').aestronglyMeasurable
    exact ⟨⟨ha', hb', isWeakGrad_of_tendsto ha' hb' hφ h1 h2⟩, φ, hφ, h1, h2⟩
  · intro v Gv hv
    have mv := memLp_jet hv.1 hv.2.1
    let V : H1 := ⟨mv.toLp _, ConductivityDensity.densityBridge _ _ mv hv.1 hv.2.1 (wg_coord hv)⟩
    have e1 : ReaderA.energy ReaderA.Ω₃ γa G Gv = energy γa U V := by
      refine integral_congr_ae ?_
      filter_upwards [wgJ_toLp m, wgJ_toLp mv] with x hx hxv
      show _ = γa x * inner ℝ (wgJ (m.toLp _) x) (wgJ (mv.toLp _) x)
      rw [hx]; congr 2; exact hxv.symm
    have e2 : ReaderA.energy ReaderA.Ω₃ γb (wgJ (u₁ : JetSpace)) Gv = energy γb u₁ V := by
      refine integral_congr_ae ?_
      filter_upwards [wgJ_toLp mv] with x hxv
      show _ = γb x * inner ℝ (wgJ (u₁ : JetSpace) x) (wgJ (mv.toLp _) x)
      congr 2; exact hxv.symm
    rw [e1, e2, hen]

end BallA
