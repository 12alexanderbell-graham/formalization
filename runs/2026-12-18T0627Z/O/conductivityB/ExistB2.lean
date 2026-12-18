import Closure.ConductivityExistB

/-!
# O125: existence for the weak Dirichlet problem and `GoodOn` from `SameDtoN` (run 2026-12-18T0627Z)

General tool; see `ExistB.lean` for the plan. `exists_solution` and `goodOn_of_sameDtoN`.
-/

namespace ExistB

open ReaderA GlueA MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

variable {Ω : Set (E 3)} {c C : ℝ} {γ : E 3 → ℝ}

/-- The energy form as a continuous bilinear map on `L²(Ω; ℝ³)`. -/
noncomputable def enCLM (hc : 0 < c) (hcC : c ≤ C) (hγ : IsConductivity Ω c C γ) :
    V Ω →L[ℝ] V Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (en γ) (en_add_left hγ) (fun a f g => en_smul_left a f g)
      (en_add_right hγ) (fun a f g => en_smul_right a f g))
    C (en_bound hc hcC hγ)

theorem enCLM_apply (hc : 0 < c) (hcC : c ≤ C) (hγ : IsConductivity Ω c C γ) (f g : V Ω) :
    enCLM hc hcC hγ f g = en γ f g := rfl

theorem norm_sq_V (f : V Ω) : ‖f‖ ^ 2 = ∫ x in Ω, ‖(f : E 3 → E 3) x‖ ^ 2 := by
  rw [Lp.norm_def, toReal_eLpNorm_sq (Lp.memLp f)]

theorem en_coercive (hc : 0 < c) (hγ : IsConductivity Ω c C γ) (f : V Ω) :
    c * ‖f‖ ^ 2 ≤ en γ f f := by
  rw [norm_sq_V, ← integral_const_mul]
  unfold en
  have hf := Lp.memLp f
  have i1 : Integrable (fun x => ‖(f : E 3 → E 3) x‖ ^ 2) (volume.restrict Ω) := by
    refine (integrable_inner_of_memLp hf hf).congr (Eventually.of_forall fun x => ?_)
    exact real_inner_self_eq_norm_sq _
  refine integral_mono_ae (i1.const_mul c) (integrable_energy hγ hf hf) ?_
  filter_upwards [hγ.2] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)

theorem test_sub {U : Set (E 3)} {f g : E 3 → ℝ} (hf : IsTestFn U f) (hg : IsTestFn U g) :
    IsTestFn U (f - g) := by
  rw [sub_eq_add_neg]; exact test_add hf (test_neg hg)

theorem gradient_sub_test {U : Set (E 3)} {f g : E 3 → ℝ} (hf : IsTestFn U f)
    (hg : IsTestFn U g) : gradient (f - g) = gradient f - gradient g := by
  rw [sub_eq_add_neg, gradient_add_test hf (test_neg hg), gradient_neg_fn, sub_eq_add_neg]

/-- The `L²` class of the gradient of an `H¹₀` pair lies in the closure of the test gradients. -/
theorem mem_gradK {ψ : E 3 → ℝ} {Gψ : E 3 → E 3} (h : IsH10 Ω ψ Gψ) :
    h.1.2.1.toLp Gψ ∈ gradK Ω := by
  obtain ⟨_, φ, hφ, _, h2⟩ := id h
  have hm : ∀ k, MemLp (gradient (φ k)) 2 (volume.restrict Ω) := fun k =>
    memLp_gradient_test (hφ k) _
  have ht : Tendsto (fun k => (hm k).toLp (gradient (φ k))) atTop (𝓝 (h.1.2.1.toLp Gψ)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ h.1.2.1).2 h2
  have hmem : ∀ k, (hm k).toLp (gradient (φ k)) ∈ gradSub Ω := fun k =>
    ⟨φ k, hφ k, (hm k).coeFn_toLp⟩
  show _ ∈ ((gradSub Ω).topologicalClosure : Set (V Ω))
  rw [Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto ht (Eventually.of_forall hmem)

/-- **Existence** for the weak Dirichlet problem `div(γ(G + ∇w)) = 0`, `w ∈ H¹₀(Ω)`, on bounded `Ω`. -/
theorem exists_solution (hc : 0 < c) (hcC : c ≤ C) (hγ : IsConductivity Ω c C γ) {R : ℝ}
    (hR0 : 0 ≤ R) (hΩR : Ω ⊆ Metric.closedBall 0 R) {G : E 3 → E 3}
    (hG : MemLp G 2 (volume.restrict Ω)) :
    ∃ w : E 3 → ℝ, ∃ Gw : E 3 → E 3, IsH10 Ω w Gw ∧
      ∀ φ : E 3 → ℝ, ∀ Gφ : E 3 → E 3, IsH10 Ω φ Gφ → energy Ω γ (fun x => G x + Gw x) Gφ = 0 := by
  set μ := volume.restrict Ω with hμ
  let a := enCLM hc hcC hγ
  let g0 : V Ω := hG.toLp G
  obtain ⟨A, hAK, hA⟩ := laxMilgram_subspace (gradK Ω) (gradK_closed Ω) a c hc
    (fun f _ => en_coercive hc hγ f) (-(a g0))
  have hAc : A ∈ closure (gradSub Ω : Set (V Ω)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hAK
  obtain ⟨s, hsT, hsA⟩ := mem_closure_iff_seq_limit.1 hAc
  choose φ hφ hsφ using hsT
  have hgrad : Tendsto (fun k => eLpNorm (gradient (φ k) - ⇑A) 2 μ) atTop (𝓝 0) := by
    have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' s A).1 hsA
    refine this.congr' (Eventually.of_forall fun k => eLpNorm_congr_ae ?_)
    filter_upwards [hsφ k] with x hx
    simp [hx]
  -- the functions
  have hm : ∀ k, MemLp (φ k) 2 μ := fun k => memLp_test (hφ k) _
  let u : ℕ → Lp ℝ 2 μ := fun k => (hm k).toLp (φ k)
  have hdist : ∀ k l, dist (u k) (u l) ≤ 2 * R * dist (s k) (s l) := by
    intro k l
    rw [Lp.dist_def, Lp.dist_def]
    have e1 : eLpNorm (⇑(u k) - ⇑(u l)) 2 μ = eLpNorm (φ k - φ l) 2 μ := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hm k).coeFn_toLp, (hm l).coeFn_toLp] with x h1 h2
      simp [u, h1, h2]
    have e2 : eLpNorm (⇑(s k) - ⇑(s l)) 2 μ = eLpNorm (gradient (φ k - φ l)) 2 μ := by
      rw [gradient_sub_test (hφ k) (hφ l)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hsφ k, hsφ l] with x h1 h2
      simp [h1, h2]
    rw [e1, e2]
    exact poincare_eLpNorm hR0 hΩR (test_sub (hφ k) (hφ l))
  have hu : CauchySeq u := by
    have hs : CauchySeq s := hsA.cauchySeq
    rw [Metric.cauchySeq_iff] at hs ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hs (ε / (2 * R + 1)) (by positivity)
    refine ⟨N, fun m hm' n hn => ?_⟩
    have h1 := hN m hm' n hn
    have h2 := hdist m n
    have h3 : 2 * R * dist (s m) (s n) ≤ (2 * R + 1) * dist (s m) (s n) :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    have h4 : (2 * R + 1) * dist (s m) (s n) < (2 * R + 1) * (ε / (2 * R + 1)) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h4
    linarith
  obtain ⟨w', hw'⟩ := cauchySeq_tendsto_of_complete hu
  have hfun : Tendsto (fun k => eLpNorm (φ k - ⇑w') 2 μ) atTop (𝓝 0) := by
    have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u w').1 hw'
    refine this.congr' (Eventually.of_forall fun k => eLpNorm_congr_ae ?_)
    filter_upwards [(hm k).coeFn_toLp] with x hx
    simp [u, hx]
  have hH10 : IsH10 Ω (⇑w') (⇑A) :=
    ⟨⟨Lp.memLp w', Lp.memLp A, isWeakGrad_of_tendsto (Lp.memLp w') (Lp.memLp A) hφ hfun hgrad⟩,
      φ, hφ, hfun, hgrad⟩
  refine ⟨⇑w', ⇑A, hH10, fun ψ Gψ hψ => ?_⟩
  have hK := mem_gradK hψ
  have h1 := hA _ hK
  rw [ContinuousLinearMap.neg_apply] at h1
  have h2 : en γ (g0 + A) (hψ.1.2.1.toLp Gψ) = 0 := by
    rw [en_add_left hγ, ← enCLM_apply hc hcC hγ, ← enCLM_apply hc hcC hγ]
    show a g0 _ + a A _ = 0
    rw [h1]; ring
  unfold en at h2
  rw [← h2]
  unfold energy
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add g0 A, hG.coeFn_toLp, hψ.1.2.1.coeFn_toLp] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

/-- On a bounded `B`, `SameDtoN B γ γ'` gives `GoodOn B γ γ'`: the `γ'` partner exists. -/
theorem goodOn_of_sameDtoN {B : Set (E 3)} {R : ℝ} (hR0 : 0 ≤ R)
    (hBR : B ⊆ Metric.closedBall 0 R) (hc : 0 < c) (hcC : c ≤ C) {γ' : E 3 → ℝ}
    (hγ' : IsConductivity B c C γ') (hS : SameDtoN B γ γ') : GoodOn B γ γ' := by
  intro u G hs
  obtain ⟨w, Gw, hw, hE⟩ := exists_solution hc hcC hγ' hR0 hBR hs.1.2.1
  refine ⟨fun x => u x + w x, fun x => G x + Gw x,
    isH10_congr hw (by ext x; simp) (by ext x; simp), fun v Gv hv => ?_⟩
  have hs' : IsWeakSolution B γ' (fun x => u x + w x) (fun x => G x + Gw x) :=
    ⟨isH1_add hs.1 hw.1, hE⟩
  exact hS u G _ _ hs hs'
    (isH10_congr (isH10_neg hw) (by ext x; simp) (by ext x; simp)) v Gv hv

/-- `GoodOn B γ γ` always (the partner is the solution itself). -/
theorem goodOn_self {B : Set (E 3)} : GoodOn B γ γ := by
  intro u G _
  refine ⟨u, G, isH10_congr (isH10_zero B) (by ext x; simp) (by ext x; simp), fun _ _ _ => rfl⟩

/-- `SameDtoN` is symmetric. -/
theorem sameDtoN_symm {B : Set (E 3)} {γ' : E 3 → ℝ} (h : SameDtoN B γ γ') : SameDtoN B γ' γ := by
  intro u₀ G₀ u₁ G₁ hs₀ hs₁ hd v Gv hv
  exact (h u₁ G₁ u₀ G₀ hs₁ hs₀
    (isH10_congr (isH10_neg hd) (by ext x; simp) (by ext x; simp)) v Gv hv).symm

end ExistB
