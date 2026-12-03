import Closure.ElasticityDNBridge

/-!
# Reader A's Sobolev identifications (run 2026-12-03T2028Z, target O, family O140)

Proofs of the two named facts of `DNBridge.lean` for reader A:
* `frozenH1_IsH1A : FrozenH1_IsH1A`: integration by parts for smooth jets against `φ` with
  `tsupport φ ⊆ Ω`; the weak-derivative identity is an equation between two `L²` inner products
  with fixed vectors, hence closed in the ambient space, hence holds on the closure.
* `frozenSameTrace_IsH10A : FrozenSameTrace_IsH10A`: an `L²×L²`-close test jet is close in reader
  A's `h1DistSq` (the latter is the sum of the squared `L²` distances of the four components).
-/

namespace ClosureElasticity.SobolevA

open MeasureTheory Set OAI.Elasticity ClosureElasticity.DNBridges
open scoped InnerProductSpace

theorem smooth_differentiable'' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Differentiable ℝ f := by
  first
  | exact hf.differentiable (by simp)
  | exact hf.differentiable le_top
  | exact hf.differentiable (by decide)

theorem smooth_continuous_fderiv'' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (fderiv ℝ f) := by
  first
  | exact hf.continuous_fderiv (by simp)
  | exact hf.continuous_fderiv le_top
  | exact hf.continuous_fderiv (by decide)

/-- The `L²` inner product with `c • eᵢ`. -/
theorem inner_toLp_single {Ω : Set X} (f : Lp V 2 (volume.restrict Ω)) (c : X → ℝ) (i : Fin 3)
    (hc : MemLp (fun x => c x • EuclideanSpace.single i (1 : ℝ)) 2 (volume.restrict Ω)) :
    ⟪f, hc.toLp _⟫_ℝ = ∫ x in Ω, f x i * c x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hc.coeFn_toLp] with x hx
  rw [hx, inner_smul_right, EuclideanSpace.inner_single_right]
  simp [mul_comm]

theorem memLp_smul_single {Ω : Set X} {c : X → ℝ} (hc : Continuous c)
    (hcs : HasCompactSupport c) (i : Fin 3) :
    MemLp (fun x => c x • EuclideanSpace.single i (1 : ℝ)) 2 (volume.restrict Ω) := by
  have hcont : Continuous fun x => c x • EuclideanSpace.single i (1 : ℝ) :=
    hc.smul continuous_const
  have hsupp : HasCompactSupport fun x => c x • EuclideanSpace.single i (1 : ℝ) := by
    first
    | exact hcs.smul_right
    | exact HasCompactSupport.smul_right hcs
  exact (hcont.memLp_of_hasCompactSupport hsupp).restrict Ω

/-- Integration by parts for a smooth field against a test function supported in `Ω`. -/
theorem ibp_smooth {Ω : Set X} {f : X → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 3)
    {φ : X → ℝ} (hφ : ReaderA.IsTestFn Ω φ) :
    ∫ x in Ω, f x i * ReaderA.pd φ j x = - ∫ x in Ω, coordDeriv f j x i * φ x := by
  obtain ⟨hφs, hφc, hφt⟩ := hφ
  have hφ0 : ∀ x, x ∉ Ω → φ x = 0 := fun x hx =>
    Function.notMem_support.mp (fun h => hx (hφt (subset_tsupport _ h)))
  have hdφ0 : ∀ x, x ∉ Ω → fderiv ℝ φ x = 0 := fun x hx =>
    Function.notMem_support.mp (fun h => hx (hφt (support_fderiv_subset ℝ h)))
  have hout1 : ∀ x, x ∉ Ω → f x i * ReaderA.pd φ j x = 0 := fun x hx => by
    simp [ReaderA.pd, hdφ0 x hx]
  have hout2 : ∀ x, x ∉ Ω → coordDeriv f j x i * φ x = 0 := fun x hx => by
    simp [hφ0 x hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hout2]
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj i
  let F : X → ℝ := fun x => f x i
  have hFeq : F = P ∘ f := rfl
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := P.contDiff.comp hf
  have hfd := smooth_differentiable'' hf
  have hFd : ∀ x, fderiv ℝ F x (EuclideanSpace.single j 1) = coordDeriv f j x i := by
    intro x
    rw [hFeq, (P.hasFDerivAt.comp x (hfd x).hasFDerivAt).fderiv]
    rfl
  have hcF : Continuous F := hF.continuous
  have hcφ : Continuous φ := hφs.continuous
  have hcdF : Continuous fun x => fderiv ℝ F x (EuclideanSpace.single j 1) :=
    (smooth_continuous_fderiv'' hF).clm_apply continuous_const
  have hcdφ : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
    (smooth_continuous_fderiv'' hφs).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := F) (g := φ) (v := EuclideanSpace.single j 1)
    ((hcdF.mul hcφ).integrable_of_hasCompactSupport hφc.mul_left)
    ((hcF.mul hcdφ).integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
    ((hcF.mul hcφ).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => (smooth_differentiable'' hF) x) (fun x _ => (smooth_differentiable'' hφs) x)
  simp only [hFd] at h
  exact h

/-- Smooth jets satisfy the weak-derivative identity. -/
theorem weak_of_smoothJet {Ω : Set X} {a : Ambient Ω} (ha : a ∈ SmoothJets Ω) (i j : Fin 3)
    {φ : X → ℝ} (hφ : ReaderA.IsTestFn Ω φ) :
    ∫ x in Ω, a.1 x i * ReaderA.pd φ j x = - ∫ x in Ω, a.2 j x i * φ x := by
  obtain ⟨f, hf, hd, hfs, h1, h2⟩ := ha
  have e1 : ∫ x in Ω, a.1 x i * ReaderA.pd φ j x = ∫ x in Ω, f x i * ReaderA.pd φ j x := by
    refine integral_congr_ae ?_
    rw [h1]
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have e2 : ∫ x in Ω, a.2 j x i * φ x = ∫ x in Ω, coordDeriv f j x i * φ x := by
    refine integral_congr_ae ?_
    rw [h2]
    filter_upwards [(hd j).coeFn_toLp] with x hx
    rw [hx]
  rw [e1, e2]
  exact ibp_smooth hfs i j hφ

/-- The weak-derivative identity passes to the closure of the smooth jets. -/
theorem weak_of_mem_closure {Ω : Set X} {a : Ambient Ω} (ha : a ∈ closure (SmoothJets Ω))
    (i j : Fin 3) {φ : X → ℝ} (hφ : ReaderA.IsTestFn Ω φ) :
    ∫ x in Ω, a.1 x i * ReaderA.pd φ j x = - ∫ x in Ω, a.2 j x i * φ x := by
  have hcφ : Continuous φ := hφ.1.continuous
  have hcdφ : Continuous fun x => ReaderA.pd φ j x :=
    (smooth_continuous_fderiv'' hφ.1).clm_apply continuous_const
  have hm1 := memLp_smul_single (Ω := Ω) hcdφ (hφ.2.1.fderiv_apply (𝕜 := ℝ) _) i
  have hm2 := memLp_smul_single (Ω := Ω) hcφ hφ.2.1 i
  have key : ∀ b : Ambient Ω, (∫ x in Ω, b.1 x i * ReaderA.pd φ j x =
      - ∫ x in Ω, b.2 j x i * φ x) ↔
      ⟪b.1, hm1.toLp _⟫_ℝ = - ⟪b.2 j, hm2.toLp _⟫_ℝ := by
    intro b
    rw [inner_toLp_single, inner_toLp_single]
  have hclosed : IsClosed {b : Ambient Ω | ⟪b.1, hm1.toLp _⟫_ℝ = - ⟪b.2 j, hm2.toLp _⟫_ℝ} :=
    isClosed_eq (continuous_fst.inner continuous_const)
      ((((continuous_apply j).comp continuous_snd).inner continuous_const).neg)
  have hsub : SmoothJets Ω ⊆
      {b : Ambient Ω | ⟪b.1, hm1.toLp _⟫_ℝ = - ⟪b.2 j, hm2.toLp _⟫_ℝ} :=
    fun b hb => (key b).1 (weak_of_smoothJet hb i j hφ)
  exact (key a).2 (closure_minimal hsub hclosed ha)

theorem memLp_comp_proj {Ω : Set X} (f : Lp V 2 (volume.restrict Ω)) (i : Fin 3) :
    MemLp (fun x => f x i) 2 (volume.restrict Ω) :=
  (EuclideanSpace.proj i : V →L[ℝ] ℝ).comp_memLp f

/-- **A1.** Every frozen `H1` element is a reader-A `H¹` pair. -/
theorem frozenH1_IsH1A : FrozenH1_IsH1A := by
  intro Ω _ h
  exact ⟨fun i => memLp_comp_proj h.val.1 i, fun i j => memLp_comp_proj (h.val.2 j) i,
    fun i j φ hφ => weak_of_mem_closure h.2 i j hφ⟩

/-! ## A2: frozen zero trace ⇒ reader A's `H¹₀` -/

theorem L2_norm_sq_eq_integral {Ω : Set X} (f : Lp V 2 (volume.restrict Ω)) :
    ‖f‖ ^ 2 = ∫ x in Ω, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem integrable_norm_sq {Ω : Set X} (f : Lp V 2 (volume.restrict Ω)) :
    Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict Ω) :=
  (L2.integrable_inner (𝕜 := ℝ) f f).congr
    (ae_of_all _ fun x => real_inner_self_eq_norm_sq (f x))

theorem testJets_subset_smoothJets (Ω : Set X) : TestJets Ω ⊆ SmoothJets Ω :=
  fun _ ⟨f, hf, hd, hs, _, _, h1, h2⟩ => ⟨f, hf, hd, hs, h1, h2⟩

theorem frozenSameTrace_IsH10A : FrozenSameTrace_IsH10A := by
  intro Ω _ u v huv
  have ha : u.val - v.val ∈ closure (TestJets Ω) := huv
  have haS : u.val - v.val ∈ closure (SmoothJets Ω) :=
    closure_mono (testJets_subset_smoothJets Ω) ha
  -- a.e. identifications of the coordinates of the difference
  have e1 : ((u.val - v.val).1 : X → V) =ᵐ[volume.restrict Ω] fun x => u.val.1 x - v.val.1 x :=
    Lp.coeFn_sub u.val.1 v.val.1
  have e2 : ∀ j, ((u.val - v.val).2 j : X → V) =ᵐ[volume.restrict Ω]
      fun x => u.val.2 j x - v.val.2 j x := fun j => Lp.coeFn_sub (u.val.2 j) (v.val.2 j)
  have e2' : ∀ᵐ x ∂(volume.restrict Ω), ∀ j,
      ((u.val - v.val).2 j : X → V) x = u.val.2 j x - v.val.2 j x := ae_all_iff.2 e2
  refine ⟨⟨fun i => ?_, fun i j => ?_, fun i j φ hφ => ?_⟩, fun ε hε => ?_⟩
  · have e : (fun x => (funA u - funA v) x i) = fun x => u.val.1 x i - v.val.1 x i := by
      funext x; simp [funA]
    rw [e]; exact (memLp_comp_proj u.val.1 i).sub (memLp_comp_proj v.val.1 i)
  · have e : (fun x => (derA u - derA v) x i j) = fun x => u.val.2 j x i - v.val.2 j x i := by
      funext x; simp [derA]
    rw [e]; exact (memLp_comp_proj (u.val.2 j) i).sub (memLp_comp_proj (v.val.2 j) i)
  · have hw := weak_of_mem_closure haS i j hφ
    have l1 : ∫ x in Ω, (funA u - funA v) x i * ReaderA.pd φ j x =
        ∫ x in Ω, (u.val - v.val).1 x i * ReaderA.pd φ j x := by
      refine integral_congr_ae ?_
      filter_upwards [e1] with x hx
      rw [hx]; simp [funA]
    have l2 : ∫ x in Ω, (derA u - derA v) x i j * φ x =
        ∫ x in Ω, (u.val - v.val).2 j x i * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [e2 j] with x hx
      rw [hx]; simp [derA]
    rw [l1, l2]; exact hw
  · -- approximation
    obtain ⟨r, -, h0r, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hr : 0 < r := ENNReal.ofReal_pos.1 h0r
    set δ : ℝ := min 1 (r / 8) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by linarith)
    have hδsq : 4 * δ ^ 2 < r := by
      have h1 : δ ≤ 1 := min_le_left _ _
      have h2 : δ ≤ r / 8 := min_le_right _ _
      nlinarith
    obtain ⟨t, ht, hdist⟩ := Metric.mem_closure_iff.1 ha δ hδ0
    obtain ⟨ψ, hψ1, hψd, hψs, hψc, hψt, ht1, ht2⟩ := ht
    refine ⟨ψ, ⟨hψs, hψc, hψt⟩, ?_⟩
    set d : Ambient Ω := (u.val - v.val) - t with hd
    have hdn : ‖d‖ < δ := by rw [hd, ← dist_eq_norm]; exact hdist
    have hd1 : ‖d.1‖ < δ := lt_of_le_of_lt (norm_fst_le d) hdn
    have hd2 : ∀ j, ‖d.2 j‖ < δ := fun j =>
      lt_of_le_of_lt ((norm_le_pi_norm d.2 j).trans (norm_snd_le d)) hdn
    let G : X → ℝ := fun x => ‖d.1 x‖ ^ 2 + ∑ j, ‖d.2 j x‖ ^ 2
    have hGint : Integrable G (volume.restrict Ω) :=
      (integrable_norm_sq d.1).add (integrable_finset_sum _ fun j _ => integrable_norm_sq (d.2 j))
    have hGnn : 0 ≤ᵐ[volume.restrict Ω] G :=
      ae_of_all _ fun x => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hGval : ∫ x in Ω, G x = ‖d.1‖ ^ 2 + ∑ j, ‖d.2 j‖ ^ 2 := by
      rw [integral_add (integrable_norm_sq d.1)
        (integrable_finset_sum _ fun j _ => integrable_norm_sq (d.2 j)),
        integral_finset_sum _ fun j _ => integrable_norm_sq (d.2 j), L2_norm_sq_eq_integral]
      congr 1
      exact Finset.sum_congr rfl fun j _ => (L2_norm_sq_eq_integral (d.2 j)).symm
    have hGlt : ∫ x in Ω, G x < r := by
      rw [hGval]
      have s1 : ‖d.1‖ ^ 2 < δ ^ 2 := by
        have := norm_nonneg d.1; nlinarith [hd1]
      have s2 : ∀ j, ‖d.2 j‖ ^ 2 < δ ^ 2 := fun j => by
        have := norm_nonneg (d.2 j); nlinarith [hd2 j]
      have s3 : ∑ j, ‖d.2 j‖ ^ 2 ≤ 3 * δ ^ 2 := by
        simp only [Fin.sum_univ_three]
        linarith [s2 0, s2 1, s2 2]
      linarith
    -- the integrand of `h1DistSq` is `G` a.e.
    have f1 : (d.1 : X → V) =ᵐ[volume.restrict Ω]
        fun x => ((u.val - v.val).1 : X → V) x - (t.1 : X → V) x := Lp.coeFn_sub _ _
    have f2 : ∀ᵐ x ∂(volume.restrict Ω), ∀ j,
        (d.2 j : X → V) x = ((u.val - v.val).2 j : X → V) x - (t.2 j : X → V) x :=
      ae_all_iff.2 fun j => Lp.coeFn_sub _ _
    have f3 : (t.1 : X → V) =ᵐ[volume.restrict Ω] ψ := by rw [ht1]; exact hψ1.coeFn_toLp
    have f4 : ∀ᵐ x ∂(volume.restrict Ω), ∀ j, (t.2 j : X → V) x = coordDeriv ψ j x :=
      ae_all_iff.2 fun j => by rw [ht2]; exact (hψd j).coeFn_toLp
    have hpt : (fun x => ENNReal.ofReal (‖(funA u - funA v) x - ψ x‖ ^ 2 +
        ∑ i, ∑ j, ((derA u - derA v) x i j - ReaderA.jac ψ x i j) ^ 2)) =ᵐ[volume.restrict Ω]
        fun x => ENNReal.ofReal (G x) := by
      filter_upwards [e1, e2', f1, f2, f3, f4] with x h1 h2 h3 h4 h5 h6
      congr 1
      have q1 : (d.1 : X → V) x = (funA u - funA v) x - ψ x := by
        rw [h3, h1, h5]; simp [funA]
      have q2 : ∀ j i, (d.2 j : X → V) x i = (derA u - derA v) x i j - ReaderA.jac ψ x i j := by
        intro j i
        rw [h4 j, h2 j, h6 j]
        simp [derA, ReaderA.jac, coordDeriv, coordVector]
      simp only [G, q1, EuclideanSpace.real_norm_sq_eq, q2]
      rw [Finset.sum_comm]
    unfold ReaderA.h1DistSq
    rw [lintegral_congr_ae hpt, ← ofReal_integral_eq_lintegral_ofReal hGint hGnn]
    exact lt_trans (ENNReal.ofReal_lt_ofReal_iff hr |>.2 hGlt) hrε

end ClosureElasticity.SobolevA

open ClosureElasticity ClosureElasticity.SobolevA in
/-- Reader A's main theorem, modulo only the frozen Dirichlet solvability. -/
theorem readingA_main_of_dirichlet (hS : DirichletSolvable) :
    type_of% @ReaderA.reading_thm_main :=
  readingA_main_of_facts hS frozenH1_IsH1A frozenSameTrace_IsH10A

open ClosureElasticity ClosureElasticity.SobolevA in
/-- Reader A's abstract, modulo only the frozen Dirichlet solvability. -/
theorem readingA_abstract_of_dirichlet (hS : DirichletSolvable) :
    type_of% @ReaderA.reading_abstract :=
  readingA_abstract_of_facts hS frozenH1_IsH1A frozenSameTrace_IsH10A

#print axioms ClosureElasticity.SobolevA.frozenH1_IsH1A
#print axioms ClosureElasticity.SobolevA.frozenSameTrace_IsH10A
#print axioms readingA_main_of_dirichlet
#print axioms readingA_abstract_of_dirichlet
