import Closure.ElasticityDirichlet

/-!
# Poincaré's inequality on the frozen zero-trace space (run 2026-12-03T2028Z, target O, O140)

`zeroTracePoincare : ZeroTracePoincare`. For a smooth compactly supported `g` vanishing outside
`{|x₀| ≤ R}`: `∫ g² = -∫ x₀ ∂₀(g²) = -2 ∫ x₀ g ∂₀g ≤ ½ ∫ g² + 2R² ∫ (∂₀g)²` (one integration by
parts against the coordinate `x₀`, then `2ab ≤ a²/2 + 2b²`), so `∫ g² ≤ 4R² ∫ (∂₀g)²`. Summed over
the coordinates of a test field and passed to the closure of the test jets.
-/

namespace ClosureElasticity.Poincare

open MeasureTheory Set Filter Topology OAI.Elasticity ClosureElasticity.DNBridges
  ClosureElasticity.SobolevA ClosureElasticity.Dirichlet

/-- The scalar Poincaré inequality for smooth compactly supported functions. -/
theorem poincare_scalar {g : X → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    {R : ℝ} (hR : ∀ x, g x ≠ 0 → |x 0| ≤ R) :
    ∫ x, g x * g x ≤ 4 * R ^ 2 * ∫ x, D 0 g x * D 0 g x := by
  have hgd := smooth_differentiable'' hg
  have hk : ContDiff ℝ (⊤ : ℕ∞) (g * g) := hg.mul hg
  have hkc : HasCompactSupport (g * g) := hgc.mul_left
  have hP : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj 0 : X →L[ℝ] ℝ) :=
    (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff
  have hDP : ∀ x, D 0 (⇑(EuclideanSpace.proj 0 : X →L[ℝ] ℝ)) x = 1 := fun x => by
    show fderiv ℝ (⇑(EuclideanSpace.proj 0 : X →L[ℝ] ℝ)) x (EuclideanSpace.single 0 1) = 1
    rw [ContinuousLinearMap.fderiv]
    simp
  have hDk : ∀ x, D 0 (g * g) x = 2 * (g x * D 0 g x) := fun x => by
    show fderiv ℝ (g * g) x (EuclideanSpace.single 0 1) =
      2 * (g x * fderiv ℝ g x (EuclideanSpace.single 0 1))
    rw [((hgd x).hasFDerivAt.mul (hgd x).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hibp := ibp_D hk hP hkc 0
  have hcg := hg.continuous
  have hcD := (contDiff_D hg 0).continuous
  have hsD := hasCompactSupport_D hgc 0
  have i1 : Integrable fun x => g x * g x :=
    (hcg.mul hcg).integrable_of_hasCompactSupport hgc.mul_left
  have i2 : Integrable fun x => D 0 g x * D 0 g x :=
    (hcD.mul hcD).integrable_of_hasCompactSupport hsD.mul_left
  have i3 : Integrable fun x =>
      -((EuclideanSpace.proj 0 : X →L[ℝ] ℝ) x * D 0 (g * g) x) :=
    (((EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous.mul
      (contDiff_D hk 0).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_D hkc 0).mul_left).neg
  have e1 : ∫ x, g x * g x =
      ∫ x, -((EuclideanSpace.proj 0 : X →L[ℝ] ℝ) x * D 0 (g * g) x) := by
    rw [integral_neg, hibp, neg_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show g x * g x = D 0 (⇑(EuclideanSpace.proj 0 : X →L[ℝ] ℝ)) x * (g * g) x
    rw [hDP x, one_mul]
    rfl
  have hpt : ∀ x, -((EuclideanSpace.proj 0 : X →L[ℝ] ℝ) x * D 0 (g * g) x) ≤
      (1 / 2) * (g x * g x) + 2 * R ^ 2 * (D 0 g x * D 0 g x) := by
    intro x
    rw [hDk]
    set p := (EuclideanSpace.proj 0 : X →L[ℝ] ℝ) x
    set a := g x
    set b := D 0 g x
    have hR0 : 0 ≤ 2 * R ^ 2 * (b * b) := mul_nonneg (by positivity) (mul_self_nonneg b)
    by_cases hx : a = 0
    · rw [hx]; nlinarith
    · have hb : |p| ≤ R := hR x hx
      have hb2 : p ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
      have h1 : 0 ≤ (a + 2 * p * b) ^ 2 := sq_nonneg _
      have h2 : p ^ 2 * (b * b) ≤ R ^ 2 * (b * b) :=
        mul_le_mul_of_nonneg_right hb2 (mul_self_nonneg b)
      nlinarith
  have i12 : Integrable fun x => 1 / 2 * (g x * g x) + 2 * R ^ 2 * (D 0 g x * D 0 g x) :=
    (i1.const_mul (1 / 2)).add (i2.const_mul (2 * R ^ 2))
  have hmono := integral_mono i3 i12 hpt
  rw [integral_add (i1.const_mul (1 / 2)) (i2.const_mul (2 * R ^ 2)), integral_const_mul,
    integral_const_mul, ← e1] at hmono
  linarith

theorem abs_coord_le_norm (x : X) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have h : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have := sq_le_sq.1 h
  rwa [abs_norm] at this

/-- Poincaré on test jets, constant `4R²`. -/
theorem poincare_testJet {Ω : Set X} {R : ℝ} (hΩR : Ω ⊆ Metric.closedBall 0 R) {a : Ambient Ω}
    (ha : a ∈ TestJets Ω) : ‖a.1‖ ^ 2 ≤ 4 * R ^ 2 * ∑ j, ‖a.2 j‖ ^ 2 := by
  obtain ⟨f, hf, hd, hfs, hfc, hft, h1, h2⟩ := ha
  let F : Fin 3 → X → ℝ := fun i x => f x i
  have hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i) := fun i => smooth_coord hfs i
  have hFc : ∀ i, HasCompactSupport (F i) := fun i =>
    hfc.comp_left (g := fun v : V => v i) (by simp)
  have hFΩ : ∀ i x, x ∉ Ω → F i x = 0 := fun i x hx => by
    have : f x = 0 := Function.notMem_support.mp (fun h => hx (hft (subset_tsupport _ h)))
    simp [F, this]
  have hD0 : ∀ i x, x ∉ Ω → D 0 (F i) x = 0 := by
    intro i x hx
    have hxt : x ∉ tsupport (F i) := fun h =>
      hx (hft ((tsupport_comp_subset (g := fun v : V => v i) (by simp) f) h))
    have : fderiv ℝ (F i) x = 0 :=
      Function.notMem_support.mp (fun h => hxt (support_fderiv_subset ℝ h))
    simp [D, this]
  have hR : ∀ i x, F i x ≠ 0 → |x 0| ≤ R := by
    intro i x hx
    have hxΩ : x ∈ Ω := by
      by_contra h; exact hx (hFΩ i x h)
    have := hΩR hxΩ
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (abs_coord_le_norm x 0).trans this
  have hset : ∀ (G : X → ℝ), (∀ x, x ∉ Ω → G x = 0) → ∫ x in Ω, G x = ∫ x, G x :=
    fun G hG => setIntegral_eq_integral_of_forall_compl_eq_zero hG
  have hiF : ∀ i, Integrable fun x => F i x * F i x := fun i =>
    ((hF i).continuous.mul (hF i).continuous).integrable_of_hasCompactSupport (hFc i).mul_left
  have hiD : ∀ i, Integrable fun x => D 0 (F i) x * D 0 (F i) x := fun i =>
    ((contDiff_D (hF i) 0).continuous.mul (contDiff_D (hF i) 0).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_D (hFc i) 0).mul_left
  -- `‖a.1‖² = ∑ᵢ ∫ Fᵢ²`
  have hv : ‖a.1‖ ^ 2 = ∑ i, ∫ x, F i x * F i x := by
    rw [L2_norm_sq_eq_integral]
    have e1 : (a.1 : X → V) =ᵐ[volume.restrict Ω] f := by rw [h1]; exact hf.coeFn_toLp
    rw [integral_congr_ae (g := fun x => ∑ i, F i x * F i x) (by
      filter_upwards [e1] with x hx
      rw [hx, EuclideanSpace.real_norm_sq_eq]
      simp only [sq]; rfl)]
    rw [integral_finset_sum _ fun i _ => (hiF i).integrableOn]
    exact Finset.sum_congr rfl fun i _ => hset _ fun x hx => by simp [hFΩ i x hx]
  -- `‖a.2 0‖² = ∑ᵢ ∫ (∂₀Fᵢ)²`
  have hg0 : ‖a.2 0‖ ^ 2 = ∑ i, ∫ x, D 0 (F i) x * D 0 (F i) x := by
    rw [L2_norm_sq_eq_integral]
    have e1 : (a.2 0 : X → V) =ᵐ[volume.restrict Ω] coordDeriv f 0 := by
      rw [h2]; exact (hd 0).coeFn_toLp
    rw [integral_congr_ae (g := fun x => ∑ i, D 0 (F i) x * D 0 (F i) x) (by
      filter_upwards [e1] with x hx
      rw [hx, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [sq, coordDeriv_coord hfs i 0 x])]
    rw [integral_finset_sum _ fun i _ => (hiD i).integrableOn]
    exact Finset.sum_congr rfl fun i _ => hset _ fun x hx => by simp [hD0 i x hx]
  have hsum : ‖a.2 0‖ ^ 2 ≤ ∑ j, ‖a.2 j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖a.2 j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ 0)
  have hpi : ∀ i, ∫ x, F i x * F i x ≤ 4 * R ^ 2 * ∫ x, D 0 (F i) x * D 0 (F i) x := fun i =>
    poincare_scalar (hF i) (hFc i) (hR i)
  rw [hv]
  calc ∑ i, ∫ x, F i x * F i x ≤ ∑ i, 4 * R ^ 2 * ∫ x, D 0 (F i) x * D 0 (F i) x :=
        Finset.sum_le_sum fun i _ => hpi i
    _ = 4 * R ^ 2 * ‖a.2 0‖ ^ 2 := by rw [hg0, Finset.mul_sum]
    _ ≤ 4 * R ^ 2 * ∑ j, ‖a.2 j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

theorem zeroTracePoincare : ZeroTracePoincare := by
  intro Ω hΩb
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  refine ⟨4 * R ^ 2, fun w hw => ?_⟩
  have hclosed : IsClosed {a : Ambient Ω | ‖a.1‖ ^ 2 ≤ 4 * R ^ 2 * ∑ j, ‖a.2 j‖ ^ 2} :=
    isClosed_le (continuous_fst.norm.pow 2) (continuous_const.mul
      (continuous_finset_sum _ fun j _ =>
        (((continuous_apply j).comp continuous_snd).norm.pow 2)))
  exact closure_minimal (fun a ha => poincare_testJet hR ha) hclosed hw

end ClosureElasticity.Poincare

/-! ## Lax–Milgram: reduction to a bounded bilinear energy and abstract Lax–Milgram -/

namespace ClosureElasticity.LaxMilgramRed

open MeasureTheory Set OAI.Elasticity ClosureElasticity.DNBridges ClosureElasticity.SobolevA
  ClosureElasticity.Dirichlet

/-- **Named fact E** (boundedness/bilinearity of the frozen energy): on an admissible domain the
frozen energy is the restriction of a continuous bilinear form on `Ambient Ω`. -/
def EnergyBilinear : Prop :=
  ∀ Ω : Set X, Domain Ω → ∀ lam mu : X → ℝ, Admissible Ω lam mu →
    ∃ B : Ambient Ω →L[ℝ] Ambient Ω →L[ℝ] ℝ, ∀ u v : H1 Ω, energy Ω lam mu u v = B u.val v.val

/-- **Named fact AL** (abstract Lax–Milgram on the frozen zero-trace subspace, coercive in the
`ℓ²` norm `‖a.1‖² + ∑ⱼ ‖a.2 j‖²`, which is a Hilbert norm equivalent to the `Ambient` norm). -/
def AmbientLaxMilgram : Prop :=
  ∀ (Ω : Set X) (B : Ambient Ω →L[ℝ] Ambient Ω →L[ℝ] ℝ) (c : ℝ), 0 < c →
    (∀ a ∈ closure (TestJets Ω), c * (‖a.1‖ ^ 2 + ∑ j, ‖a.2 j‖ ^ 2) ≤ B a a) →
    ∀ ℓ : Ambient Ω →L[ℝ] ℝ, ∃ w ∈ closure (TestJets Ω), ∀ φ ∈ closure (TestJets Ω), B w φ = ℓ φ

/-- The smooth jets form an additive subgroup. -/
def smoothJetsSubgroup (Ω : Set X) : AddSubgroup (Ambient Ω) where
  carrier := SmoothJets Ω
  zero_mem' := by
    have h := (testJetsSubgroup Ω).zero_mem
    exact testJets_subset_smoothJets Ω h
  add_mem' := by
    rintro a b ⟨f, hf, hd, hfs, ha1, ha2⟩ ⟨g, hg, he, hgs, hb1, hb2⟩
    have hsum : ∀ i, coordDeriv (f + g) i = coordDeriv f i + coordDeriv g i :=
      coordDeriv_add hfs hgs
    refine ⟨f + g, hf.add hg, fun i => by rw [hsum i]; exact (hd i).add (he i), hfs.add hgs,
      ?_, ?_⟩
    · show a.1 + b.1 = _
      rw [ha1, hb1, ← MemLp.toLp_add]
    · show a.2 + b.2 = _
      rw [ha2, hb2]
      funext i
      rw [Pi.add_apply, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (by rw [hsum i])
  neg_mem' := by
    rintro a ⟨f, hf, hd, hfs, ha1, ha2⟩
    have hd' : ∀ i, MemLp (coordDeriv (-f) i) 2 (volume.restrict Ω) := fun i => by
      rw [coordDeriv_neg]; exact (hd i).neg
    refine ⟨-f, hf.neg, hd', hfs.neg, ?_, ?_⟩
    · show -a.1 = _
      rw [ha1, ← MemLp.toLp_neg]
    · show -a.2 = _
      rw [ha2]
      funext i
      rw [Pi.neg_apply, ← MemLp.toLp_neg]
      exact MemLp.toLp_congr _ _ (by rw [coordDeriv_neg])

theorem frozenLaxMilgram_of (hE : EnergyBilinear) (hAL : AmbientLaxMilgram) :
    FrozenLaxMilgram := by
  intro Ω hΩ lam mu ha ⟨c, hc, hcoer⟩ f
  obtain ⟨B, hB⟩ := hE Ω hΩ lam mu ha
  have hZS : closure (TestJets Ω) ⊆ closure (SmoothJets Ω) :=
    closure_mono (testJets_subset_smoothJets Ω)
  have hcoerB : ∀ a ∈ closure (TestJets Ω), c * (‖a.1‖ ^ 2 + ∑ j, ‖a.2 j‖ ^ 2) ≤ B a a := by
    intro a haZ
    have := hcoer ⟨a, hZS haZ⟩ haZ
    rw [hB] at this
    exact this
  obtain ⟨w, hwZ, hw⟩ := hAL Ω B c hc hcoerB (-(B f.out.val))
  have hmem : f.out.val + w ∈ closure (SmoothJets Ω) := by
    have h1 : f.out.val ∈ (smoothJetsSubgroup Ω).topologicalClosure := f.out.2
    have h2 : w ∈ (smoothJetsSubgroup Ω).topologicalClosure := hZS hwZ
    exact add_mem h1 h2
  let u : H1 Ω := ⟨f.out.val + w, hmem⟩
  refine ⟨u, ?_, ?_⟩
  · have hst : SameTrace Ω u f.out := by
      show f.out.val + w - f.out.val ∈ closure (TestJets Ω)
      rw [add_sub_cancel_left]; exact hwZ
    show Quot.mk _ u = f
    rw [Quot.sound hst, Quot.out_eq]
  · intro v hv
    rw [hB]
    show B (f.out.val + w) v.val = 0
    rw [map_add, ContinuousLinearMap.add_apply, hw v.val hv]
    simp

end ClosureElasticity.LaxMilgramRed

open ClosureElasticity.Dirichlet ClosureElasticity.Poincare in
/-- `DirichletSolvable` modulo the frozen Lax–Milgram step only. -/
theorem dirichletSolvable_of_laxMilgram (hLM : FrozenLaxMilgram) :
    ClosureElasticity.DirichletSolvable :=
  dirichletSolvable_of_poincare_laxMilgram zeroTracePoincare hLM

open ClosureElasticity.Dirichlet in
theorem readingA_main_of_LM (hLM : FrozenLaxMilgram) : type_of% @ReaderA.reading_thm_main :=
  readingA_main_of_dirichlet (dirichletSolvable_of_laxMilgram hLM)

open ClosureElasticity.Dirichlet in
theorem readingA_abstract_of_LM (hLM : FrozenLaxMilgram) : type_of% @ReaderA.reading_abstract :=
  readingA_abstract_of_dirichlet (dirichletSolvable_of_laxMilgram hLM)

open ClosureElasticity.Dirichlet in
theorem readingB_main_of_LM (hLM : FrozenLaxMilgram) : type_of% @ReaderB.readingMain :=
  readingB_main_of_dirichlet (dirichletSolvable_of_laxMilgram hLM)

open ClosureElasticity.Dirichlet in
theorem readingB_abstract_of_LM (hLM : FrozenLaxMilgram) : type_of% @ReaderB.readingAbstract :=
  readingB_abstract_of_dirichlet (dirichletSolvable_of_laxMilgram hLM)

open ClosureElasticity.LaxMilgramRed in
theorem readingA_main_of_E_AL (hE : EnergyBilinear) (hAL : AmbientLaxMilgram) :
    type_of% @ReaderA.reading_thm_main :=
  readingA_main_of_LM (frozenLaxMilgram_of hE hAL)

open ClosureElasticity.LaxMilgramRed in
theorem readingA_abstract_of_E_AL (hE : EnergyBilinear) (hAL : AmbientLaxMilgram) :
    type_of% @ReaderA.reading_abstract :=
  readingA_abstract_of_LM (frozenLaxMilgram_of hE hAL)

open ClosureElasticity.LaxMilgramRed in
theorem readingB_main_of_E_AL (hE : EnergyBilinear) (hAL : AmbientLaxMilgram) :
    type_of% @ReaderB.readingMain :=
  readingB_main_of_LM (frozenLaxMilgram_of hE hAL)

open ClosureElasticity.LaxMilgramRed in
theorem readingB_abstract_of_E_AL (hE : EnergyBilinear) (hAL : AmbientLaxMilgram) :
    type_of% @ReaderB.readingAbstract :=
  readingB_abstract_of_LM (frozenLaxMilgram_of hE hAL)

#print axioms ClosureElasticity.Poincare.poincare_scalar
#print axioms ClosureElasticity.Poincare.zeroTracePoincare
#print axioms dirichletSolvable_of_laxMilgram
#print axioms readingA_main_of_LM
#print axioms readingA_abstract_of_LM
#print axioms readingB_main_of_LM
#print axioms readingB_abstract_of_LM
#print axioms ClosureElasticity.LaxMilgramRed.frozenLaxMilgram_of
#print axioms readingA_main_of_E_AL
#print axioms readingA_abstract_of_E_AL
#print axioms readingB_main_of_E_AL
#print axioms readingB_abstract_of_E_AL
