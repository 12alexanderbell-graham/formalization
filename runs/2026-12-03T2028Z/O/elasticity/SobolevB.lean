import Closure.ElasticitySobolevA

/-!
# Reader B's Sobolev identifications (run 2026-12-03T2028Z, target O, family O140)

Proofs of the three named facts of `DNBridge.lean` for reader B, by transport through
`eB : X ≃L[ℝ] (Fin 3 → ℝ)` (measure preserving in both directions):
* `frozenH1_H1EltB` (A1 transported: change of variables, test functions `φ ∘ eB`);
* `frozenSameTrace_ClosureTestB` (A2 transported: a sequence of test jets at distance
  `< 1/(n+1)`, and the squared `L²` norm is the sum of the coordinate lintegrals);
* `closureTestB_frozenZeroTrace` (converse: the jets of reader B's approximating test fields
  converge in `Ambient` to the jet of `(v.u, v.G)`, which therefore lies in the closure).
-/

namespace ClosureElasticity.SobolevB

open MeasureTheory Set Filter Topology OAI.Elasticity ClosureElasticity.DNBridges
  ClosureElasticity.SobolevA
open scoped InnerProductSpace

local notation "XB" => ReaderB.X

/-! ## Transport through `eB` -/

theorem eBsymm_mp : MeasurePreserving (eB.symm : XB → X) volume volume := by
  first
  | exact PiLp.volume_preserving_toLp (ι := Fin 3)
  | exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  | exact (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm

theorem embS : MeasurableEmbedding (eB.symm : XB → X) :=
  eB.symm.toHomeomorph.measurableEmbedding

theorem embB : MeasurableEmbedding (eB : X → XB) :=
  eB.toHomeomorph.measurableEmbedding

theorem mpS (Ω : Set XB) :
    MeasurePreserving (eB.symm : XB → X) (volume.restrict Ω) (volume.restrict (eB ⁻¹' Ω)) := by
  have h := eBsymm_mp.restrict_preimage_emb embS (eB ⁻¹' Ω)
  have e : (eB.symm : XB → X) ⁻¹' (eB ⁻¹' Ω) = Ω := by ext x; simp
  rwa [e] at h

theorem mpB (Ω : Set XB) :
    MeasurePreserving (eB : X → XB) (volume.restrict (eB ⁻¹' Ω)) (volume.restrict Ω) :=
  eB_measurePreserving.restrict_preimage_emb embB Ω

theorem eB_single (j : Fin 3) : eB (EuclideanSpace.single j (1 : ℝ)) = Pi.single j 1 := by
  ext k
  first
  | (simp [Pi.single_apply]; done)
  | (fin_cases k <;> fin_cases j <;> simp)

theorem eBsymm_single (j : Fin 3) : eB.symm (Pi.single j (1 : ℝ)) = EuclideanSpace.single j 1 := by
  rw [← eB_single, ContinuousLinearEquiv.symm_apply_apply]

theorem tsupport_comp_sub {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [Zero γ]
    {f : β → γ} {g : α → β} (hg : Continuous g) : tsupport (f ∘ g) ⊆ g ⁻¹' tsupport f :=
  closure_minimal (fun _ hx => subset_closure hx) (isClosed_closure.preimage hg)

theorem pd_comp_eB (φ : XB → ℝ) (j : Fin 3) (y : X) :
    ReaderA.pd (φ ∘ eB) j y = ReaderB.pdv φ j (eB y) := by
  simp only [ReaderA.pd, ReaderB.pdv]
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eB_single]

theorem isTestFn_comp {Ω : Set XB} {φ : XB → ℝ} (hφ : ReaderB.TestFn Ω φ) :
    ReaderA.IsTestFn (eB ⁻¹' Ω) (φ ∘ eB) :=
  ⟨hφ.1.comp eB.contDiff, hφ.2.1.comp_isClosedEmbedding eB.toHomeomorph.isClosedEmbedding,
    (tsupport_comp_sub eB.continuous).trans (preimage_mono hφ.2.2)⟩

/-- `∂_j` of a coordinate of `ψ ∘ eB.symm`. -/
theorem pdv_comp_eBsymm {ψ : X → V} (hψ : Differentiable ℝ ψ) (i j : Fin 3) (x : XB) :
    ReaderB.pdv (fun y => ψ (eB.symm y) i) j x = coordDeriv ψ j (eB.symm x) i := by
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj i
  have hfun : (fun y => ψ (eB.symm y) i) = P ∘ ψ ∘ eB.symm := rfl
  have hd : HasFDerivAt (P ∘ ψ ∘ eB.symm)
      (P.comp ((fderiv ℝ ψ (eB.symm x)).comp (eB.symm : XB →L[ℝ] X))) x :=
    P.hasFDerivAt.comp x ((hψ (eB.symm x)).hasFDerivAt.comp x eB.symm.hasFDerivAt)
  simp only [ReaderB.pdv]
  rw [hfun, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eBsymm_single]
  rfl

/-- `∂_j` of the transported field `eB.symm ∘ f ∘ eB`, coordinate `i`. -/
theorem coordDeriv_transport {f : XB → (Fin 3 → ℝ)} (hf : Differentiable ℝ f) (i j : Fin 3)
    (y : X) :
    coordDeriv (fun y => eB.symm (f (eB y))) j y i = ReaderB.pdv (fun z => f z i) j (eB y) := by
  have hd : HasFDerivAt (fun y => eB.symm (f (eB y)))
      ((eB.symm : XB →L[ℝ] X).comp ((fderiv ℝ f (eB y)).comp (eB : X →L[ℝ] XB))) y :=
    (eB.symm : XB →L[ℝ] X).hasFDerivAt.comp y ((hf (eB y)).hasFDerivAt.comp y eB.hasFDerivAt)
  let P : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd2 : HasFDerivAt (fun z => f z i) (P.comp (fderiv ℝ f (eB y))) (eB y) :=
    P.hasFDerivAt.comp (eB y) (hf (eB y)).hasFDerivAt
  simp only [coordDeriv, coordVector, ReaderB.pdv]
  rw [hd.fderiv, hd2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eB_single]
  rfl

/-! ## The squared `L²` norm as a sum of coordinate lintegrals -/

theorem ofReal_norm_sq_eq_sum {Ω : Set X} (g : Lp V 2 (volume.restrict Ω)) :
    ENNReal.ofReal (‖g‖ ^ 2) = ∑ i, ∫⁻ y in Ω, ENNReal.ofReal ((g y i) ^ 2) := by
  rw [L2_norm_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq g)
    (ae_of_all _ fun _ => sq_nonneg _)]
  rw [← lintegral_finset_sum' _ (fun i _ =>
    ((memLp_comp_proj g i).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal)]
  refine lintegral_congr fun y => ?_
  rw [EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]

theorem lintegral_coord_le {Ω : Set X} (g : Lp V 2 (volume.restrict Ω)) (i : Fin 3) :
    ∫⁻ y in Ω, ENNReal.ofReal ((g y i) ^ 2) ≤ ENNReal.ofReal (‖g‖ ^ 2) := by
  rw [ofReal_norm_sq_eq_sum]
  exact Finset.single_le_sum (f := fun i => ∫⁻ y in Ω, ENNReal.ofReal ((g y i) ^ 2))
    (fun _ _ => bot_le) (Finset.mem_univ i)

theorem tendsto_of_ofReal_norm_sq {Ω : Set X} {g : ℕ → Lp V 2 (volume.restrict Ω)}
    {g₀ : Lp V 2 (volume.restrict Ω)}
    (h : Tendsto (fun n => ENNReal.ofReal (‖g n - g₀‖ ^ 2)) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 g₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have h2 : Tendsto (fun n => ‖g n - g₀‖ ^ 2) atTop (𝓝 0) := by
    refine h1.congr (fun n => ?_)
    simp [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Real.sqrt_zero] at h3
  refine h3.congr (fun n => ?_)
  simp [Function.comp_def, Real.sqrt_sq (norm_nonneg _)]

/-! ## B1 -/

theorem frozenH1_H1EltB : FrozenH1_H1EltB := by
  intro Ω _ h
  refine ⟨⟨funB h, derB h, fun i => ?_, fun i j => ?_, fun φ hφ i j => ?_⟩, rfl, rfl⟩
  · exact (memLp_comp_proj h.val.1 i).comp_measurePreserving (mpS Ω)
  · exact (memLp_comp_proj (h.val.2 j) i).comp_measurePreserving (mpS Ω)
  · have hw := weak_of_mem_closure h.2 i j (isTestFn_comp hφ)
    have l1 := (mpS Ω).integral_comp embS (fun y => h.val.1 y i * ReaderB.pdv φ j (eB y))
    have l2 := (mpS Ω).integral_comp embS (fun y => h.val.2 j y i * φ (eB y))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at l1 l2
    simp only [pd_comp_eB, Function.comp_apply] at hw
    show ∫ x in Ω, h.val.1 (eB.symm x) i * ReaderB.pdv φ j x =
      - ∫ x in Ω, h.val.2 j (eB.symm x) i * φ x
    rw [l1, l2]; exact hw

/-! ## B2 -/

theorem tendsto_zero_of_le_inv {s : ℕ → ENNReal}
    (h : ∀ n : ℕ, s n ≤ ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2)) :
    Tendsto s atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat).pow 2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le) h

theorem frozenSameTrace_ClosureTestB : FrozenSameTrace_ClosureTestB := by
  intro Ω _ u v huv
  have ha : u.val - v.val ∈ closure (TestJets (eB ⁻¹' Ω)) := huv
  have hseq : ∀ n : ℕ, ∃ t ∈ TestJets (eB ⁻¹' Ω), dist (u.val - v.val) t < 1 / ((n : ℝ) + 1) :=
    fun n => Metric.mem_closure_iff.1 ha _ Nat.one_div_pos_of_nat
  choose t ht hdist using hseq
  choose ψ hψ1 hψd hψs hψc hψt ht1 ht2 using ht
  have hψdiff : ∀ n, Differentiable ℝ (ψ n) := fun n => smooth_differentiable'' (hψs n)
  -- bounds on the components of `d n = (u - v) - t n`
  have hdn : ∀ n, ‖(u.val - v.val) - t n‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [← dist_eq_norm]; exact (hdist n).le
  have hsq : ∀ n (r : ℝ), 0 ≤ r → r ≤ ‖(u.val - v.val) - t n‖ →
      ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) := by
    intro n r hr h
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr (h.trans (hdn n)) 2)
  refine ⟨fun n x i => ψ n (eB.symm x) i, fun n i => ⟨?_, ?_, ?_⟩, fun i => ?_, fun i j => ?_⟩
  · exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp ((hψs n).comp eB.symm.contDiff)
  · exact ((hψc n).comp_isClosedEmbedding eB.symm.toHomeomorph.isClosedEmbedding).comp_left
      (g := fun w : V => w i) (by simp)
  · refine (tsupport_comp_subset (g := fun w : V => w i) (by simp) (ψ n ∘ eB.symm)).trans ?_
    refine (tsupport_comp_sub eB.symm.continuous).trans ?_
    intro x hx
    have h2 : eB (eB.symm x) ∈ Ω := hψt n hx
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h2
  · refine tendsto_zero_of_le_inv (fun n => ?_)
    set d := (u.val - v.val) - t n
    have hae : ∀ᵐ y ∂(volume.restrict (eB ⁻¹' Ω)),
        (d.1 : X → V) y = (u.val.1 y - v.val.1 y) - ψ n y := by
      have f1 : (d.1 : X → V) =ᵐ[_] fun y => ((u.val - v.val).1 : X → V) y - (t n).1 y :=
        Lp.coeFn_sub _ _
      have f2 : ((u.val - v.val).1 : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)]
          fun y => u.val.1 y - v.val.1 y := Lp.coeFn_sub _ _
      have f3 : ((t n).1 : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)] ψ n := by
        rw [ht1 n]; exact (hψ1 n).coeFn_toLp
      filter_upwards [f1, f2, f3] with y h1 h2 h3
      rw [h1, h2, h3]
    have hcv := (mpS Ω).lintegral_comp_emb embS
      (fun y => ENNReal.ofReal ((ψ n y i - (u.val.1 y i - v.val.1 y i)) ^ 2))
    have e2 : ∫⁻ y in eB ⁻¹' Ω, ENNReal.ofReal ((ψ n y i - (u.val.1 y i - v.val.1 y i)) ^ 2) =
        ∫⁻ y in eB ⁻¹' Ω, ENNReal.ofReal ((d.1 y i) ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy]; congr 1; simp; ring
    show ∫⁻ x in Ω, ENNReal.ofReal ((ψ n (eB.symm x) i - (funB u x - funB v x) i) ^ 2) ≤ _
    rw [← hcv] at e2
    refine le_trans (le_of_eq e2) ?_
    exact (lintegral_coord_le d.1 i).trans (hsq n _ (norm_nonneg _) (norm_fst_le d))
  · refine tendsto_zero_of_le_inv (fun n => ?_)
    set d := (u.val - v.val) - t n
    have hae : ∀ᵐ y ∂(volume.restrict (eB ⁻¹' Ω)),
        (d.2 j : X → V) y = (u.val.2 j y - v.val.2 j y) - coordDeriv (ψ n) j y := by
      have f1 : (d.2 j : X → V) =ᵐ[_] fun y => ((u.val - v.val).2 j : X → V) y - (t n).2 j y :=
        Lp.coeFn_sub _ _
      have f2 : ((u.val - v.val).2 j : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)]
          fun y => u.val.2 j y - v.val.2 j y := Lp.coeFn_sub _ _
      have f3 : ((t n).2 j : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)] coordDeriv (ψ n) j := by
        rw [ht2 n]; exact (hψd n j).coeFn_toLp
      filter_upwards [f1, f2, f3] with y h1 h2 h3
      rw [h1, h2, h3]
    have hcv := (mpS Ω).lintegral_comp_emb embS
      (fun y => ENNReal.ofReal ((coordDeriv (ψ n) j y i - (u.val.2 j y i - v.val.2 j y i)) ^ 2))
    have e2 : ∫⁻ y in eB ⁻¹' Ω, ENNReal.ofReal
        ((coordDeriv (ψ n) j y i - (u.val.2 j y i - v.val.2 j y i)) ^ 2) =
        ∫⁻ y in eB ⁻¹' Ω, ENNReal.ofReal (((d.2 j) y i) ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy]; congr 1; simp; ring
    have e1 : ∫⁻ x in Ω, ENNReal.ofReal ((ReaderB.pdv (fun y => ψ n (eB.symm y) i) j x -
        (derB u x - derB v x) i j) ^ 2) =
        ∫⁻ x in Ω, ENNReal.ofReal ((coordDeriv (ψ n) j (eB.symm x) i -
          (u.val.2 j (eB.symm x) i - v.val.2 j (eB.symm x) i)) ^ 2) := by
      refine lintegral_congr fun x => ?_
      rw [pdv_comp_eBsymm (hψdiff n)]
      simp [derB]
    show ∫⁻ x in Ω, ENNReal.ofReal ((ReaderB.pdv (fun y => ψ n (eB.symm y) i) j x -
        (derB u x - derB v x) i j) ^ 2) ≤ _
    rw [e1, hcv, e2]
    calc _ ≤ ENNReal.ofReal (‖d.2 j‖ ^ 2) := lintegral_coord_le (d.2 j) i
      _ ≤ _ := hsq n _ (norm_nonneg _) ((norm_le_pi_norm d.2 j).trans (norm_snd_le d))

/-! ## B3 -/

theorem tsupport_sub_coords (f : XB → (Fin 3 → ℝ)) :
    tsupport f ⊆ ⋃ i, tsupport (fun x => f x i) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun i => isClosed_closure)
  have : ∃ i, f x i ≠ 0 := by
    by_contra hcon
    exact hx (funext fun i => not_not.1 fun h => hcon ⟨i, h⟩)
  obtain ⟨i, hi⟩ := this
  exact mem_iUnion.2 ⟨i, subset_closure hi⟩

theorem hasCompactSupport_of_coords {f : XB → (Fin 3 → ℝ)}
    (h : ∀ i, HasCompactSupport (fun x => f x i)) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset (isCompact_iUnion fun i => h i) isClosed_closure
    (tsupport_sub_coords f)

theorem closureTestB_frozenZeroTrace : ClosureTestB_FrozenZeroTrace := by
  intro Ω _ v ⟨φ, hφ, h1, h2⟩
  have hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) := fun n => contDiff_pi.2 fun i => (hφ n i).1
  have hφd : ∀ n, Differentiable ℝ (φ n) := fun n => smooth_differentiable'' (hφs n)
  let ψ : ℕ → X → V := fun n y => eB.symm (φ n (eB y))
  have hψs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) := fun n =>
    eB.symm.contDiff.comp ((hφs n).comp eB.contDiff)
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n =>
    ((hasCompactSupport_of_coords fun i => (hφ n i).2.1).comp_isClosedEmbedding
      eB.toHomeomorph.isClosedEmbedding).comp_left (g := (eB.symm : XB → X)) (map_zero _)
  have hψt : ∀ n, tsupport (ψ n) ⊆ eB ⁻¹' Ω := fun n =>
    (tsupport_comp_subset (g := (eB.symm : XB → X)) (map_zero _) (φ n ∘ eB)).trans
      ((tsupport_comp_sub eB.continuous).trans (preimage_mono
        ((tsupport_sub_coords _).trans (iUnion_subset fun i => (hφ n i).2.2))))
  choose J hJ0 hJ1 hJ2 using fun n => exists_testJet (Ω := eB ⁻¹' Ω) (hψs n) (hψc n) (hψt n)
  let U : X → V := fun y => eB.symm (v.u (eB y))
  let Gc : Fin 3 → X → V := fun j y => eB.symm (fun i => v.G (eB y) i j)
  have hU : MemLp U 2 (volume.restrict (eB ⁻¹' Ω)) :=
    memLp_piLp_iff.2 fun i => (v.u_L2 i).comp_measurePreserving (mpB Ω)
  have hG : ∀ j, MemLp (Gc j) 2 (volume.restrict (eB ⁻¹' Ω)) := fun j =>
    memLp_piLp_iff.2 fun i => (v.G_L2 i j).comp_measurePreserving (mpB Ω)
  let T : Ambient (eB ⁻¹' Ω) := (hU.toLp U, fun j => (hG j).toLp (Gc j))
  have hfst : Tendsto (fun n => (J n).val.1) atTop (𝓝 T.1) := by
    refine tendsto_of_ofReal_norm_sq ?_
    have e : ∀ n, ENNReal.ofReal (‖(J n).val.1 - T.1‖ ^ 2) =
        ∑ i, ∫⁻ x in Ω, ENNReal.ofReal ((φ n x i - v.u x i) ^ 2) := by
      intro n
      rw [ofReal_norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (mpB Ω).lintegral_comp_emb embB]
      refine lintegral_congr_ae ?_
      have f1 : (((J n).val.1 - T.1 : Lp V 2 _) : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)]
          fun y => (J n).val.1 y - T.1 y := Lp.coeFn_sub _ _
      have f2 : (T.1 : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)] U := hU.coeFn_toLp
      filter_upwards [f1, f2, hJ1 n] with y a1 a2 a3
      rw [a1, a2, a3]
      simp [ψ, U]
    simp_rw [e]
    have := tendsto_finset_sum (Finset.univ : Finset (Fin 3)) (fun i _ => h1 i)
    simpa using this
  have hsnd : Tendsto (fun n => (J n).val.2) atTop (𝓝 T.2) := by
    refine tendsto_pi_nhds.2 fun j => tendsto_of_ofReal_norm_sq ?_
    have e : ∀ n, ENNReal.ofReal (‖(J n).val.2 j - T.2 j‖ ^ 2) =
        ∑ i, ∫⁻ x in Ω, ENNReal.ofReal
          ((ReaderB.pdv (fun y => φ n y i) j x - v.G x i j) ^ 2) := by
      intro n
      rw [ofReal_norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (mpB Ω).lintegral_comp_emb embB]
      refine lintegral_congr_ae ?_
      have f1 : (((J n).val.2 j - T.2 j : Lp V 2 _) : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)]
          fun y => (J n).val.2 j y - T.2 j y := Lp.coeFn_sub _ _
      have f2 : (T.2 j : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)] Gc j := (hG j).coeFn_toLp
      filter_upwards [f1, f2, hJ2 n j] with y a1 a2 a3
      rw [a1, a2, a3]
      have hc : coordDeriv (ψ n) j y i = ReaderB.pdv (fun z => φ n z i) j (eB y) :=
        coordDeriv_transport (hφd n) i j y
      have hg : (Gc j y) i = v.G (eB y) i j := by
        first
        | rfl
        | simp [Gc]
      show ENNReal.ofReal (((coordDeriv (ψ n) j y - Gc j y) i) ^ 2) = _
      first
      | rw [PiLp.sub_apply, hc, hg]
      | (simp only [PiLp.sub_apply]; rw [hc, hg])
    simp_rw [e]
    have := tendsto_finset_sum (Finset.univ : Finset (Fin 3)) (fun i _ => h2 i j)
    simpa using this
  have hT : Tendsto (fun n => (J n).val) atTop (𝓝 T) := by
    first
    | exact hfst.prodMk_nhds hsnd
    | exact hfst.prod_mk_nhds hsnd
  have hTcl : T ∈ closure (TestJets (eB ⁻¹' Ω)) := by
    have := mem_closure_of_tendsto hT (Eventually.of_forall fun n => hJ0 n)
    rwa [closure_closure] at this
  refine ⟨⟨T, closure_mono (testJets_subset_smoothJets _) hTcl⟩, hTcl, ?_⟩
  have hq : ∀ j, (fun x => (T.2 j : X → V) (eB.symm x)) =ᵐ[volume.restrict Ω]
      fun x => Gc j (eB.symm x) :=
    fun j => (mpS Ω).quasiMeasurePreserving.ae_eq_comp (hG j).coeFn_toLp
  filter_upwards [ae_all_iff.2 hq] with x hx
  funext i j
  have h3 : (T.2 j : X → V) (eB.symm x) = Gc j (eB.symm x) := hx j
  show v.G x i j = (T.2 j : X → V) (eB.symm x) i
  rw [h3]
  show v.G x i j = (eB.symm (fun i => v.G (eB (eB.symm x)) i j)) i
  rw [ContinuousLinearEquiv.apply_symm_apply]
  first
  | rfl
  | simp

end ClosureElasticity.SobolevB

open ClosureElasticity ClosureElasticity.SobolevB in
/-- Reader B's main theorem, modulo only the frozen Dirichlet solvability. -/
theorem readingB_main_of_dirichlet (hS : DirichletSolvable) :
    type_of% @ReaderB.readingMain :=
  readingB_main_of_facts hS frozenH1_H1EltB frozenSameTrace_ClosureTestB
    closureTestB_frozenZeroTrace

open ClosureElasticity ClosureElasticity.SobolevB in
/-- Reader B's abstract, modulo only the frozen Dirichlet solvability. -/
theorem readingB_abstract_of_dirichlet (hS : DirichletSolvable) :
    type_of% @ReaderB.readingAbstract :=
  readingB_abstract_of_facts hS frozenH1_H1EltB frozenSameTrace_ClosureTestB
    closureTestB_frozenZeroTrace

#print axioms ClosureElasticity.SobolevB.frozenH1_H1EltB
#print axioms ClosureElasticity.SobolevB.frozenSameTrace_ClosureTestB
#print axioms ClosureElasticity.SobolevB.closureTestB_frozenZeroTrace
#print axioms readingB_main_of_dirichlet
#print axioms readingB_abstract_of_dirichlet
