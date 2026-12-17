import Closure.ElasticityWellPosedA

/-!
# O140, reader B: existence and a.e. uniqueness of `u_f` (run 2026-12-17T1627Z)

Closes `ReaderB.readingExistsUnique` outright, by the method of `WellPosedA.lean` transported through
`eB : ℝ³ ≃ (Fin 3 → ℝ)` to the frozen space on `eB ⁻¹' Ω`, with the bridges of run 2026-12-03T2028Z
(`bridgeB_domain`, `admissibleB_frozen`, `frozenH1_H1EltB`, `frozenSameTrace_ClosureTestB`).
* `ambB`: a reader-B pair `(a, A)` as an ambient element on `eB ⁻¹' Ω`;
* reader B's `ClosureTest` lies in the closure of the frozen test jets (`ambB_mem_closure`, the
  construction of `closureTestB_frozenZeroTrace`, keeping the first component);
* `Bform` is the bounded form `energyL` on `ambB`;
* a reader-B weak solution annihilates the closure of the test jets (every frozen zero-trace element
  is a reader-B `H1Elt` with `ClosureTest`);
* existence by `ambientLaxMilgram`, uniqueness by coercivity.
-/

namespace ClosureElasticity.WellPosedB

open MeasureTheory Set Filter Topology OAI.Elasticity ClosureElasticity ClosureElasticity.DNBridges
  ClosureElasticity.SobolevA ClosureElasticity.SobolevB ClosureElasticity.Dirichlet
  ClosureElasticity.LaxMilgramRed ClosureElasticity.LaxMilgramProof ClosureElasticity.WellPosedA
open scoped InnerProductSpace ENNReal

local notation "XB" => ReaderB.X

/-! ## Transport of reader-B pairs -/

noncomputable def trU (a : XB → (Fin 3 → ℝ)) : X → V := fun y => eB.symm (a (eB y))

noncomputable def trG (A : XB → ReaderB.Mat) (j : Fin 3) : X → V :=
  fun y => eB.symm (fun i => A (eB y) i j)

theorem trU_apply (a : XB → (Fin 3 → ℝ)) (y : X) (i : Fin 3) : trU a y i = a (eB y) i := by
  first
  | rfl
  | simp [trU]

theorem trG_apply (A : XB → ReaderB.Mat) (j : Fin 3) (y : X) (i : Fin 3) :
    trG A j y i = A (eB y) i j := by
  first
  | rfl
  | simp [trG]

theorem memLp_trU {Ω : Set XB} {a : XB → (Fin 3 → ℝ)}
    (h : ∀ i, MemLp (fun x => a x i) 2 (volume.restrict Ω)) :
    MemLp (trU a) 2 (volume.restrict (eB ⁻¹' Ω)) :=
  memLp_piLp_iff.2 fun i => (h i).comp_measurePreserving (mpB Ω)

theorem memLp_trG {Ω : Set XB} {A : XB → ReaderB.Mat}
    (h : ∀ i j, MemLp (fun x => A x i j) 2 (volume.restrict Ω)) (j : Fin 3) :
    MemLp (trG A j) 2 (volume.restrict (eB ⁻¹' Ω)) :=
  memLp_piLp_iff.2 fun i => (h i j).comp_measurePreserving (mpB Ω)

/-- The ambient element (on `eB ⁻¹' Ω`) of a reader-B pair. -/
noncomputable def ambB {Ω : Set XB} {a : XB → (Fin 3 → ℝ)} {A : XB → ReaderB.Mat}
    (ha : ∀ i, MemLp (fun x => a x i) 2 (volume.restrict Ω))
    (hA : ∀ i j, MemLp (fun x => A x i j) 2 (volume.restrict Ω)) : Ambient (eB ⁻¹' Ω) :=
  ((memLp_trU ha).toLp (trU a), fun j => (memLp_trG hA j).toLp (trG A j))

noncomputable def ambE {Ω : Set XB} (v : ReaderB.H1Elt Ω) : Ambient (eB ⁻¹' Ω) :=
  ambB v.u_L2 v.G_L2

theorem derAmb_ambB {Ω : Set XB} {a : XB → (Fin 3 → ℝ)} {A : XB → ReaderB.Mat}
    (ha : ∀ i, MemLp (fun x => a x i) 2 (volume.restrict Ω))
    (hA : ∀ i j, MemLp (fun x => A x i j) 2 (volume.restrict Ω)) :
    derAmb (ambB ha hA) =ᵐ[volume.restrict (eB ⁻¹' Ω)] fun y => A (eB y) := by
  have hall : ∀ᵐ y ∂(volume.restrict (eB ⁻¹' Ω)), ∀ j, ((ambB ha hA).2 j : X → V) y = trG A j y :=
    ae_all_iff.2 fun j => (memLp_trG hA j).coeFn_toLp
  filter_upwards [hall] with y hy
  ext i j
  simp only [derAmb, Matrix.of_apply, hy j, trG_apply]

theorem ambB_fst {Ω : Set XB} {a : XB → (Fin 3 → ℝ)} {A : XB → ReaderB.Mat}
    (ha : ∀ i, MemLp (fun x => a x i) 2 (volume.restrict Ω))
    (hA : ∀ i j, MemLp (fun x => A x i j) 2 (volume.restrict Ω)) :
    ((ambB ha hA).1 : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)] trU a :=
  (memLp_trU ha).coeFn_toLp

theorem ambB_sub {Ω : Set XB} {a b : XB → (Fin 3 → ℝ)} {A B : XB → ReaderB.Mat}
    (ha : ∀ i, MemLp (fun x => a x i) 2 (volume.restrict Ω))
    (hA : ∀ i j, MemLp (fun x => A x i j) 2 (volume.restrict Ω))
    (hb : ∀ i, MemLp (fun x => b x i) 2 (volume.restrict Ω))
    (hB : ∀ i j, MemLp (fun x => B x i j) 2 (volume.restrict Ω))
    (hab : ∀ i, MemLp (fun x => (fun x => a x - b x) x i) 2 (volume.restrict Ω))
    (hAB : ∀ i j, MemLp (fun x => (fun x => A x - B x) x i j) 2 (volume.restrict Ω)) :
    ambB hab hAB = ambB ha hA - ambB hb hB := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · show (memLp_trU hab).toLp _ = (memLp_trU ha).toLp _ - (memLp_trU hb).toLp _
    rw [← MemLp.toLp_sub]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun y => ?_)
    simp only [trU, Pi.sub_apply, map_sub]
  · show (memLp_trG hAB j).toLp _ = (memLp_trG hA j).toLp _ - (memLp_trG hB j).toLp _
    rw [← MemLp.toLp_sub]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun y => ?_)
    simp only [trG, Pi.sub_apply, Matrix.sub_apply]
    rw [← map_sub]
    rfl

/-! ## Reader B's `H¹₀` lies in the closure of the frozen test jets -/

theorem ambB_mem_closure {Ω : Set XB} {a : XB → (Fin 3 → ℝ)} {A : XB → ReaderB.Mat}
    (ha : ∀ i, MemLp (fun x => a x i) 2 (volume.restrict Ω))
    (hA : ∀ i j, MemLp (fun x => A x i j) 2 (volume.restrict Ω))
    (hc : ReaderB.ClosureTest Ω a A) : ambB ha hA ∈ closure (TestJets (eB ⁻¹' Ω)) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hc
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
  set T : Ambient (eB ⁻¹' Ω) := ambB ha hA with hTdef
  have hfst : Tendsto (fun n => (J n).val.1) atTop (𝓝 T.1) := by
    refine tendsto_of_ofReal_norm_sq ?_
    have e : ∀ n, ENNReal.ofReal (‖(J n).val.1 - T.1‖ ^ 2) =
        ∑ i, ∫⁻ x in Ω, ENNReal.ofReal ((φ n x i - a x i) ^ 2) := by
      intro n
      rw [ofReal_norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (mpB Ω).lintegral_comp_emb embB]
      refine lintegral_congr_ae ?_
      have f1 : (((J n).val.1 - T.1 : Lp V 2 _) : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)]
          fun y => (J n).val.1 y - T.1 y := Lp.coeFn_sub _ _
      have f2 : (T.1 : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)] trU a := ambB_fst ha hA
      filter_upwards [f1, f2, hJ1 n] with y a1 a2 a3
      rw [a1, a2, a3]
      simp [ψ, trU]
    simp_rw [e]
    have := tendsto_finset_sum (Finset.univ : Finset (Fin 3)) (fun i _ => h1 i)
    simpa using this
  have hsnd : Tendsto (fun n => (J n).val.2) atTop (𝓝 T.2) := by
    refine tendsto_pi_nhds.2 fun j => tendsto_of_ofReal_norm_sq ?_
    have e : ∀ n, ENNReal.ofReal (‖(J n).val.2 j - T.2 j‖ ^ 2) =
        ∑ i, ∫⁻ x in Ω, ENNReal.ofReal
          ((ReaderB.pdv (fun y => φ n y i) j x - A x i j) ^ 2) := by
      intro n
      rw [ofReal_norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (mpB Ω).lintegral_comp_emb embB]
      refine lintegral_congr_ae ?_
      have f1 : (((J n).val.2 j - T.2 j : Lp V 2 _) : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)]
          fun y => (J n).val.2 j y - T.2 j y := Lp.coeFn_sub _ _
      have f2 : (T.2 j : X → V) =ᵐ[volume.restrict (eB ⁻¹' Ω)] trG A j :=
        (memLp_trG hA j).coeFn_toLp
      filter_upwards [f1, f2, hJ2 n j] with y a1 a2 a3
      rw [a1, a2, a3]
      have hc : coordDeriv (ψ n) j y i = ReaderB.pdv (fun z => φ n z i) j (eB y) :=
        coordDeriv_transport (hφd n) i j y
      have hg : (trG A j y) i = A (eB y) i j := trG_apply A j y i
      show ENNReal.ofReal (((coordDeriv (ψ n) j y - trG A j y) i) ^ 2) = _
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
  have := mem_closure_of_tendsto hT (Eventually.of_forall fun n => hJ0 n)
  rwa [closure_closure] at this

/-! ## `ClosureTest` up to null sets; frozen zero trace gives `ClosureTest` -/

theorem closureTest_congr {Ω : Set XB} {a a' : XB → (Fin 3 → ℝ)} {A A' : XB → ReaderB.Mat}
    (h1 : a =ᵐ[volume.restrict Ω] a') (h2 : A =ᵐ[volume.restrict Ω] A')
    (h : ReaderB.ClosureTest Ω a A) : ReaderB.ClosureTest Ω a' A' := by
  obtain ⟨φ, hφ, t1, t2⟩ := h
  refine ⟨φ, hφ, fun i => (t1 i).congr fun n => lintegral_congr_ae ?_,
    fun i j => (t2 i j).congr fun n => lintegral_congr_ae ?_⟩
  · filter_upwards [h1] with x hx; rw [hx]
  · filter_upwards [h2] with x hx; rw [hx]

theorem closureTest_of_zeroTrace {Ω : Set XB} (hG : ReaderB.GoodDomain Ω) (h : H1 (eB ⁻¹' Ω))
    (hz : HasZeroTrace _ h) : ReaderB.ClosureTest Ω (funB h) (derB h) := by
  let z : H1 (eB ⁻¹' Ω) := ⟨0, zero_mem_H1 _⟩
  have hst : SameTrace _ h z := by
    show h.val - 0 ∈ closure (TestJets (eB ⁻¹' Ω))
    rw [sub_zero]; exact hz
  have h0 := frozenSameTrace_ClosureTestB Ω hG h z hst
  have hz0 : (fun x => (((0 : Lp V 2 (volume.restrict (eB ⁻¹' Ω))) : X → V) (eB.symm x)))
      =ᵐ[volume.restrict Ω] fun x => (0 : X → V) (eB.symm x) :=
    (mpS Ω).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_zero V 2 _)
  refine closureTest_congr ?_ ?_ h0
  · filter_upwards [hz0] with x hx
    have hzx : funB z x = 0 := by
      funext i
      show (((0 : Ambient (eB ⁻¹' Ω)).1 : X → V) (eB.symm x)) i = 0
      rw [Prod.fst_zero, hx]; simp
    show funB h x - funB z x = funB h x
    rw [hzx, sub_zero]
  · filter_upwards [hz0] with x hx
    have hzx : derB z x = 0 := by
      ext i j
      show (((0 : Ambient (eB ⁻¹' Ω)).2 j : X → V) (eB.symm x)) i = 0
      rw [Prod.snd_zero, Pi.zero_apply, hx]; simp
    show derB h x - derB z x = derB h x
    rw [hzx, sub_zero]

theorem derB_eB {Ω : Set XB} (h : H1 (eB ⁻¹' Ω)) (y : X) (i j : Fin 3) :
    derB h (eB y) i j = (h.val.2 j : X → V) y i := by
  simp [derB]

/-! ## `Bform` is the bounded form -/

theorem Bform_eq_pairing {Ω : Set XB} (lam mu : XB → ℝ) (a b : ReaderB.H1Elt Ω) :
    ReaderB.Bform Ω lam mu a b = ReaderA.energyPairing (eB ⁻¹' Ω) (lam ∘ eB) (mu ∘ eB)
      (fun y => a.G (eB y)) (fun y => b.G (eB y)) := by
  unfold ReaderB.Bform
  rw [setIntegral_eB]
  unfold ReaderA.energyPairing
  congr 1
  funext y
  simp only [ReaderB.divG, ReaderB.strain, ReaderA.divergence, ReaderA.frob, ReaderA.strain,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.add_apply, Fin.sum_univ_three, smul_eq_mul, Function.comp_apply]
  ring

theorem energyL_congr_left {Ω : Set X} (l m : Lp ℝ ∞ (volume.restrict Ω)) {lam mu : X → ℝ}
    (hl : (l : X → ℝ) =ᵐ[volume.restrict Ω] lam) (hm : (m : X → ℝ) =ᵐ[volume.restrict Ω] mu)
    {x x' y y' : Ambient Ω} (hx : derAmb x =ᵐ[volume.restrict Ω] derAmb x')
    (hy : derAmb y =ᵐ[volume.restrict Ω] derAmb y') :
    energyL Ω l m x y = energyL Ω l m x' y' := by
  rw [energyL_eq_pairing l m hl hm, energyL_eq_pairing l m hl hm,
    energyPairing_congr lam mu hx hy]

/-! ## A reader-B weak solution annihilates the closure of the test jets -/

theorem B_weakB {Ω : Set XB} (hG : ReaderB.GoodDomain Ω) {lam mu : XB → ℝ}
    (l m : Lp ℝ ∞ (volume.restrict (eB ⁻¹' Ω)))
    (hl : (l : X → ℝ) =ᵐ[volume.restrict (eB ⁻¹' Ω)] lam ∘ eB)
    (hm : (m : X → ℝ) =ᵐ[volume.restrict (eB ⁻¹' Ω)] mu ∘ eB) (u : ReaderB.H1Elt Ω)
    (hu : ∀ v : ReaderB.H1Elt Ω, ReaderB.ClosureTest Ω v.u v.G → ReaderB.Bform Ω lam mu u v = 0) :
    ∀ b ∈ closure (TestJets (eB ⁻¹' Ω)), energyL _ l m (ambE u) b = 0 := by
  intro b hb
  let h : H1 (eB ⁻¹' Ω) := ⟨b, closure_mono (testJets_subset_smoothJets _) hb⟩
  obtain ⟨v, hvu, hvG⟩ := frozenH1_H1EltB Ω hG h
  have hct : ReaderB.ClosureTest Ω v.u v.G := by
    rw [hvu, hvG]; exact closureTest_of_zeroTrace hG h hb
  have h0 := hu v hct
  rw [Bform_eq_pairing] at h0
  rw [energyL_eq_pairing l m hl hm]
  rw [← h0]
  refine energyPairing_congr _ _ (derAmb_ambB u.u_L2 u.G_L2) ?_
  refine ae_of_all _ fun y => ?_
  rw [hvG]
  ext i j
  simp only [derAmb, derB, Matrix.of_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-! ## Sums of reader-B `H¹` elements -/

theorem integrable_mul_testB {Ω : Set XB} {g : XB → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    {c : XB → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun x => g x * c x) (volume.restrict Ω) := by
  have hc2 : MemLp c 2 (volume.restrict Ω) := (hc.memLp_of_hasCompactSupport hcs).restrict Ω
  exact hg.integrable_mul hc2

noncomputable def addB {Ω : Set XB} (a b : ReaderB.H1Elt Ω) : ReaderB.H1Elt Ω where
  u := fun x => a.u x + b.u x
  G := fun x => a.G x + b.G x
  u_L2 := fun i => by
    have e : (fun x => (a.u x + b.u x) i) = fun x => a.u x i + b.u x i := by funext x; simp
    rw [e]; exact (a.u_L2 i).add (b.u_L2 i)
  G_L2 := fun i j => by
    have e : (fun x => (a.G x + b.G x) i j) = fun x => a.G x i j + b.G x i j := by
      funext x; simp
    rw [e]; exact (a.G_L2 i j).add (b.G_L2 i j)
  weak := fun φ hφ i j => by
    have hcφ : Continuous φ := hφ.1.continuous
    have hcdφ : Continuous fun x => ReaderB.pdv φ j x :=
      (smooth_continuous_fderiv'' hφ.1).clm_apply continuous_const
    have hcsd : HasCompactSupport fun x => ReaderB.pdv φ j x := hφ.2.1.fderiv_apply (𝕜 := ℝ) _
    have i1 := integrable_mul_testB (a.u_L2 i) hcdφ hcsd
    have i2 := integrable_mul_testB (b.u_L2 i) hcdφ hcsd
    have i3 := integrable_mul_testB (a.G_L2 i j) hcφ hφ.2.1
    have i4 := integrable_mul_testB (b.G_L2 i j) hcφ hφ.2.1
    have l1 : ∫ x in Ω, (a.u x + b.u x) i * ReaderB.pdv φ j x =
        (∫ x in Ω, a.u x i * ReaderB.pdv φ j x) + ∫ x in Ω, b.u x i * ReaderB.pdv φ j x := by
      rw [← integral_add i1 i2]
      congr 1; funext x; simp [add_mul]
    have l2 : ∫ x in Ω, (a.G x + b.G x) i j * φ x =
        (∫ x in Ω, a.G x i j * φ x) + ∫ x in Ω, b.G x i j * φ x := by
      rw [← integral_add i3 i4]
      congr 1; funext x; simp [add_mul]
    rw [l1, l2, a.weak φ hφ i j, b.weak φ hφ i j]
    ring

/-! ## The claim -/

/-- **Reader B, existence and a.e. uniqueness of `u_f`** (paper lines 54-55), outright. -/
theorem closure_B_exists_unique : type_of% @ReaderB.readingExistsUnique := by
  intro Ω hG lam mu hA w
  have hΩ : Domain (eB ⁻¹' Ω) := bridgeB_domain Ω hG
  obtain ⟨⟨g, hg, hge⟩, ⟨k, hk, hke⟩, hpos⟩ := hA
  have haF : Admissible (eB ⁻¹' Ω) (g ∘ eB) (k ∘ eB) := admissibleB_frozen hg hk hge hke hpos
  obtain ⟨l, m, hl0, hm0⟩ := coeffs_Linf hΩ haF
  have hΩm : MeasurableSet (eB ⁻¹' Ω) := hΩ.1.measurableSet
  have hl : (l : X → ℝ) =ᵐ[volume.restrict (eB ⁻¹' Ω)] lam ∘ eB := by
    filter_upwards [hl0, ae_restrict_mem hΩm] with y h1 h2
    rw [h1]; exact hge _ (subset_closure h2)
  have hm : (m : X → ℝ) =ᵐ[volume.restrict (eB ⁻¹' Ω)] mu ∘ eB := by
    filter_upwards [hm0, ae_restrict_mem hΩm] with y h1 h2
    rw [h1]; exact hke _ (subset_closure h2)
  obtain ⟨c, hc, hcoer⟩ := coercive hΩ haF l m hl0 hm0
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hzZ, hz⟩ := ambientLaxMilgram _ (energyL _ l m) c hc hcoer
      (-(energyL _ l m (ambE w)))
    let hz' : H1 (eB ⁻¹' Ω) := ⟨z, closure_mono (testJets_subset_smoothJets _) hzZ⟩
    obtain ⟨az, hazu, hazG⟩ := frozenH1_H1EltB Ω hG hz'
    refine ⟨addB w az, ?_, fun v hv => ?_⟩
    · have e1 : (fun x => (addB w az).u x - w.u x) = funB hz' := by
        funext x; simp only [addB, add_sub_cancel_left, hazu]
      have e2 : (fun x => (addB w az).G x - w.G x) = derB hz' := by
        funext x; simp only [addB, add_sub_cancel_left, hazG]
      rw [e1, e2]
      exact closureTest_of_zeroTrace hG hz' hzZ
    · have hvZ := ambB_mem_closure v.u_L2 v.G_L2 hv
      have hder : derAmb (ambE (addB w az)) =ᵐ[volume.restrict (eB ⁻¹' Ω)]
          derAmb (ambE w + z) := by
        have hall : ∀ᵐ y ∂(volume.restrict (eB ⁻¹' Ω)), ∀ j,
            (((ambE w + z).2 j : Lp V 2 _) : X → V) y = ((ambE w).2 j : X → V) y + (z.2 j : X → V) y :=
          ae_all_iff.2 fun j => Lp.coeFn_add _ _
        filter_upwards [hall, derAmb_ambB (addB w az).u_L2 (addB w az).G_L2,
          derAmb_ambB w.u_L2 w.G_L2] with y hy h1 h2
        ext i j
        have h1' : derAmb (ambE (addB w az)) y i j = (addB w az).G (eB y) i j := by
          show derAmb (ambB (addB w az).u_L2 (addB w az).G_L2) y i j = _
          rw [h1]
        have h2' : ((ambE w).2 j : X → V) y i = w.G (eB y) i j := by
          have := congrFun (congrFun h2 i) j
          exact this
        have h3 : (addB w az).G (eB y) i j = w.G (eB y) i j + az.G (eB y) i j := rfl
        have h4 : az.G (eB y) i j = (z.2 j : X → V) y i := by
          rw [hazG, derB_eB]
        have h5 : derAmb (ambE w + z) y i j = ((ambE w + z).2 j : X → V) y i := rfl
        rw [h1', h3, h4, h5, hy j, PiLp.add_apply, h2']
      have h0 : energyL _ l m (ambE w + z) (ambE v) = 0 := by
        rw [map_add, ContinuousLinearMap.add_apply, hz (ambE v) hvZ]
        simp
      calc ReaderB.Bform Ω lam mu (addB w az) v
          = energyL _ l m (ambE (addB w az)) (ambE v) := by
            rw [Bform_eq_pairing, energyL_eq_pairing l m hl hm]
            exact (energyPairing_congr _ _ (derAmb_ambB (addB w az).u_L2 (addB w az).G_L2)
              (derAmb_ambB v.u_L2 v.G_L2)).symm
        _ = energyL _ l m (ambE w + z) (ambE v) :=
            energyL_congr_left l m hl hm hder Filter.EventuallyEq.rfl
        _ = 0 := h0
  · intro u u' hu hu'
    have hab : ∀ i, MemLp (fun x => (fun x => u.u x - w.u x) x i) 2 (volume.restrict Ω) :=
      fun i => (u.u_L2 i).sub (w.u_L2 i)
    have hAB : ∀ i j, MemLp (fun x => (fun x => u.G x - w.G x) x i j) 2 (volume.restrict Ω) :=
      fun i j => (u.G_L2 i j).sub (w.G_L2 i j)
    have hab' : ∀ i, MemLp (fun x => (fun x => u'.u x - w.u x) x i) 2 (volume.restrict Ω) :=
      fun i => (u'.u_L2 i).sub (w.u_L2 i)
    have hAB' : ∀ i j, MemLp (fun x => (fun x => u'.G x - w.G x) x i j) 2 (volume.restrict Ω) :=
      fun i j => (u'.G_L2 i j).sub (w.G_L2 i j)
    have h1 := ambB_mem_closure hab hAB hu.1
    have h2 := ambB_mem_closure hab' hAB' hu'.1
    have heq : ambB hab hAB - ambB hab' hAB' = ambE u - ambE u' := by
      rw [ambB_sub u.u_L2 u.G_L2 w.u_L2 w.G_L2 hab hAB, ambB_sub u'.u_L2 u'.G_L2 w.u_L2 w.G_L2 hab' hAB']
      simp only [ambE]
      abel
    have hZ : ambE u - ambE u' ∈ closure (TestJets (eB ⁻¹' Ω)) := by
      rw [← heq]
      exact ((testJetsSubmodule _).topologicalClosure).sub_mem h1 h2
    have hBa : energyL _ l m (ambE u - ambE u') (ambE u - ambE u') = 0 := by
      have e := B_weakB hG l m hl hm u hu.2 _ hZ
      have e' := B_weakB hG l m hl hm u' hu'.2 _ hZ
      rw [map_sub (energyL _ l m) (ambE u) (ambE u'), ContinuousLinearMap.sub_apply, e, e',
        sub_zero]
    have hle := hcoer _ hZ
    rw [hBa] at hle
    obtain ⟨ha1, ha2⟩ := coercive_zero hc hle
    have hfst : (ambE u).1 = (ambE u').1 := sub_eq_zero.1 ha1
    have hsnd : (ambE u).2 = (ambE u').2 := funext fun j => sub_eq_zero.1 (ha2 j)
    refine ⟨?_, ?_⟩
    · have e1 := ambB_fst u.u_L2 u.G_L2
      have e2 := ambB_fst u'.u_L2 u'.G_L2
      have hf : (ambB u.u_L2 u.G_L2).1 = (ambB u'.u_L2 u'.G_L2).1 := hfst
      rw [hf] at e1
      have e3 : trU u.u =ᵐ[volume.restrict (eB ⁻¹' Ω)] trU u'.u := e1.symm.trans e2
      have e4 := (mpS Ω).quasiMeasurePreserving.ae_eq_comp e3
      filter_upwards [e4] with x hx
      have hx' : eB.symm (u.u (eB (eB.symm x))) = eB.symm (u'.u (eB (eB.symm x))) := hx
      simp only [ContinuousLinearEquiv.apply_symm_apply] at hx'
      exact eB.symm.injective hx'
    · have e1 := derAmb_ambB u.u_L2 u.G_L2
      have e2 := derAmb_ambB u'.u_L2 u'.G_L2
      have e3 : derAmb (ambB u.u_L2 u.G_L2) = derAmb (ambB u'.u_L2 u'.G_L2) := by
        funext y
        have hs : (ambB u.u_L2 u.G_L2).2 = (ambB u'.u_L2 u'.G_L2).2 := hsnd
        simp only [derAmb, hs]
      rw [e3] at e1
      have e4 := (mpS Ω).quasiMeasurePreserving.ae_eq_comp (e1.symm.trans e2)
      filter_upwards [e4] with x hx
      have hx' : u.G (eB (eB.symm x)) = u'.G (eB (eB.symm x)) := hx
      simp only [ContinuousLinearEquiv.apply_symm_apply] at hx'
      exact hx'

end ClosureElasticity.WellPosedB

#print axioms ClosureElasticity.WellPosedB.closure_B_exists_unique
