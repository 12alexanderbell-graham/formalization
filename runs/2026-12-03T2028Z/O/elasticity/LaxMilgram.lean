import Closure.ElasticityPoincare

/-!
# Lax–Milgram on the frozen zero-trace space (run 2026-12-03T2028Z, target O, family O140)

`ambientLaxMilgram : AmbientLaxMilgram`: the zero-trace set is a closed submodule of `Ambient Ω`;
`Ambient Ω` is identified (as a topological vector space) with the Hilbert space
`WithLp 2 (Lp × PiLp 2 (Fin 3 → Lp))`, whose squared norm is `‖a.1‖² + ∑ⱼ ‖a.2 j‖²`; Mathlib's
Lax–Milgram (`IsCoercive.continuousLinearEquivOfBilin`) and Riesz (`InnerProductSpace.toDual`) on
the closed subspace give the solution.
-/

namespace ClosureElasticity.LaxMilgramProof

open MeasureTheory Set OAI.Elasticity ClosureElasticity.DNBridges ClosureElasticity.SobolevA
  ClosureElasticity.Dirichlet ClosureElasticity.LaxMilgramRed
open scoped InnerProductSpace ENNReal

/-! ## Abstract Lax–Milgram on a closed subspace -/

theorem laxMilgram_subspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : Submodule ℝ H) (hK : IsClosed (K : Set H))
    (B : H →L[ℝ] H →L[ℝ] ℝ) (c : ℝ) (hc : 0 < c) (hcoer : ∀ x ∈ K, c * ‖x‖ ^ 2 ≤ B x x)
    (ℓ : H →L[ℝ] ℝ) : ∃ w ∈ K, ∀ φ ∈ K, B w φ = ℓ φ := by
  haveI : CompleteSpace K := hK.completeSpace_coe
  let BK : K →L[ℝ] K →L[ℝ] ℝ := B.bilinearComp K.subtypeL K.subtypeL
  have hBK : IsCoercive BK := by
    refine ⟨c, hc, fun u => ?_⟩
    have h := hcoer u u.2
    have hn : ‖u‖ = ‖(u : H)‖ := rfl
    show c * ‖u‖ * ‖u‖ ≤ B u u
    rw [hn, mul_assoc, ← sq]
    exact h
  let r : K := (InnerProductSpace.toDual ℝ K).symm (ℓ.comp K.subtypeL)
  let w : K := hBK.continuousLinearEquivOfBilin.symm r
  refine ⟨w, w.2, fun φ hφ => ?_⟩
  have h1 := hBK.continuousLinearEquivOfBilin_apply w ⟨φ, hφ⟩
  rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply] at h1
  exact h1.symm

/-! ## The zero-trace set is a closed submodule -/

theorem coordDeriv_smul {f : X → V} (hf : Differentiable ℝ f) (c : ℝ) (i : Fin 3) :
    coordDeriv (c • f) i = c • coordDeriv f i := by
  funext x
  simp only [coordDeriv, Pi.smul_apply]
  rw [((hf x).hasFDerivAt.const_smul c).fderiv]
  rfl

theorem testJets_smul {Ω : Set X} (c : ℝ) {a : Ambient Ω} (ha : a ∈ TestJets Ω) :
    c • a ∈ TestJets Ω := by
  obtain ⟨f, hf, hd, hfs, hfc, hft, ha1, ha2⟩ := ha
  have hfd := smooth_differentiable'' hfs
  have hsupp : Function.support (c • f) ⊆ Function.support f := fun x hx h => by
    apply hx
    show c • f x = 0
    rw [h, smul_zero]
  have hd' : ∀ i, MemLp (coordDeriv (c • f) i) 2 (volume.restrict Ω) := fun i => by
    rw [coordDeriv_smul hfd]; exact (hd i).const_smul c
  have hfs' : ContDiff ℝ (⊤ : ℕ∞) (c • f) := hfs.const_smul c
  have hft0 : tsupport (c • f) ⊆ tsupport f := closure_mono hsupp
  have hfc' : HasCompactSupport (c • f) :=
    IsCompact.of_isClosed_subset hfc isClosed_closure hft0
  have hft' : tsupport (c • f) ⊆ Ω := hft0.trans hft
  have hf' : MemLp (c • f) 2 (volume.restrict Ω) := hf.const_smul c
  refine ⟨c • f, hf', hd', hfs', hfc', hft', ?_, ?_⟩
  · show c • a.1 = _
    rw [ha1]
    exact (MemLp.toLp_const_smul c hf).symm
  · show c • a.2 = _
    rw [ha2]
    funext i
    rw [Pi.smul_apply]
    refine (MemLp.toLp_const_smul c (hd i)).symm.trans ?_
    exact MemLp.toLp_congr _ _ (by rw [coordDeriv_smul hfd])

/-- The test jets form a submodule. -/
def testJetsSubmodule (Ω : Set X) : Submodule ℝ (Ambient Ω) where
  carrier := TestJets Ω
  add_mem' := (testJetsSubgroup Ω).add_mem
  zero_mem' := (testJetsSubgroup Ω).zero_mem
  smul_mem' := fun c _ ha => testJets_smul c ha

/-! ## The `ℓ²` Hilbert structure on `Ambient Ω` -/

/-- The Hilbert space `L² × ℓ²(Fin 3; L²)`. -/
abbrev HS (Ω : Set X) :=
  WithLp 2 (Lp V 2 (volume.restrict Ω) × PiLp 2 (fun _ : Fin 3 => Lp V 2 (volume.restrict Ω)))

noncomputable def ofH (Ω : Set X) : HS Ω →L[ℝ] Ambient Ω :=
  ((ContinuousLinearMap.id ℝ (Lp V 2 (volume.restrict Ω))).prodMap
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 => Lp V 2 (volume.restrict Ω))).toContinuousLinearMap).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp V 2 (volume.restrict Ω))
      (PiLp 2 (fun _ : Fin 3 => Lp V 2 (volume.restrict Ω)))).toContinuousLinearMap

def toH {Ω : Set X} (a : Ambient Ω) : HS Ω := WithLp.toLp 2 (a.1, WithLp.toLp 2 a.2)

theorem ofH_toH {Ω : Set X} (a : Ambient Ω) : ofH Ω (toH a) = a := rfl

theorem norm_sq_HS {Ω : Set X} (x : HS Ω) :
    ‖x‖ ^ 2 = ‖(ofH Ω x).1‖ ^ 2 + ∑ j, ‖(ofH Ω x).2 j‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl

theorem ambientLaxMilgram : AmbientLaxMilgram := by
  intro Ω B c hc hcoer ℓ
  let Z : Submodule ℝ (Ambient Ω) := (testJetsSubmodule Ω).topologicalClosure
  have hZ : (Z : Set (Ambient Ω)) = closure (TestJets Ω) := rfl
  let K : Submodule ℝ (HS Ω) := Z.comap (ofH Ω : HS Ω →ₗ[ℝ] Ambient Ω)
  have hK : IsClosed (K : Set (HS Ω)) := isClosed_closure.preimage (ofH Ω).continuous
  have hcoerK : ∀ x ∈ K, c * ‖x‖ ^ 2 ≤ B.bilinearComp (ofH Ω) (ofH Ω) x x := by
    intro x hx
    rw [norm_sq_HS]
    exact hcoer _ hx
  obtain ⟨w, hwK, hw⟩ := laxMilgram_subspace K hK (B.bilinearComp (ofH Ω) (ofH Ω)) c hc hcoerK
    (ℓ.comp (ofH Ω))
  refine ⟨ofH Ω w, hwK, fun φ hφ => ?_⟩
  have h := hw (toH φ) (show ofH Ω (toH φ) ∈ closure (TestJets Ω) from hφ)
  simpa [ofH_toH] using h

/-! ## The energy as a continuous bilinear form -/

section Energy

variable (Ω : Set X)

local notation "μΩ" => volume.restrict Ω

/-- `a ↦ (∂ⱼ a)ᵢ ∈ L²(Ω)`. -/
noncomputable def cmp (i j : Fin 3) : Ambient Ω →L[ℝ] Lp ℝ 2 μΩ :=
  ((EuclideanSpace.proj i : V →L[ℝ] ℝ).compLpL 2 μΩ).comp
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))

noncomputable def divL : Ambient Ω →L[ℝ] Lp ℝ 2 μΩ := cmp Ω 0 0 + cmp Ω 1 1 + cmp Ω 2 2

noncomputable def EL (i j : Fin 3) : Ambient Ω →L[ℝ] Lp ℝ 2 μΩ :=
  (1 / 2 : ℝ) • (cmp Ω i j + cmp Ω j i)

/-- Multiplication by an `L^∞` coefficient on `L²`. -/
noncomputable def mulL (c : Lp ℝ ∞ μΩ) : Lp ℝ 2 μΩ →L[ℝ] Lp ℝ 2 μΩ :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL μΩ 2 ∞ 2).flip c

noncomputable def energyL (l m : Lp ℝ ∞ μΩ) : Ambient Ω →L[ℝ] Ambient Ω →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((mulL Ω l).comp (divL Ω)) (divL Ω) +
    (2 : ℝ) • ∑ i, ∑ j, (innerSL ℝ).bilinearComp ((mulL Ω m).comp (EL Ω i j)) (EL Ω i j)

variable {Ω}

theorem cmp_ae (i j : Fin 3) (a : Ambient Ω) :
    (cmp Ω i j a : X → ℝ) =ᵐ[μΩ] fun x => (a.2 j x) i :=
  (EuclideanSpace.proj i : V →L[ℝ] ℝ).coeFn_compLpL (a.2 j)

theorem divL_ae (a : Ambient Ω) :
    (divL Ω a : X → ℝ) =ᵐ[μΩ] fun x => ∑ i, (a.2 i x) i := by
  have h1 := Lp.coeFn_add (cmp Ω 0 0 a + cmp Ω 1 1 a) (cmp Ω 2 2 a)
  have h2 := Lp.coeFn_add (cmp Ω 0 0 a) (cmp Ω 1 1 a)
  filter_upwards [h1, h2, cmp_ae 0 0 a, cmp_ae 1 1 a, cmp_ae 2 2 a] with x e1 e2 e3 e4 e5
  have : divL Ω a = cmp Ω 0 0 a + cmp Ω 1 1 a + cmp Ω 2 2 a := rfl
  rw [this, e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, e5, Fin.sum_univ_three]

theorem EL_ae (i j : Fin 3) (a : Ambient Ω) :
    (EL Ω i j a : X → ℝ) =ᵐ[μΩ] fun x => ((a.2 j x) i + (a.2 i x) j) / 2 := by
  have h0 : EL Ω i j a = (1 / 2 : ℝ) • (cmp Ω i j a + cmp Ω j i a) := rfl
  have h1 := Lp.coeFn_smul (1 / 2 : ℝ) (cmp Ω i j a + cmp Ω j i a)
  have h2 := Lp.coeFn_add (cmp Ω i j a) (cmp Ω j i a)
  filter_upwards [h1, h2, cmp_ae i j a, cmp_ae j i a] with x e1 e2 e3 e4
  rw [h0, e1, Pi.smul_apply, e2, Pi.add_apply, e3, e4, smul_eq_mul]
  ring

theorem mulL_ae (c : Lp ℝ ∞ μΩ) (f : Lp ℝ 2 μΩ) :
    (mulL Ω c f : X → ℝ) =ᵐ[μΩ] fun x => f x * c x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) f c

theorem inner_mulL (c : Lp ℝ ∞ μΩ) (f g : Lp ℝ 2 μΩ) :
    ⟪mulL Ω c f, g⟫_ℝ = ∫ x in Ω, c x * f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulL_ae c f] with x hx
  rw [hx]
  first
  | (simp only [inner, star_trivial, RCLike.re_to_real]; ring)
  | (simp [inner]; ring)
  | (simp only [inner, conj_trivial]; ring)

theorem integrable_inner_mulL (c : Lp ℝ ∞ μΩ) (f g : Lp ℝ 2 μΩ) :
    Integrable (fun x => c x * f x * g x) μΩ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (mulL Ω c f) g).congr ?_
  filter_upwards [mulL_ae c f] with x hx
  rw [hx]
  first
  | (simp only [inner, star_trivial, RCLike.re_to_real]; ring)
  | (simp [inner]; ring)
  | (simp only [inner, conj_trivial]; ring)

theorem energyL_eq (l m : Lp ℝ ∞ μΩ) {lam mu : X → ℝ} (hl : (l : X → ℝ) =ᵐ[μΩ] lam)
    (hm : (m : X → ℝ) =ᵐ[μΩ] mu) (u v : H1 Ω) :
    energy Ω lam mu u v = energyL Ω l m u.val v.val := by
  have hA : (innerSL ℝ).bilinearComp ((mulL Ω l).comp (divL Ω)) (divL Ω) u.val v.val =
      ∫ x in Ω, l x * divL Ω u.val x * divL Ω v.val x := by
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    first
    | exact inner_mulL l _ _
    | (rw [innerSL_apply]; exact inner_mulL l _ _)
  have hS : ∀ i j, (innerSL ℝ).bilinearComp ((mulL Ω m).comp (EL Ω i j)) (EL Ω i j) u.val v.val =
      ∫ x in Ω, m x * EL Ω i j u.val x * EL Ω i j v.val x := by
    intro i j
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    first
    | exact inner_mulL m _ _
    | (rw [innerSL_apply]; exact inner_mulL m _ _)
  have hE : energyL Ω l m u.val v.val =
      (∫ x in Ω, l x * divL Ω u.val x * divL Ω v.val x) +
        2 * ∑ i, ∑ j, ∫ x in Ω, m x * EL Ω i j u.val x * EL Ω i j v.val x := by
    simp only [energyL, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_eq_mul]
    rw [hA]
    congr 2
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hS i j
  rw [hE]
  have iA := integrable_inner_mulL l (divL Ω u.val) (divL Ω v.val)
  have iS : ∀ i j, Integrable (fun x => m x * EL Ω i j u.val x * EL Ω i j v.val x) μΩ :=
    fun i j => integrable_inner_mulL m _ _
  have hsum : ∀ i, ∫ x in Ω, ∑ j, m x * EL Ω i j u.val x * EL Ω i j v.val x =
      ∑ j, ∫ x in Ω, m x * EL Ω i j u.val x * EL Ω i j v.val x :=
    fun i => integral_finset_sum _ fun j _ => iS i j
  rw [← Finset.sum_congr rfl fun i _ => hsum i]
  rw [← integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iS i j]
  rw [← integral_const_mul, ← integral_add iA
    ((integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iS i j).const_mul 2)]
  unfold energy
  refine integral_congr_ae ?_
  have hEall : ∀ᵐ x ∂μΩ, ∀ i j, EL Ω i j u.val x = strain Ω u x i j ∧
      EL Ω i j v.val x = strain Ω v x i j := by
    have hu : ∀ᵐ x ∂μΩ, ∀ i j, EL Ω i j u.val x = ((u.val.2 j x) i + (u.val.2 i x) j) / 2 :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => EL_ae i j u.val
    have hv : ∀ᵐ x ∂μΩ, ∀ i j, EL Ω i j v.val x = ((v.val.2 j x) i + (v.val.2 i x) j) / 2 :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => EL_ae i j v.val
    filter_upwards [hu, hv] with x h1 h2 i j
    exact ⟨h1 i j, h2 i j⟩
  filter_upwards [hl, hm, divL_ae u.val, divL_ae v.val, hEall] with x e1 e2 e3 e4 e5
  try simp only [Pi.add_apply]
  rw [e1, e2, e3, e4]
  have e6 : ∀ i j, mu x * EL Ω i j u.val x * EL Ω i j v.val x =
      mu x * (strain Ω u x i j * strain Ω v x i j) := fun i j => by
    rw [(e5 i j).1, (e5 i j).2]; ring
  simp only [e6, ← Finset.mul_sum]
  simp only [div]
  ring

end Energy

theorem energyBilinear : EnergyBilinear := by
  intro Ω hΩ lam mu ha
  obtain ⟨-, ⟨L, hL⟩, ⟨M, hM⟩⟩ := coeff_bounds hΩ ha
  have hΩm : MeasurableSet Ω := hΩ.1.measurableSet
  have hl : ContinuousOn lam Ω := (continuousOn_of_smoothUpTo ha.1).mono subset_closure
  have hm : ContinuousOn mu Ω := (continuousOn_of_smoothUpTo ha.2.1).mono subset_closure
  have hlb : ∀ᵐ x ∂(volume.restrict Ω), ‖lam x‖ ≤ L := by
    filter_upwards [ae_restrict_mem hΩm] with x hx
    exact (Real.norm_eq_abs _).le.trans (hL x hx)
  have hmb : ∀ᵐ x ∂(volume.restrict Ω), ‖mu x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hΩm] with x hx
    exact (Real.norm_eq_abs _).le.trans (hM x hx)
  have hlm : MemLp lam ∞ (volume.restrict Ω) :=
    memLp_top_of_bound (hl.aestronglyMeasurable hΩm) L hlb
  have hmm : MemLp mu ∞ (volume.restrict Ω) :=
    memLp_top_of_bound (hm.aestronglyMeasurable hΩm) M hmb
  exact ⟨energyL Ω (hlm.toLp lam) (hmm.toLp mu), fun u v =>
    energyL_eq _ _ hlm.coeFn_toLp hmm.coeFn_toLp u v⟩

end ClosureElasticity.LaxMilgramProof

open ClosureElasticity.LaxMilgramRed ClosureElasticity.LaxMilgramProof in
/-- The frozen Dirichlet problem is solvable (Lax–Milgram + Korn + Poincaré). -/
theorem dirichletSolvable : ClosureElasticity.DirichletSolvable :=
  dirichletSolvable_of_laxMilgram (frozenLaxMilgram_of energyBilinear ambientLaxMilgram)

open ClosureElasticity.LaxMilgramProof in
theorem readingA_main_full : type_of% @ReaderA.reading_thm_main :=
  readingA_main_of_E_AL energyBilinear ambientLaxMilgram

open ClosureElasticity.LaxMilgramProof in
theorem readingA_abstract_full : type_of% @ReaderA.reading_abstract :=
  readingA_abstract_of_E_AL energyBilinear ambientLaxMilgram

open ClosureElasticity.LaxMilgramProof in
theorem readingB_main_full : type_of% @ReaderB.readingMain :=
  readingB_main_of_E_AL energyBilinear ambientLaxMilgram

open ClosureElasticity.LaxMilgramProof in
theorem readingB_abstract_full : type_of% @ReaderB.readingAbstract :=
  readingB_abstract_of_E_AL energyBilinear ambientLaxMilgram

#print axioms ClosureElasticity.LaxMilgramProof.ambientLaxMilgram
#print axioms ClosureElasticity.LaxMilgramProof.energyBilinear
#print axioms dirichletSolvable
#print axioms readingA_main_full
#print axioms readingA_abstract_full
#print axioms readingB_main_full
#print axioms readingB_abstract_full
