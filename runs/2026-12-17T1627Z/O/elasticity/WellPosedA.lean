import Closure.ElasticityLaxMilgram

/-!
# O140, reader A: well-posedness and extension independence (run 2026-12-17T1627Z)

Closes `ReaderA.reading_exists_unique_solution` and `ReaderA.reading_pairing_indep_extension` outright
(no named facts), on top of the elasticity infrastructure of runs 2026-12-03T0628Z / 2026-12-03T2028Z
(`Closure.Elasticity*`, all on the manifest line O-elasticity): the domain bridge `bridgeA_domain`,
`frozenH1_IsH1A`, `frozenSameTrace_IsH10A`, the bounded energy form `energyL`, `ambientLaxMilgram`,
`zeroTraceKorn`, `zeroTracePoincare`, `energy_coercive_strain`.

Plan (adjudication `runs/2026-12-12T0628Z/adjudication/O140.md`, sketches 1 and 2):
* a reader-A `H¹` pair `(f, Df)` gives an element `ambA` of the frozen ambient space `L² × (L²)³`;
* the bounded form `B = energyL Ω λ μ` on the ambient space equals reader A's `energyPairing` on the
  Jacobians, for every ambient pair (not only frozen `H1` elements);
* a reader-A weak solution `u` gives `B (ambA u) φ = 0` for every frozen test jet, hence (continuity) on
  the closure of the test jets; reader A's `H¹₀` lies in that closure;
* existence: Lax–Milgram on the closure of the test jets with right side `-B (ambA F)`;
  uniqueness: the difference `a` of two solutions lies in the closure and `B a a = 0`, so `a = 0` by
  coercivity (Korn + Poincaré, as in `dirichletSolvable_of`);
* extension independence: `B (ambA u) (ambA G - ambA G') = 0` since `ambA G - ambA G'` lies in the closure.
No Meyers–Serrin: `F` is never put into the frozen `H1`.
-/

namespace ClosureElasticity.WellPosedA

open MeasureTheory Set Filter Topology OAI.Elasticity ClosureElasticity.DNBridges
  ClosureElasticity.SobolevA ClosureElasticity.Dirichlet ClosureElasticity.LaxMilgramRed
  ClosureElasticity.LaxMilgramProof
open scoped InnerProductSpace ENNReal

/-! ## Reader-A pairs as ambient elements -/

/-- Column `j` of a reader-A Jacobian, as a vector field (`(colA Df j x) i = Df x i j`). -/
noncomputable def colA (Df : X → ReaderA.M3) (j : Fin 3) (x : X) : V :=
  ∑ i, Df x i j • EuclideanSpace.single i (1 : ℝ)

theorem colA_apply (Df : X → ReaderA.M3) (j : Fin 3) (x : X) (i : Fin 3) :
    colA Df j x i = Df x i j := by
  simp [colA, Pi.single_apply, mul_ite]

theorem expand (v : V) : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Pi.single_apply, mul_ite]

theorem memLp_smul_vec {Ω : Set X} {g : X → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) (c : V) :
    MemLp (fun x => g x • c) 2 (volume.restrict Ω) := by
  have h := (ContinuousLinearMap.toSpanSingleton ℝ c).comp_memLp' hg
  convert h using 1
  funext x
  simp [ContinuousLinearMap.toSpanSingleton_apply]

theorem memLp_of_coords {Ω : Set X} {f : X → V} (h : ∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) :
    MemLp f 2 (volume.restrict Ω) := by
  have e : f = fun x => ∑ i, f x i • EuclideanSpace.single i (1 : ℝ) := by
    funext x; exact expand (f x)
  rw [e]
  exact memLp_finset_sum _ fun i _ => memLp_smul_vec (h i) _

theorem memLp_colA {Ω : Set X} {Df : X → ReaderA.M3}
    (h : ∀ i j, MemLp (fun x => Df x i j) 2 (volume.restrict Ω)) (j : Fin 3) :
    MemLp (colA Df j) 2 (volume.restrict Ω) :=
  memLp_of_coords fun i => by
    have e : (fun x => colA Df j x i) = fun x => Df x i j := by funext x; exact colA_apply Df j x i
    rw [e]; exact h i j

/-- The ambient element of a reader-A `H¹` pair. -/
noncomputable def ambA {Ω : Set X} {f : X → V} {Df : X → ReaderA.M3} (h : ReaderA.IsH1 Ω f Df) :
    Ambient Ω :=
  ((memLp_of_coords h.1).toLp f, fun j => (memLp_colA h.2.1 j).toLp (colA Df j))

/-- Reader A's Jacobian of an ambient element. -/
noncomputable def derAmb {Ω : Set X} (a : Ambient Ω) : X → ReaderA.M3 :=
  fun x => Matrix.of fun i j => a.2 j x i

theorem ambA_fst {Ω : Set X} {f : X → V} {Df : X → ReaderA.M3} (h : ReaderA.IsH1 Ω f Df) :
    ((ambA h).1 : X → V) =ᵐ[volume.restrict Ω] f :=
  (memLp_of_coords h.1).coeFn_toLp

theorem derAmb_ambA {Ω : Set X} {f : X → V} {Df : X → ReaderA.M3} (h : ReaderA.IsH1 Ω f Df) :
    derAmb (ambA h) =ᵐ[volume.restrict Ω] Df := by
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ j, ((ambA h).2 j : X → V) x = colA Df j x :=
    ae_all_iff.2 fun j => (memLp_colA h.2.1 j).coeFn_toLp
  filter_upwards [hall] with x hx
  ext i j
  simp only [derAmb, Matrix.of_apply, hx j, colA_apply]

/-! ## The bounded energy form is reader A's pairing on every ambient pair -/

/-- Pointwise: `σ_{l,m}(A) : J = l tr A tr J + 2 m e(A) : e(J)`. -/
theorem frob_stress_eq (l m : ℝ) (A J : ReaderA.M3) :
    ReaderA.frob (ReaderA.stress l m A) J =
      l * ReaderA.divergence A * ReaderA.divergence J +
        2 * m * ReaderA.frob (ReaderA.strain A) (ReaderA.strain J) := by
  simp only [ReaderA.frob, ReaderA.stress, ReaderA.strain, ReaderA.divergence, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Fin.sum_univ_three, smul_eq_mul]
  simp
  ring

theorem energyPairing_congr {Ω : Set X} (lam mu : X → ℝ) {Du Du' Dv Dv' : X → ReaderA.M3}
    (hu : Du =ᵐ[volume.restrict Ω] Du') (hv : Dv =ᵐ[volume.restrict Ω] Dv') :
    ReaderA.energyPairing Ω lam mu Du Dv = ReaderA.energyPairing Ω lam mu Du' Dv' := by
  unfold ReaderA.energyPairing
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x h1 h2
  rw [h1, h2]

section Energy

variable {Ω : Set X}

local notation "μΩ" => volume.restrict Ω

theorem energyL_eq_pairing (l m : Lp ℝ ∞ μΩ) {lam mu : X → ℝ} (hl : (l : X → ℝ) =ᵐ[μΩ] lam)
    (hm : (m : X → ℝ) =ᵐ[μΩ] mu) (a b : Ambient Ω) :
    energyL Ω l m a b = ReaderA.energyPairing Ω lam mu (derAmb a) (derAmb b) := by
  have hA : (innerSL ℝ).bilinearComp ((mulL Ω l).comp (divL Ω)) (divL Ω) a b =
      ∫ x in Ω, l x * divL Ω a x * divL Ω b x := by
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    exact inner_mulL l _ _
  have hS : ∀ i j, (innerSL ℝ).bilinearComp ((mulL Ω m).comp (EL Ω i j)) (EL Ω i j) a b =
      ∫ x in Ω, m x * EL Ω i j a x * EL Ω i j b x := by
    intro i j
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    exact inner_mulL m _ _
  have hE : energyL Ω l m a b =
      (∫ x in Ω, l x * divL Ω a x * divL Ω b x) +
        2 * ∑ i, ∑ j, ∫ x in Ω, m x * EL Ω i j a x * EL Ω i j b x := by
    simp only [energyL, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_eq_mul]
    rw [hA]
    congr 2
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hS i j
  rw [hE]
  have iA := integrable_inner_mulL l (divL Ω a) (divL Ω b)
  have iS : ∀ i j, Integrable (fun x => m x * EL Ω i j a x * EL Ω i j b x) μΩ :=
    fun i j => integrable_inner_mulL m _ _
  have hsum : ∀ i, ∫ x in Ω, ∑ j, m x * EL Ω i j a x * EL Ω i j b x =
      ∑ j, ∫ x in Ω, m x * EL Ω i j a x * EL Ω i j b x :=
    fun i => integral_finset_sum _ fun j _ => iS i j
  rw [← Finset.sum_congr rfl fun i _ => hsum i]
  rw [← integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iS i j]
  rw [← integral_const_mul, ← integral_add iA
    ((integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iS i j).const_mul 2)]
  unfold ReaderA.energyPairing
  refine integral_congr_ae ?_
  have hEall : ∀ᵐ x ∂μΩ, ∀ i j, EL Ω i j a x = ((a.2 j x) i + (a.2 i x) j) / 2 ∧
      EL Ω i j b x = ((b.2 j x) i + (b.2 i x) j) / 2 := by
    have hu : ∀ᵐ x ∂μΩ, ∀ i j, EL Ω i j a x = ((a.2 j x) i + (a.2 i x) j) / 2 :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => EL_ae i j a
    have hv : ∀ᵐ x ∂μΩ, ∀ i j, EL Ω i j b x = ((b.2 j x) i + (b.2 i x) j) / 2 :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => EL_ae i j b
    filter_upwards [hu, hv] with x h1 h2 i j
    exact ⟨h1 i j, h2 i j⟩
  filter_upwards [hl, hm, divL_ae a, divL_ae b, hEall] with x e1 e2 e3 e4 e5
  try simp only [Pi.add_apply]
  rw [e1, e2, e3, e4]
  have e6 : ∀ i j, mu x * EL Ω i j a x * EL Ω i j b x =
      mu x * ((((a.2 j x) i + (a.2 i x) j) / 2) * (((b.2 j x) i + (b.2 i x) j) / 2)) :=
    fun i j => by rw [(e5 i j).1, (e5 i j).2]; ring
  simp only [e6]
  simp only [derAmb, ReaderA.frob, ReaderA.strain, ReaderA.divergence, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul]
  ring

end Energy

/-! ## Coefficients, coercivity -/

theorem coeffs_Linf {Ω : Set X} (hΩ : Domain Ω) {lam mu : X → ℝ} (ha : Admissible Ω lam mu) :
    ∃ l m : Lp ℝ ∞ (volume.restrict Ω), (l : X → ℝ) =ᵐ[volume.restrict Ω] lam ∧
      (m : X → ℝ) =ᵐ[volume.restrict Ω] mu := by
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
  exact ⟨hlm.toLp lam, hmm.toLp mu, hlm.coeFn_toLp, hmm.coeFn_toLp⟩

/-- Coercivity of the bounded form on the closure of the test jets (Korn + Poincaré), as in
`dirichletSolvable_of`. -/
theorem coercive {Ω : Set X} (hΩ : Domain Ω) {lam mu : X → ℝ} (ha : Admissible Ω lam mu)
    (l m : Lp ℝ ∞ (volume.restrict Ω)) (hl : (l : X → ℝ) =ᵐ[volume.restrict Ω] lam)
    (hm : (m : X → ℝ) =ᵐ[volume.restrict Ω] mu) :
    ∃ c > 0, ∀ a ∈ closure (TestJets Ω),
      c * (‖a.1‖ ^ 2 + ∑ j, ‖a.2 j‖ ^ 2) ≤ energyL Ω l m a a := by
  obtain ⟨C, hC⟩ := ClosureElasticity.Poincare.zeroTracePoincare Ω hΩ.2.2.1
  obtain ⟨c₀, hc₀, hcoer⟩ := energy_coercive_strain hΩ ha
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨c₀ / (2 * (C' + 1)), by positivity, fun a haZ => ?_⟩
  let w : H1 Ω := ⟨a, closure_mono (testJets_subset_smoothJets Ω) haZ⟩
  have hw : HasZeroTrace Ω w := haZ
  have hg : 0 ≤ gradSq w := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ‖w.val.1‖ ^ 2 ≤ C' * gradSq w :=
    (hC w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg)
  have h2 := zeroTraceKorn Ω w hw
  have h3 := hcoer w
  have hpos : 0 < c₀ / (2 * (C' + 1)) := by positivity
  have h4 : energy Ω lam mu w w = energyL Ω l m a a := energyL_eq l m hl hm w w
  have key : c₀ / (2 * (C' + 1)) * (‖w.val.1‖ ^ 2 + gradSq w) ≤ energy Ω lam mu w w :=
    calc c₀ / (2 * (C' + 1)) * (‖w.val.1‖ ^ 2 + gradSq w)
        ≤ c₀ / (2 * (C' + 1)) * ((C' + 1) * gradSq w) := by
          apply mul_le_mul_of_nonneg_left _ hpos.le; linarith
      _ = c₀ / 2 * gradSq w := by field_simp
      _ ≤ c₀ * strainSq w := by nlinarith
      _ ≤ energy Ω lam mu w w := h3
  rw [h4] at key
  exact key

/-! ## Test jets are reader-A test fields -/

theorem testJet_field {Ω : Set X} {b : Ambient Ω} (hb : b ∈ TestJets Ω) :
    ∃ φ : X → V, ReaderA.IsTestField Ω φ ∧ derAmb b =ᵐ[volume.restrict Ω] ReaderA.jac φ := by
  obtain ⟨f, hf, hd, hfs, hfc, hft, h1, h2⟩ := hb
  refine ⟨f, ⟨hfs, hfc, hft⟩, ?_⟩
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ j, (b.2 j : X → V) x = coordDeriv f j x :=
    ae_all_iff.2 fun j => by rw [h2]; exact (hd j).coeFn_toLp
  filter_upwards [hall] with x hx
  ext i j
  simp only [derAmb, Matrix.of_apply, hx j, coordDeriv, coordVector, ReaderA.jac]

/-- The frozen test jet of a reader-A test field. -/
theorem field_testJet {Ω : Set X} {φ : X → V} (hφ : ReaderA.IsTestField Ω φ) :
    ∃ b ∈ closure (TestJets Ω), derAmb b =ᵐ[volume.restrict Ω] ReaderA.jac φ := by
  obtain ⟨j, hj, -, h2⟩ := exists_testJet hφ.1 hφ.2.1 hφ.2.2
  refine ⟨j.val, hj, ?_⟩
  filter_upwards [ae_all_iff.2 h2] with x hx
  ext i k
  simp only [derAmb, Matrix.of_apply, hx k, coordDeriv, coordVector, ReaderA.jac]

/-! ## A reader-A weak solution annihilates the closure of the test jets -/

theorem B_weak {Ω : Set X} {lam mu : X → ℝ} (l m : Lp ℝ ∞ (volume.restrict Ω))
    (hl : (l : X → ℝ) =ᵐ[volume.restrict Ω] lam) (hm : (m : X → ℝ) =ᵐ[volume.restrict Ω] mu)
    {u : X → V} {Du : X → ReaderA.M3} (hu : ReaderA.IsWeakSol Ω lam mu u Du) :
    ∀ b ∈ closure (TestJets Ω), energyL Ω l m (ambA hu.1) b = 0 := by
  have hclosed : IsClosed {b : Ambient Ω | energyL Ω l m (ambA hu.1) b = 0} :=
    isClosed_eq (energyL Ω l m (ambA hu.1)).continuous continuous_const
  refine fun b hb => closure_minimal (fun b hb => ?_) hclosed hb
  obtain ⟨φ, hφ, hjac⟩ := testJet_field hb
  show energyL Ω l m (ambA hu.1) b = 0
  rw [energyL_eq_pairing l m hl hm, energyPairing_congr lam mu (derAmb_ambA hu.1) hjac]
  have h0 := hu.2 φ hφ
  rw [← h0]
  unfold ReaderA.energyPairing
  congr 1
  funext x
  rw [frob_stress_eq]

/-! ## Reader A's `H¹₀` lies in the closure of the test jets -/

theorem norm_lt_of_lintegral {Ω : Set X} (g : Lp V 2 (volume.restrict Ω)) (F : X → ℝ)
    (hF : ∀ᵐ x ∂(volume.restrict Ω), ‖g x‖ ^ 2 ≤ F x) {r : ℝ} (hr : 0 < r)
    (h : ∫⁻ x in Ω, ENNReal.ofReal (F x) < ENNReal.ofReal (r ^ 2)) : ‖g‖ < r := by
  have hle : ENNReal.ofReal (‖g‖ ^ 2) ≤ ∫⁻ x in Ω, ENNReal.ofReal (F x) := by
    rw [L2_norm_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq g)
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_mono_ae (hF.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
  have h2 : ‖g‖ ^ 2 < r ^ 2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (hle.trans_lt h)
  by_contra hc
  push_neg at hc
  nlinarith [norm_nonneg g]

theorem ambA_mem_closure {Ω : Set X} {w : X → V} {Dw : X → ReaderA.M3}
    (hw : ReaderA.IsH10 Ω w Dw) : ambA hw.1 ∈ closure (TestJets Ω) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨φ, hφ, hlt⟩ := hw.2 (ENNReal.ofReal ((ε / 2) ^ 2)) (ENNReal.ofReal_pos.2 (by positivity))
  have hf : MemLp φ 2 (volume.restrict Ω) :=
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict Ω
  have hcd : ∀ i, Continuous (coordDeriv φ i) := fun i =>
    (smooth_continuous_fderiv'' hφ.1).clm_apply continuous_const
  have hd : ∀ i, MemLp (coordDeriv φ i) 2 (volume.restrict Ω) := fun i =>
    ((hcd i).memLp_of_hasCompactSupport (hφ.2.1.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  set b : Ambient Ω := (hf.toLp φ, fun i => (hd i).toLp (coordDeriv φ i)) with hbdef
  have hb : b ∈ TestJets Ω := ⟨φ, hf, hd, hφ.1, hφ.2.1, hφ.2.2, rfl, rfl⟩
  refine ⟨b, hb, ?_⟩
  set G : X → ℝ := fun x => ‖w x - φ x‖ ^ 2 + ∑ i, ∑ j, (Dw x i j - ReaderA.jac φ x i j) ^ 2
  have hG : ReaderA.h1DistSq Ω w Dw φ = ∫⁻ x in Ω, ENNReal.ofReal (G x) := rfl
  rw [hG] at hlt
  have hSS : ∀ x, 0 ≤ ∑ i, ∑ j, (Dw x i j - ReaderA.jac φ x i j) ^ 2 := fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
  constructor
  · refine lt_trans (norm_lt_of_lintegral _ G ?_ hε2 hlt) (by linarith)
    have e1 : ((ambA hw.1 - b).1 : X → V) =ᵐ[volume.restrict Ω]
        fun x => (ambA hw.1).1 x - b.1 x := Lp.coeFn_sub _ _
    filter_upwards [e1, ambA_fst hw.1, hf.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, show b.1 = hf.toLp φ from rfl, h3]
    exact le_add_of_nonneg_right (hSS x)
  · rw [pi_norm_lt_iff hε]
    intro k
    refine lt_trans (norm_lt_of_lintegral _ G ?_ hε2 hlt) (by linarith)
    have e1 : ((ambA hw.1 - b).2 k : X → V) =ᵐ[volume.restrict Ω]
        fun x => (ambA hw.1).2 k x - b.2 k x := Lp.coeFn_sub _ _
    filter_upwards [e1, (memLp_colA hw.1.2.1 k).coeFn_toLp, (hd k).coeFn_toLp] with x h1 h2 h3
    have h2' : ((ambA hw.1).2 k : X → V) x = colA Dw k x := h2
    have h3' : (b.2 k : X → V) x = coordDeriv φ k x := h3
    rw [h1, h2', h3', EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ i, (colA Dw k x - coordDeriv φ k x) i = Dw x i k - ReaderA.jac φ x i k := by
      intro i
      simp only [PiLp.sub_apply, colA_apply, coordDeriv, coordVector, ReaderA.jac, Matrix.of_apply]
    simp only [hcoord]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (f := fun j => (Dw x i j - ReaderA.jac φ x i j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)

/-! ## Reader-A `H¹`: sums, a.e. congruence -/

theorem integrable_mul_test {Ω : Set X} {g : X → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    {c : X → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun x => g x * c x) (volume.restrict Ω) := by
  have hc2 : MemLp c 2 (volume.restrict Ω) := (hc.memLp_of_hasCompactSupport hcs).restrict Ω
  exact hg.integrable_mul hc2

theorem isH1_add {Ω : Set X} {f g : X → V} {Df Dg : X → ReaderA.M3} (hf : ReaderA.IsH1 Ω f Df)
    (hg : ReaderA.IsH1 Ω g Dg) : ReaderA.IsH1 Ω (f + g) (Df + Dg) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j φ hφ => ?_⟩
  · have e : (fun x => (f + g) x i) = fun x => f x i + g x i := by funext x; simp
    rw [e]; exact (hf.1 i).add (hg.1 i)
  · have e : (fun x => (Df + Dg) x i j) = fun x => Df x i j + Dg x i j := by funext x; simp
    rw [e]; exact (hf.2.1 i j).add (hg.2.1 i j)
  · have hcφ : Continuous φ := hφ.1.continuous
    have hcdφ : Continuous fun x => ReaderA.pd φ j x :=
      (smooth_continuous_fderiv'' hφ.1).clm_apply continuous_const
    have hcsd : HasCompactSupport fun x => ReaderA.pd φ j x := hφ.2.1.fderiv_apply (𝕜 := ℝ) _
    have i1 := integrable_mul_test (hf.1 i) hcdφ hcsd
    have i2 := integrable_mul_test (hg.1 i) hcdφ hcsd
    have i3 := integrable_mul_test (hf.2.1 i j) hcφ hφ.2.1
    have i4 := integrable_mul_test (hg.2.1 i j) hcφ hφ.2.1
    have l1 : ∫ x in Ω, (f + g) x i * ReaderA.pd φ j x =
        (∫ x in Ω, f x i * ReaderA.pd φ j x) + ∫ x in Ω, g x i * ReaderA.pd φ j x := by
      rw [← integral_add i1 i2]
      congr 1; funext x; simp [add_mul]
    have l2 : ∫ x in Ω, (Df + Dg) x i j * φ x =
        (∫ x in Ω, Df x i j * φ x) + ∫ x in Ω, Dg x i j * φ x := by
      rw [← integral_add i3 i4]
      congr 1; funext x; simp [add_mul]
    rw [l1, l2, hf.2.2 i j φ hφ, hg.2.2 i j φ hφ]
    ring

theorem isH10_congr {Ω : Set X} {w w' : X → V} {Dw Dw' : X → ReaderA.M3}
    (h1 : w =ᵐ[volume.restrict Ω] w') (h2 : Dw =ᵐ[volume.restrict Ω] Dw')
    (h : ReaderA.IsH10 Ω w Dw) : ReaderA.IsH10 Ω w' Dw' := by
  obtain ⟨⟨hL, hDL, hweak⟩, happ⟩ := h
  refine ⟨⟨fun i => (hL i).ae_eq (h1.mono fun x hx => by rw [hx]),
    fun i j => (hDL i j).ae_eq (h2.mono fun x hx => by rw [hx]), fun i j φ hφ => ?_⟩,
    fun ε hε => ?_⟩
  · have e1 : ∫ x in Ω, w' x i * ReaderA.pd φ j x = ∫ x in Ω, w x i * ReaderA.pd φ j x :=
      integral_congr_ae (h1.mono fun x hx => by dsimp only; rw [hx])
    have e2 : ∫ x in Ω, Dw' x i j * φ x = ∫ x in Ω, Dw x i j * φ x :=
      integral_congr_ae (h2.mono fun x hx => by dsimp only; rw [hx])
    rw [e1, e2]; exact hweak i j φ hφ
  · obtain ⟨φ, hφ, hlt⟩ := happ ε hε
    refine ⟨φ, hφ, lt_of_eq_of_lt ?_ hlt⟩
    unfold ReaderA.h1DistSq
    refine lintegral_congr_ae ?_
    filter_upwards [h1, h2] with x e1 e2
    rw [e1, e2]

/-! ## The claims -/

theorem zero_mem_H1 (Ω : Set X) : (0 : Ambient Ω) ∈ closure (SmoothJets Ω) :=
  subset_closure (smoothJetsSubgroup Ω).zero_mem

theorem coercive_zero {Ω : Set X} {c : ℝ} (hc : 0 < c) {a : Ambient Ω}
    (h : c * (‖a.1‖ ^ 2 + ∑ j, ‖a.2 j‖ ^ 2) ≤ 0) : a.1 = 0 ∧ ∀ j, a.2 j = 0 := by
  have hs : ∀ j, 0 ≤ ‖a.2 j‖ ^ 2 := fun j => sq_nonneg _
  have hS : 0 ≤ ∑ j, ‖a.2 j‖ ^ 2 := Finset.sum_nonneg fun j _ => hs j
  have hX : ‖a.1‖ ^ 2 + ∑ j, ‖a.2 j‖ ^ 2 ≤ 0 := by
    by_contra hneg
    push_neg at hneg
    have := mul_pos hc hneg
    linarith
  have h1 : ‖a.1‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖a.1‖]) (sq_nonneg _)
  refine ⟨norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1), fun j => ?_⟩
  have hj : ‖a.2 j‖ ^ 2 ≤ ∑ k, ‖a.2 k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖a.2 k‖ ^ 2) (fun k _ => hs k) (Finset.mem_univ j)
  have h2 : ‖a.2 j‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖a.1‖]) (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2)

/-- `ambA` of a difference is the difference of the `ambA`s. -/
theorem ambA_sub {Ω : Set X} {f g : X → V} {Df Dg : X → ReaderA.M3} (hf : ReaderA.IsH1 Ω f Df)
    (hg : ReaderA.IsH1 Ω g Dg) (hfg : ReaderA.IsH1 Ω (f - g) (Df - Dg)) :
    ambA hfg = ambA hf - ambA hg := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · show (memLp_of_coords hfg.1).toLp (f - g) = (memLp_of_coords hf.1).toLp f -
      (memLp_of_coords hg.1).toLp g
    rw [← MemLp.toLp_sub]
  · show (memLp_colA hfg.2.1 j).toLp (colA (Df - Dg) j) = (memLp_colA hf.2.1 j).toLp (colA Df j) -
      (memLp_colA hg.2.1 j).toLp (colA Dg j)
    rw [← MemLp.toLp_sub]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    simp [colA, sub_smul, Finset.sum_sub_distrib]

theorem ambA_congr {Ω : Set X} {f g : X → V} {Df Dg : X → ReaderA.M3} (hf : ReaderA.IsH1 Ω f Df)
    (hg : ReaderA.IsH1 Ω g Dg) (e1 : f = g) (e2 : Df = Dg) : ambA hf = ambA hg := by
  subst e1; subst e2; rfl

open ClosureElasticity in
/-- **Reader A, existence and a.e. uniqueness of `u_f`** (paper lines 54-55), outright. -/
theorem closure_A_exists_unique : type_of% @ReaderA.reading_exists_unique_solution := by
  intro Ω hΩA lam mu hA F DF hF
  have hΩ : Domain Ω := bridgeA_domain Ω hΩA
  have ha : Admissible Ω lam mu := admissibleA_frozen hA
  obtain ⟨l, m, hl, hm⟩ := coeffs_Linf hΩ ha
  obtain ⟨c, hc, hcoer⟩ := coercive hΩ ha l m hl hm
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hwZ, hw⟩ := ambientLaxMilgram Ω (energyL Ω l m) c hc hcoer
      (-(energyL Ω l m (ambA hF)))
    let w' : H1 Ω := ⟨w, closure_mono (testJets_subset_smoothJets Ω) hwZ⟩
    have hw1 : ReaderA.IsH1 Ω (funA w') (derA w') := frozenH1_IsH1A Ω hΩ w'
    have hsum := isH1_add hF hw1
    refine ⟨F + funA w', DF + derA w', ⟨hsum, fun φ hφ => ?_⟩, ?_⟩
    · obtain ⟨b, hbZ, hjac⟩ := field_testJet hφ
      have h0 : energyL Ω l m (ambA hF + w) b = 0 := by
        rw [map_add, ContinuousLinearMap.add_apply, hw b hbZ]
        simp
      have hder : derAmb (ambA hF + w) =ᵐ[volume.restrict Ω] DF + derA w' := by
        have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ j,
            (((ambA hF + w).2 j : Lp V 2 (volume.restrict Ω)) : X → V) x =
              ((ambA hF).2 j : X → V) x + (w.2 j : X → V) x :=
          ae_all_iff.2 fun j => Lp.coeFn_add _ _
        filter_upwards [hall, derAmb_ambA hF] with x hx hD
        ext i j
        have hDij : derAmb (ambA hF) x i j = DF x i j := by rw [hD]
        simp only [derAmb, Matrix.of_apply] at hDij ⊢
        simp only [hx j, PiLp.add_apply, hDij, Pi.add_apply, Matrix.add_apply, derA,
          Matrix.of_apply]
        rfl
      rw [energyL_eq_pairing l m hl hm, energyPairing_congr lam mu hder hjac] at h0
      rw [← h0]
      unfold ReaderA.energyPairing
      congr 1
      funext x
      rw [frob_stress_eq]
    · show ReaderA.IsH10 Ω (F + funA w' - F) (DF + derA w' - DF)
      have e1 : F + funA w' - F = funA w' := by abel
      have e2 : DF + derA w' - DF = derA w' := by abel
      rw [e1, e2]
      let z : H1 Ω := ⟨0, zero_mem_H1 Ω⟩
      have hst : SameTrace Ω w' z := by
        show w - 0 ∈ closure (TestJets Ω)
        rw [sub_zero]; exact hwZ
      have h10 := frozenSameTrace_IsH10A Ω hΩ w' z hst
      refine isH10_congr ?_ ?_ h10
      · filter_upwards [Lp.coeFn_zero V 2 (volume.restrict Ω)] with x hx
        simp only [Pi.sub_apply, funA, z, Prod.fst_zero]
        rw [hx]; simp
      · filter_upwards [Lp.coeFn_zero V 2 (volume.restrict Ω)] with x hx
        ext i j
        simp only [Pi.sub_apply, derA, z, Matrix.sub_apply, Matrix.of_apply]
        simp only [Prod.snd_zero, Pi.zero_apply]
        rw [hx]
        simp
  · intro u Du u' Du' hu hu'
    have h1 := ambA_mem_closure hu.2
    have h2 := ambA_mem_closure hu'.2
    have heq : ambA hu.2.1 - ambA hu'.2.1 = ambA hu.1.1 - ambA hu'.1.1 := by
      rw [ambA_sub hu.1.1 hF hu.2.1, ambA_sub hu'.1.1 hF hu'.2.1]
      abel
    have hZ : ambA hu.1.1 - ambA hu'.1.1 ∈ closure (TestJets Ω) := by
      rw [← heq]
      exact ((testJetsSubmodule Ω).topologicalClosure).sub_mem h1 h2
    have hBa : energyL Ω l m (ambA hu.1.1 - ambA hu'.1.1) (ambA hu.1.1 - ambA hu'.1.1) = 0 := by
      have e := B_weak l m hl hm hu.1 _ hZ
      have e' := B_weak l m hl hm hu'.1 _ hZ
      rw [map_sub (energyL Ω l m) (ambA hu.1.1) (ambA hu'.1.1), ContinuousLinearMap.sub_apply, e, e',
        sub_zero]
    have hle := hcoer _ hZ
    rw [hBa] at hle
    obtain ⟨ha1, ha2⟩ := coercive_zero hc hle
    have hfst : (ambA hu.1.1).1 = (ambA hu'.1.1).1 := by
      have : (ambA hu.1.1).1 - (ambA hu'.1.1).1 = 0 := ha1
      exact sub_eq_zero.1 this
    have hsnd : (ambA hu.1.1).2 = (ambA hu'.1.1).2 := by
      funext j
      have : (ambA hu.1.1).2 j - (ambA hu'.1.1).2 j = 0 := ha2 j
      exact sub_eq_zero.1 this
    refine ⟨?_, ?_⟩
    · have e1 := ambA_fst hu.1.1
      have e2 := ambA_fst hu'.1.1
      rw [hfst] at e1
      exact e1.symm.trans e2
    · have e1 := derAmb_ambA hu.1.1
      have e2 := derAmb_ambA hu'.1.1
      have e3 : derAmb (ambA hu.1.1) = derAmb (ambA hu'.1.1) := by
        funext x; simp only [derAmb, hsnd]
      rw [e3] at e1
      exact e1.symm.trans e2

open ClosureElasticity in
/-- **Reader A, independence of the extension** (paper line 64), outright. -/
theorem closure_A_pairing_indep : type_of% @ReaderA.reading_pairing_indep_extension := by
  intro Ω hΩA lam mu hA F DF u Du hu G DG G' DG' hG hG' hGG'
  have hΩ : Domain Ω := bridgeA_domain Ω hΩA
  have ha : Admissible Ω lam mu := admissibleA_frozen hA
  obtain ⟨l, m, hl, hm⟩ := coeffs_Linf hΩ ha
  have hZ := ambA_mem_closure hGG'
  rw [ambA_sub hG hG' hGG'.1] at hZ
  have h0 := B_weak l m hl hm hu.1 _ hZ
  rw [map_sub, energyL_eq_pairing l m hl hm, energyL_eq_pairing l m hl hm,
    energyPairing_congr lam mu (derAmb_ambA hu.1.1) (derAmb_ambA hG),
    energyPairing_congr lam mu (derAmb_ambA hu.1.1) (derAmb_ambA hG')] at h0
  exact sub_eq_zero.1 h0

end ClosureElasticity.WellPosedA

#print axioms ClosureElasticity.WellPosedA.closure_A_exists_unique
#print axioms ClosureElasticity.WellPosedA.closure_A_pairing_indep
