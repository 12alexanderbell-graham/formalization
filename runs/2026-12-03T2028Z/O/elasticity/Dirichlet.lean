import Closure.ElasticitySobolevB

/-!
# Frozen Dirichlet solvability (run 2026-12-03T2028Z, target O, family O140)

`DirichletSolvable` is proved modulo three named facts on the frozen objects:
* `ZeroTraceKorn` (first Korn inequality on the frozen zero-trace space:
  `∑ⱼ ‖∂ⱼw‖² ≤ 2 ∫_Ω |e(w)|²`),
* `ZeroTracePoincare` (Poincaré on a bounded set: `‖w‖² ≤ C ∑ⱼ ‖∂ⱼw‖²` for zero trace),
* `FrozenLaxMilgram` (Lax–Milgram for the frozen energy on the zero-trace space: coercivity in
  the full `Ambient` norm gives the Dirichlet solution for every boundary datum).
Proved here: the pointwise coercivity `λ (tr e)² + 2μ |e|² ≥ min(2μ, 3λ+2μ) |e|²`, positivity and
boundedness of the coercivity constant on `Ω̄`, integrability of the energy integrand, the
coercivity `c₀ ∫|e(w)|² ≤ energy w w`, and the assembly.
-/

namespace ClosureElasticity.Dirichlet

open MeasureTheory Set Filter Topology OAI.Elasticity ClosureElasticity.DNBridges
  ClosureElasticity.SobolevA

/-! ## Named facts -/

/-- `∑ⱼ ‖∂ⱼ w‖²_{L²(Ω)}`. -/
noncomputable def gradSq {Ω : Set X} (w : H1 Ω) : ℝ := ∑ j, ‖w.val.2 j‖ ^ 2

/-- `∫_Ω |e(w)|²`. -/
noncomputable def strainSq {Ω : Set X} (w : H1 Ω) : ℝ :=
  ∫ x in Ω, ∑ i, ∑ j, strain Ω w x i j ^ 2

/-- **Named fact K** (first Korn inequality on `H¹₀`). -/
def ZeroTraceKorn : Prop :=
  ∀ (Ω : Set X) (w : H1 Ω), HasZeroTrace Ω w → gradSq w ≤ 2 * strainSq w

/-- **Named fact P** (Poincaré inequality on `H¹₀` of a bounded set). -/
def ZeroTracePoincare : Prop :=
  ∀ Ω : Set X, Bornology.IsBounded Ω →
    ∃ C : ℝ, ∀ w : H1 Ω, HasZeroTrace Ω w → ‖w.val.1‖ ^ 2 ≤ C * gradSq w

/-- **Named fact LM** (Lax–Milgram for the frozen energy on the frozen zero-trace space). -/
def FrozenLaxMilgram : Prop :=
  ∀ Ω : Set X, Domain Ω → ∀ lam mu : X → ℝ, Admissible Ω lam mu →
    (∃ c > 0, ∀ w : H1 Ω, HasZeroTrace Ω w →
      c * (‖w.val.1‖ ^ 2 + gradSq w) ≤ energy Ω lam mu w w) →
    ∀ f : BoundaryData Ω, ∃ u, trace Ω u = f ∧ WeakSolution Ω lam mu u

/-! ## Pointwise coercivity -/

theorem sq_sum_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- `λ (tr s)² + 2μ |s|² ≥ min(2μ, 3λ+2μ) |s|²` for every `3 × 3` array `s`. -/
theorem pointwise_coercive (l m : ℝ) (s : Fin 3 → Fin 3 → ℝ) :
    min (2 * m) (3 * l + 2 * m) * (∑ i, ∑ j, s i j ^ 2) ≤
      l * (∑ i, s i i) ^ 2 + 2 * m * (∑ i, ∑ j, s i j ^ 2) := by
  set S := ∑ i, ∑ j, s i j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hdiag : (∑ i, s i i) ^ 2 ≤ 3 * S := by
    have h1 := sq_sum_three_le (s 0 0) (s 1 1) (s 2 2)
    have h2 : s 0 0 ^ 2 + s 1 1 ^ 2 + s 2 2 ^ 2 ≤ S := by
      simp only [hS, Fin.sum_univ_three]
      nlinarith [sq_nonneg (s 0 1), sq_nonneg (s 0 2), sq_nonneg (s 1 0), sq_nonneg (s 1 2),
        sq_nonneg (s 2 0), sq_nonneg (s 2 1)]
    simp only [Fin.sum_univ_three]
    linarith
  rcases le_or_gt 0 l with hl | hl
  · have : 0 ≤ l * (∑ i, s i i) ^ 2 := mul_nonneg hl (sq_nonneg _)
    have hmin : min (2 * m) (3 * l + 2 * m) ≤ 2 * m := min_le_left _ _
    nlinarith
  · have : 3 * l * S ≤ l * (∑ i, s i i) ^ 2 := by nlinarith
    have hmin : min (2 * m) (3 * l + 2 * m) ≤ 3 * l + 2 * m := min_le_right _ _
    nlinarith

/-! ## Coefficients on `Ω̄` -/

theorem continuousOn_of_smoothUpTo {Ω : Set X} {f : X → ℝ} (h : SmoothUpTo Ω f) :
    ContinuousOn f (closure Ω) := by
  obtain ⟨U, _, hsub, hf⟩ := h
  exact hf.continuousOn.mono hsub

/-- A positive lower bound of `min(2μ, 3λ+2μ)` on `Ω̄`, and bounds for `|λ|`, `|μ|`. -/
theorem coeff_bounds {Ω : Set X} (hΩ : Domain Ω) {lam mu : X → ℝ} (ha : Admissible Ω lam mu) :
    (∃ c₀ > 0, ∀ x ∈ Ω, c₀ ≤ min (2 * mu x) (3 * lam x + 2 * mu x)) ∧
      (∃ L, ∀ x ∈ Ω, |lam x| ≤ L) ∧ (∃ M, ∀ x ∈ Ω, |mu x| ≤ M) := by
  have hK : IsCompact (closure Ω) := hΩ.2.2.1.isCompact_closure
  have hne : (closure Ω).Nonempty := hΩ.2.1.nonempty.closure
  have hl := continuousOn_of_smoothUpTo ha.1
  have hm := continuousOn_of_smoothUpTo ha.2.1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun x => 2 * mu x) (closure Ω) := continuousOn_const.mul hm
    have h2 : ContinuousOn (fun x => 3 * lam x + 2 * mu x) (closure Ω) :=
      (continuousOn_const.mul hl).add (continuousOn_const.mul hm)
    have h3 : ContinuousOn (fun x => min (2 * mu x) (3 * lam x + 2 * mu x)) (closure Ω) := by
      first
      | exact h1.inf h2
      | exact continuous_min.comp_continuousOn (h1.prodMk h2)
      | exact continuous_min.comp_continuousOn (h1.prod h2)
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne h3
    have hpos := ha.2.2 x₀ hx₀
    refine ⟨min (2 * mu x₀) (3 * lam x₀ + 2 * mu x₀), lt_min (by linarith) hpos.2,
      fun x hx => hmin (subset_closure hx)⟩
  · obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne hl.abs
    exact ⟨|lam x₀|, fun x hx => hmax (subset_closure hx)⟩
  · obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne hm.abs
    exact ⟨|mu x₀|, fun x hx => hmax (subset_closure hx)⟩

/-! ## Integrability -/

theorem memLp_div {Ω : Set X} (w : H1 Ω) : MemLp (div Ω w) 2 (volume.restrict Ω) := by
  have e : div Ω w = fun x => (w.val.2 0 x) 0 + (w.val.2 1 x) 1 + (w.val.2 2 x) 2 := by
    funext x; simp [div, Fin.sum_univ_three]
  rw [e]
  exact ((memLp_comp_proj (w.val.2 0) 0).add (memLp_comp_proj (w.val.2 1) 1)).add
    (memLp_comp_proj (w.val.2 2) 2)

theorem memLp_strain {Ω : Set X} (w : H1 Ω) (i j : Fin 3) :
    MemLp (fun x => strain Ω w x i j) 2 (volume.restrict Ω) := by
  have e : (fun x => strain Ω w x i j) =
      fun x => (1 / 2 : ℝ) * ((w.val.2 j x) i + (w.val.2 i x) j) := by
    funext x; simp only [strain]; ring
  rw [e]
  exact ((memLp_comp_proj (w.val.2 j) i).add (memLp_comp_proj (w.val.2 i) j)).const_mul _

theorem integrable_strainSq {Ω : Set X} (w : H1 Ω) :
    Integrable (fun x => ∑ i, ∑ j, strain Ω w x i j ^ 2) (volume.restrict Ω) :=
  integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (memLp_strain w i j).integrable_sq

theorem integrable_energy_self {Ω : Set X} (hΩm : MeasurableSet Ω) {lam mu : X → ℝ}
    (hl : ContinuousOn lam Ω) (hm : ContinuousOn mu Ω) {L M : ℝ}
    (hL : ∀ x ∈ Ω, |lam x| ≤ L) (hM : ∀ x ∈ Ω, |mu x| ≤ M) (w : H1 Ω) :
    Integrable (fun x => lam x * div Ω w x * div Ω w x +
      2 * mu x * ∑ i, ∑ j, strain Ω w x i j * strain Ω w x i j) (volume.restrict Ω) := by
  have hLae : ∀ᵐ x ∂(volume.restrict Ω), ‖lam x‖ ≤ L := by
    filter_upwards [ae_restrict_mem hΩm] with x hx
    exact (Real.norm_eq_abs _).le.trans (hL x hx)
  have hMae : ∀ᵐ x ∂(volume.restrict Ω), ‖2 * mu x‖ ≤ 2 * M := by
    filter_upwards [ae_restrict_mem hΩm] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    have := hM x hx
    linarith
  have i1 : Integrable (fun x => lam x * (div Ω w x ^ 2)) (volume.restrict Ω) :=
    (memLp_div w).integrable_sq.bdd_mul (hl.aestronglyMeasurable hΩm) hLae
  have i2 : Integrable (fun x => 2 * mu x * (∑ i, ∑ j, strain Ω w x i j ^ 2))
      (volume.restrict Ω) :=
    (integrable_strainSq w).bdd_mul
      ((continuousOn_const.mul hm).aestronglyMeasurable hΩm) hMae
  refine (i1.add i2).congr (ae_of_all _ fun x => ?_)
  show lam x * div Ω w x ^ 2 + 2 * mu x * (∑ i, ∑ j, strain Ω w x i j ^ 2) =
    lam x * div Ω w x * div Ω w x + 2 * mu x * ∑ i, ∑ j, strain Ω w x i j * strain Ω w x i j
  simp only [sq]
  ring

/-- `c₀ ∫_Ω |e(w)|² ≤ energy w w`. -/
theorem energy_coercive_strain {Ω : Set X} (hΩ : Domain Ω) {lam mu : X → ℝ}
    (ha : Admissible Ω lam mu) :
    ∃ c₀ > 0, ∀ w : H1 Ω, c₀ * strainSq w ≤ energy Ω lam mu w w := by
  obtain ⟨⟨c₀, hc₀, hmin⟩, ⟨L, hL⟩, ⟨M, hM⟩⟩ := coeff_bounds hΩ ha
  have hΩm : MeasurableSet Ω := hΩ.1.measurableSet
  have hl : ContinuousOn lam Ω := (continuousOn_of_smoothUpTo ha.1).mono subset_closure
  have hm : ContinuousOn mu Ω := (continuousOn_of_smoothUpTo ha.2.1).mono subset_closure
  refine ⟨c₀, hc₀, fun w => ?_⟩
  unfold strainSq energy
  rw [← integral_const_mul]
  refine integral_mono_ae ((integrable_strainSq w).const_mul c₀)
    (integrable_energy_self hΩm hl hm hL hM w) ?_
  filter_upwards [ae_restrict_mem hΩm] with x hx
  have hS0 : 0 ≤ ∑ i, ∑ j, strain Ω w x i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hp := pointwise_coercive (lam x) (mu x) (fun i j => strain Ω w x i j)
  have hdiv : div Ω w x = ∑ i, strain Ω w x i i := by
    simp only [div, strain]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hc : c₀ * (∑ i, ∑ j, strain Ω w x i j ^ 2) ≤
      min (2 * mu x) (3 * lam x + 2 * mu x) * (∑ i, ∑ j, strain Ω w x i j ^ 2) :=
    mul_le_mul_of_nonneg_right (hmin x hx) hS0
  rw [hdiv]
  have e : ∑ i, ∑ j, strain Ω w x i j * strain Ω w x i j = ∑ i, ∑ j, strain Ω w x i j ^ 2 := by
    simp only [sq]
  rw [e]
  nlinarith [hp, hc]

/-! ## Korn's inequality on the frozen zero-trace space -/

section Korn

/-- `D k g = ∂_k g`. -/
noncomputable def D (k : Fin 3) (g : X → ℝ) : X → ℝ :=
  fun x => fderiv ℝ g x (EuclideanSpace.single k 1)

theorem contDiff_fderiv_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := by
  first
  | exact hg.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  | exact hg.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) le_rfl
  | exact hg.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (le_of_eq (by rfl))

theorem contDiff_D {g : X → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (D k g) :=
  (contDiff_fderiv_top hg).clm_apply contDiff_const

theorem hasCompactSupport_D {g : X → ℝ} (hc : HasCompactSupport g) (k : Fin 3) :
    HasCompactSupport (D k g) :=
  hc.fderiv_apply (𝕜 := ℝ) _

theorem D_comm {g : X → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : Fin 3) (y : X) :
    D a (D b g) y = D b (D a g) y := by
  have hdd : Differentiable ℝ (fderiv ℝ g) := smooth_differentiable'' (contDiff_fderiv_top hg)
  have hsymm : IsSymmSndFDerivAt ℝ g y := by
    first
    | exact hg.contDiffAt.isSymmSndFDerivAt (by simp)
    | exact hg.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness])
  show fderiv ℝ (fun x => fderiv ℝ g x (EuclideanSpace.single b 1)) y (EuclideanSpace.single a 1) =
    fderiv ℝ (fun x => fderiv ℝ g x (EuclideanSpace.single a 1)) y (EuclideanSpace.single b 1)
  rw [fderiv_clm_apply (hdd y) (differentiableAt_const _),
    fderiv_clm_apply (hdd y) (differentiableAt_const _)]
  simp only [fderiv_fun_const, fderiv_const, Pi.zero_apply, ContinuousLinearMap.comp_zero,
    add_zero, zero_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.flip_apply]
  exact hsymm _ _

/-- Integration by parts on `ℝ³` against a smooth compactly supported factor. -/
theorem ibp_D {g h : X → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hgc : HasCompactSupport g) (k : Fin 3) :
    ∫ x, h x * D k g x = - ∫ x, D k h x * g x := by
  have hcg := hg.continuous
  have hch := hh.continuous
  have hDg := (contDiff_D hg k).continuous
  have hDh := (contDiff_D hh k).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hDh.mul hcg).integrable_of_hasCompactSupport hgc.mul_left)
    ((hch.mul hDg).integrable_of_hasCompactSupport (hasCompactSupport_D hgc k).mul_left)
    ((hch.mul hcg).integrable_of_hasCompactSupport hgc.mul_left)
    (fun x _ => (smooth_differentiable'' hh) x) (fun x _ => (smooth_differentiable'' hg) x)

/-- `∫ ∂ᵢFⱼ ∂ⱼFᵢ = ∫ ∂ⱼFⱼ ∂ᵢFᵢ` for smooth compactly supported `Fᵢ, Fⱼ`. -/
theorem integral_pair {Fi Fj : X → ℝ} (hi : ContDiff ℝ (⊤ : ℕ∞) Fi)
    (hj : ContDiff ℝ (⊤ : ℕ∞) Fj) (hic : HasCompactSupport Fi) (i j : Fin 3) :
    ∫ x, D i Fj x * D j Fi x = ∫ x, D j Fj x * D i Fi x := by
  rw [ibp_D hi (contDiff_D hj i) hic j, ibp_D hi (contDiff_D hj j) hic i]
  congr 2
  funext x
  rw [D_comm hj j i x]

theorem smooth_coord {f : X → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => f x i) :=
  (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp hf

theorem coordDeriv_coord {f : X → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 3) (x : X) :
    coordDeriv f j x i = D j (fun y => f y i) x := by
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : HasFDerivAt (fun y => f y i) (P.comp (fderiv ℝ f x)) x :=
    P.hasFDerivAt.comp x ((smooth_differentiable'' hf) x).hasFDerivAt
  simp only [D, coordDeriv, coordVector]
  rw [hd.fderiv]
  rfl

/-- The `(i, j)` strain coordinate as an element of `L²(Ω)`. -/
noncomputable def Ecomp (Ω : Set X) (i j : Fin 3) (a : Ambient Ω) : Lp ℝ 2 (volume.restrict Ω) :=
  (1 / 2 : ℝ) • ((EuclideanSpace.proj i : V →L[ℝ] ℝ).compLpL 2 (volume.restrict Ω) (a.2 j) +
    (EuclideanSpace.proj j : V →L[ℝ] ℝ).compLpL 2 (volume.restrict Ω) (a.2 i))

theorem continuous_Ecomp (Ω : Set X) (i j : Fin 3) : Continuous (Ecomp Ω i j) := by
  have hs : ∀ k, Continuous fun a : Ambient Ω => a.2 k := fun k =>
    (continuous_apply k).comp continuous_snd
  unfold Ecomp
  exact ((((EuclideanSpace.proj i : V →L[ℝ] ℝ).compLpL 2 (volume.restrict Ω)).continuous.comp
      (hs j)).add
    (((EuclideanSpace.proj j : V →L[ℝ] ℝ).compLpL 2 (volume.restrict Ω)).continuous.comp
      (hs i))).const_smul (1 / 2 : ℝ)

theorem Ecomp_ae (Ω : Set X) (i j : Fin 3) (a : Ambient Ω) :
    (Ecomp Ω i j a : X → ℝ) =ᵐ[volume.restrict Ω]
      fun x => ((a.2 j x) i + (a.2 i x) j) / 2 := by
  unfold Ecomp
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (((EuclideanSpace.proj i : V →L[ℝ] ℝ).compLpL 2
      (volume.restrict Ω) (a.2 j) + (EuclideanSpace.proj j : V →L[ℝ] ℝ).compLpL 2
      (volume.restrict Ω) (a.2 i))), Lp.coeFn_add (((EuclideanSpace.proj i : V →L[ℝ] ℝ).compLpL 2
      (volume.restrict Ω) (a.2 j))) ((EuclideanSpace.proj j : V →L[ℝ] ℝ).compLpL 2
      (volume.restrict Ω) (a.2 i)),
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).coeFn_compLpL (a.2 j),
    (EuclideanSpace.proj j : V →L[ℝ] ℝ).coeFn_compLpL (a.2 i)] with x h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4]
  simp only [smul_eq_mul]
  simp
  ring

theorem real_L2_norm_sq {Ω : Set X} (g : Lp ℝ 2 (volume.restrict Ω)) :
    ‖g‖ ^ 2 = ∫ x in Ω, g x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  funext x
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- `∫_Ω |e(w)|² = ∑ᵢⱼ ‖Eᵢⱼ w‖²`. -/
theorem strainSq_eq {Ω : Set X} (w : H1 Ω) :
    strainSq w = ∑ i, ∑ j, ‖Ecomp Ω i j w.val‖ ^ 2 := by
  unfold strainSq
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (memLp_strain w i j).integrable_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => (memLp_strain w i j).integrable_sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_L2_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Ecomp_ae Ω i j w.val] with x hx
  rw [hx]
  rfl

/-- Korn on test jets. -/
theorem korn_testJet {Ω : Set X} {a : Ambient Ω} (ha : a ∈ TestJets Ω) :
    ∑ j, ‖a.2 j‖ ^ 2 ≤ 2 * ∑ i, ∑ j, ‖Ecomp Ω i j a‖ ^ 2 := by
  obtain ⟨f, hf, hd, hfs, hfc, hft, h1, h2⟩ := ha
  let F : Fin 3 → X → ℝ := fun i x => f x i
  have hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i) := fun i => smooth_coord hfs i
  have hFc : ∀ i, HasCompactSupport (F i) := fun i =>
    hfc.comp_left (g := fun v : V => v i) (by simp)
  have hcD : ∀ i k, Continuous (D k (F i)) := fun i k => (contDiff_D (hF i) k).continuous
  have hsD : ∀ i k, HasCompactSupport (D k (F i)) := fun i k => hasCompactSupport_D (hFc i) k
  -- everything vanishes off `Ω`
  have hD0 : ∀ i k x, x ∉ Ω → D k (F i) x = 0 := by
    intro i k x hx
    have hxt : x ∉ tsupport (F i) := fun h =>
      hx (hft ((tsupport_comp_subset (g := fun v : V => v i) (by simp) f) h))
    have : fderiv ℝ (F i) x = 0 :=
      Function.notMem_support.mp (fun h => hxt (support_fderiv_subset ℝ h))
    simp [D, this]
  -- the norms as integrals of derivatives
  have hgrad : ∀ j, ‖a.2 j‖ ^ 2 = ∫ x in Ω, ∑ i, D j (F i) x ^ 2 := by
    intro j
    rw [L2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    have e1 : (a.2 j : X → V) =ᵐ[volume.restrict Ω] coordDeriv f j := by
      rw [h2]; exact (hd j).coeFn_toLp
    filter_upwards [e1] with x hx
    rw [hx, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordDeriv_coord hfs i j x]
  have hstr : ∀ i j, ‖Ecomp Ω i j a‖ ^ 2 =
      ∫ x in Ω, ((D j (F i) x + D i (F j) x) / 2) ^ 2 := by
    intro i j
    rw [real_L2_norm_sq]
    refine integral_congr_ae ?_
    have e1 : (a.2 j : X → V) =ᵐ[volume.restrict Ω] coordDeriv f j := by
      rw [h2]; exact (hd j).coeFn_toLp
    have e2 : (a.2 i : X → V) =ᵐ[volume.restrict Ω] coordDeriv f i := by
      rw [h2]; exact (hd i).coeFn_toLp
    filter_upwards [Ecomp_ae Ω i j a, e1, e2] with x hx hx1 hx2
    rw [hx, hx1, hx2, coordDeriv_coord hfs i j x, coordDeriv_coord hfs j i x]
  -- whole-space integrals
  have hint : ∀ i j k l, Integrable (fun x => D k (F i) x * D l (F j) x) :=
    fun i j k l => ((hcD i k).mul (hcD j l)).integrable_of_hasCompactSupport (hsD j l).mul_left
  have hset : ∀ (G : X → ℝ), (∀ x, x ∉ Ω → G x = 0) → ∫ x in Ω, G x = ∫ x, G x :=
    fun G hG => setIntegral_eq_integral_of_forall_compl_eq_zero hG
  rw [Finset.sum_congr rfl fun j _ => hgrad j]
  simp_rw [hstr]
  rw [Finset.sum_congr rfl fun j _ => hset _ (fun x hx => by simp [hD0 _ _ x hx])]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    hset _ (fun x hx => by simp [hD0 _ _ x hx])]
  -- the cross term
  have hcross : 0 ≤ ∑ i, ∑ j, ∫ x, D j (F i) x * D i (F j) x := by
    have e : ∀ i j, ∫ x, D j (F i) x * D i (F j) x = ∫ x, D i (F i) x * D j (F j) x := by
      intro i j
      have h' := integral_pair (hF i) (hF j) (hFc i) i j
      have c1 : (fun x => D j (F i) x * D i (F j) x) = fun x => D i (F j) x * D j (F i) x :=
        funext fun x => mul_comm _ _
      have c2 : (fun x => D i (F i) x * D j (F j) x) = fun x => D j (F j) x * D i (F i) x :=
        funext fun x => mul_comm _ _
      rw [c1, c2]; exact h'
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j]
    rw [← Finset.sum_congr rfl fun i _ => (integral_finset_sum _ fun j _ => hint i j i j)]
    rw [← integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint i j i j]
    refine integral_nonneg fun x => ?_
    have : ∑ i, ∑ j, D i (F i) x * D j (F j) x = (∑ i, D i (F i) x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    rw [this]
    exact sq_nonneg _
  -- pointwise algebra and linearity
  have hA : ∀ j, ∫ x, ∑ i, D j (F i) x ^ 2 = ∑ i, ∫ x, D j (F i) x * D j (F i) x := by
    intro j
    rw [integral_finset_sum _ fun i _ => (hint i i j j).congr (ae_of_all _ fun x => by ring)]
    exact Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun x => by ring)
  have hS : ∀ i j, ∫ x, ((D j (F i) x + D i (F j) x) / 2) ^ 2 =
      (1 / 4) * (∫ x, D j (F i) x * D j (F i) x) + (1 / 2) * (∫ x, D j (F i) x * D i (F j) x) +
        (1 / 4) * (∫ x, D i (F j) x * D i (F j) x) := by
    intro i j
    have i1 : Integrable (fun x => 1 / 4 * (D j (F i) x * D j (F i) x)) :=
      (hint i i j j).const_mul _
    have i2 : Integrable (fun x => 1 / 2 * (D j (F i) x * D i (F j) x)) :=
      (hint i j j i).const_mul _
    have i3 : Integrable (fun x => 1 / 4 * (D i (F j) x * D i (F j) x)) :=
      (hint j j i i).const_mul _
    have i12 : Integrable (fun x => 1 / 4 * (D j (F i) x * D j (F i) x) +
        1 / 2 * (D j (F i) x * D i (F j) x)) := i1.add i2
    have e : ∫ x, ((D j (F i) x + D i (F j) x) / 2) ^ 2 =
        ∫ x, (1 / 4 * (D j (F i) x * D j (F i) x) + 1 / 2 * (D j (F i) x * D i (F j) x)) +
          1 / 4 * (D i (F j) x * D i (F j) x) :=
      integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  simp_rw [hA, hS]
  simp only [Fin.sum_univ_three] at hcross ⊢
  nlinarith [hcross]

theorem zeroTraceKorn : ZeroTraceKorn := by
  intro Ω w hw
  have hclosed : IsClosed {a : Ambient Ω |
      ∑ j, ‖a.2 j‖ ^ 2 ≤ 2 * ∑ i, ∑ j, ‖Ecomp Ω i j a‖ ^ 2} := by
    refine isClosed_le ?_ ?_
    · exact continuous_finset_sum _ fun j _ =>
        (((continuous_apply j).comp continuous_snd).norm.pow 2)
    · exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
        continuous_finset_sum _ fun j _ => (continuous_Ecomp Ω i j).norm.pow 2)
  have h := closure_minimal (fun a ha => korn_testJet ha) hclosed hw
  rw [strainSq_eq]
  exact h

end Korn

/-! ## Assembly -/

theorem dirichletSolvable_of (hK : ZeroTraceKorn) (hP : ZeroTracePoincare)
    (hLM : FrozenLaxMilgram) : DirichletSolvable := by
  intro Ω hΩ lam mu ha
  refine hLM Ω hΩ lam mu ha ?_
  obtain ⟨C, hC⟩ := hP Ω hΩ.2.2.1
  obtain ⟨c₀, hc₀, hcoer⟩ := energy_coercive_strain hΩ ha
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨c₀ / (2 * (C' + 1)), by positivity, fun w hw => ?_⟩
  have hg : 0 ≤ gradSq w := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ‖w.val.1‖ ^ 2 ≤ C' * gradSq w :=
    (hC w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg)
  have h2 := hK Ω w hw
  have h3 := hcoer w
  have hpos : 0 < c₀ / (2 * (C' + 1)) := by positivity
  calc c₀ / (2 * (C' + 1)) * (‖w.val.1‖ ^ 2 + gradSq w)
      ≤ c₀ / (2 * (C' + 1)) * ((C' + 1) * gradSq w) := by
        apply mul_le_mul_of_nonneg_left _ hpos.le; linarith
    _ = c₀ / 2 * gradSq w := by field_simp
    _ ≤ c₀ * strainSq w := by nlinarith
    _ ≤ energy Ω lam mu w w := h3

/-- `DirichletSolvable` modulo Poincaré and Lax–Milgram only (Korn is proved). -/
theorem dirichletSolvable_of_poincare_laxMilgram (hP : ZeroTracePoincare)
    (hLM : FrozenLaxMilgram) : DirichletSolvable :=
  dirichletSolvable_of zeroTraceKorn hP hLM

end ClosureElasticity.Dirichlet

open ClosureElasticity.Dirichlet in
theorem readingA_main_of_PLM (hP : ZeroTracePoincare) (hLM : FrozenLaxMilgram) :
    type_of% @ReaderA.reading_thm_main :=
  readingA_main_of_dirichlet (dirichletSolvable_of_poincare_laxMilgram hP hLM)

open ClosureElasticity.Dirichlet in
theorem readingA_abstract_of_PLM (hP : ZeroTracePoincare) (hLM : FrozenLaxMilgram) :
    type_of% @ReaderA.reading_abstract :=
  readingA_abstract_of_dirichlet (dirichletSolvable_of_poincare_laxMilgram hP hLM)

open ClosureElasticity.Dirichlet in
theorem readingB_main_of_PLM (hP : ZeroTracePoincare) (hLM : FrozenLaxMilgram) :
    type_of% @ReaderB.readingMain :=
  readingB_main_of_dirichlet (dirichletSolvable_of_poincare_laxMilgram hP hLM)

open ClosureElasticity.Dirichlet in
theorem readingB_abstract_of_PLM (hP : ZeroTracePoincare) (hLM : FrozenLaxMilgram) :
    type_of% @ReaderB.readingAbstract :=
  readingB_abstract_of_dirichlet (dirichletSolvable_of_poincare_laxMilgram hP hLM)

#print axioms ClosureElasticity.Dirichlet.pointwise_coercive
#print axioms ClosureElasticity.Dirichlet.coeff_bounds
#print axioms ClosureElasticity.Dirichlet.energy_coercive_strain
#print axioms ClosureElasticity.Dirichlet.dirichletSolvable_of
#print axioms ClosureElasticity.Dirichlet.zeroTraceKorn
#print axioms ClosureElasticity.Dirichlet.dirichletSolvable_of_poincare_laxMilgram
#print axioms readingA_main_of_PLM
#print axioms readingA_abstract_of_PLM
#print axioms readingB_main_of_PLM
#print axioms readingB_abstract_of_PLM
