import Readings.affine
import ComparatorChallenges.AffineBernstein

/-!
# Closure of the `affine` family (challenge `AffineBernstein`, run 2026-12-02T2228Z, target O)

Frozen theorem used everywhere: `OAI.AffineBernstein.affine_bernstein`.

## Links

* `ReaderC.reading_main` → **closed** (`closure_C_reading_main`).
* `ReaderC.reading_in_particular` → **closed** (`closure_C_reading_in_particular`).
* `ReaderA.readingMain`, `ReaderA.readingInParticular`, `ReaderB.readingMain`,
  `ReaderB.readingInParticular` → **open (c)**, closed modulo exactly one bridge, the Prop
  `CurveBridge` below: `closure_A_readingMain_of_bridge`, `closure_A_readingInParticular_of_bridge`,
  `closure_B_readingMain_of_bridge`, `closure_B_readingInParticular_of_bridge` prove each reading
  from `CurveBridge` and the frozen theorem.

## Bridges proved

* Hessian. `hessian_eq`: the frozen coordinate `hessian f x` (derivative of `y ↦ Df(y) e_j` in
  direction `e_i`) equals reader A/B's `fderiv (fderiv f) x e_i e_j` whenever `fderiv f` is
  differentiable at `x`; `hessC_eq`: reader C's `iteratedFDeriv ℝ 2 f x ![e_i, e_j]` is reader A's
  matrix everywhere. On the open `Ω` with `u ∈ C^∞(Ω)` both are genuine (`fderiv_differentiableAt`).
* Weight and equation (`frozen_hyps`). The frozen `affineWeight u` is `C^∞` on `Ω`
  (`affineWeight_contDiffOn`: entries of the Hessian are `C^∞`, the determinant by the Leibniz
  formula, `rpow` with positive base by `PosDef.det_pos`); it agrees with reader A's `wFun n u` on
  `Ω` (exponent `-(n+1)/(n+2)` vs `-((n+1)/(n+2))`: `neg_div`), hence their Hessians agree at
  points of `Ω` (`hessMat_congr`), and the cofactor matrices agree. Reader B's `wfun`/`hess`/
  equation are reader A's definitionally (`hypB`); reader C's via `wfunC_eq`, `maximalC`.
* PosDef: same matrix after `hessian_eq`.
* Completeness for reader C (`complete_of_readerC`): a frozen-Cauchy sequence is reader-C-Cauchy
  (`intrinsicDist_lt`: each `C¹` path's Bochner `curveLength` is at most the `toReal` of the
  frozen lintegral length, `gradient` inner product = `fderiv`; no junk can make it larger), so it
  converges in `ℝⁿ` to `y ∈ Ω`; then `graphEDist (x i) y → 0` by the local estimate
  `local_bound` (segments; `‖Du‖` bounded on a closed ball in `Ω`), `tendsto_graphEDist`.
* `norm_sub_le_pathLength`, `norm_le_graphEDist`: Euclidean distance ≤ frozen intrinsic distance
  (FTC); `exists_tendsto_of_cauchy`: frozen-Cauchy sequences converge in `ℝⁿ`.
* Conclusions: reader A's `½ xᵀAx` form with `IsSymm` is the frozen one verbatim; reader B's
  `quad` by `ring`; reader C's `A i j * x i * x j` and `b : Fin n → ℝ` by `ring`/coercion.
  Paraboloids: A's `{p.2 = ‖p.1‖²}` is the frozen `standardParaboloid` (`stdParaboloid_eq`);
  B's `{p.2 = ‖p.1‖²/2}` is mapped onto it by the linear equivalence `S2` (height doubled);
  C's paraboloid and graph in `Fin (n+1) → ℝ` are transported by `Φ` (last coordinate = height),
  and the affine equivalence `Φ⁻¹ ∘ e ∘ S2 ∘ Φ` is written as `p ↦ L *ᵥ p + t` with
  `L = toMatrix' F.linear`, `IsUnit L.det` from `LinearEquiv.isUnit_det'`.
* Non-vacuity: `euclideanGraphComplete_univ` (the frozen completeness holds for `Ω = ℝⁿ`).

## The missing bridge (readers A, B): `CurveBridge`

Readers A and B read completeness as "every `C¹` curve `γ : (0,1) → Ω` of finite length
`∫_{(0,1)} √(‖γ'‖² + (Du(γ)γ')²)` converges in `Ω` as `t → 1⁻`". To apply the frozen theorem one
needs reader completeness ⟹ frozen `EuclideanGraphComplete`. Proved here (`complete_of_readerA`):
a frozen-Cauchy sequence converges in `ℝⁿ` to some `y` (FTC bound); if `y ∈ Ω` it is a frozen
limit (local estimate); if `y ∉ Ω` one needs a finite-length `C¹` curve in `Ω` tending to `y`,
contradicting the reader's completeness. That last fact is `CurveBridge`: from a frozen-Cauchy
sequence `x_k → y` produce such a curve (subsequence with `graphEDist (x k) (x (k+1)) < 2^{-k}`,
`C¹` connecting paths of length `< 2^{-k}`, smooth flat reparametrization at the ends, infinite
concatenation on `[1-2^{-k}, 1-2^{-k-1}]`, length additivity and invariance of the lintegral
length under monotone `C¹` reparametrization). Mathlib has no `C¹` concatenation of paths with
length additivity (`Path.trans` is only continuous) and no change of variables lemma packaged
for this length; this is the absent piece, not attempted within the time box.
-/


namespace ClosureAffine

open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- Smoothness of `fderiv` on an open set. -/
lemma fderiv_contDiffOn {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {f : OAI.AffineBernstein.Space n → ℝ} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) Ω :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).1 hf).2

lemma fderiv_differentiableAt {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {f : OAI.AffineBernstein.Space n → ℝ} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    {x : OAI.AffineBernstein.Space n} (hx : x ∈ Ω) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  ((fderiv_contDiffOn hΩ hf).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx)

/-- The frozen coordinate Hessian equals the second Fréchet derivative on coordinate vectors,
whenever `fderiv f` is differentiable at the point. -/
lemma hessian_eq {n : ℕ} (f : OAI.AffineBernstein.Space n → ℝ) (x : OAI.AffineBernstein.Space n)
    (h : DifferentiableAt ℝ (fderiv ℝ f) x) :
    OAI.AffineBernstein.hessian f x = ReaderA.hessMat f x := by
  ext i j
  unfold OAI.AffineBernstein.hessian ReaderA.hessMat OAI.AffineBernstein.coordinateVector
    ReaderA.stdVec
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

/-- Reader C's `iteratedFDeriv` Hessian is reader A's `fderiv ∘ fderiv` Hessian, everywhere. -/
lemma hessC_eq {n : ℕ} (f : OAI.AffineBernstein.Space n → ℝ) :
    ReaderC.hess f = ReaderA.hessMat f := by
  funext x; ext i j
  simp [ReaderC.hess, ReaderA.hessMat, iteratedFDeriv_two_apply, ReaderC.ei, ReaderA.stdVec]

lemma hessian_entry_contDiffOn {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => OAI.AffineBernstein.hessian u y i j) Ω := by
  have h2 : ContDiffOn ℝ ∞
      (fun y => fderiv ℝ u y (OAI.AffineBernstein.coordinateVector n j)) Ω :=
    (fderiv_contDiffOn hΩ hu).clm_apply contDiffOn_const
  exact (fderiv_contDiffOn hΩ h2).clm_apply contDiffOn_const

lemma det_contDiffOn {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {M : E → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) s) :
    ContDiffOn ℝ ∞ (fun y => (M y).det) s := by
  simp_rw [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => h _ _)

lemma affineWeight_contDiffOn {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hpos : ∀ x ∈ Ω, (OAI.AffineBernstein.hessian u x).PosDef) :
    ContDiffOn ℝ ∞ (OAI.AffineBernstein.affineWeight u) Ω := by
  intro x hx
  have hd : ContDiffAt ℝ ∞ (fun y => (OAI.AffineBernstein.hessian u y).det) x :=
    (det_contDiffOn (hessian_entry_contDiffOn hΩ hu)).contDiffAt (hΩ.mem_nhds hx)
  have := hd.rpow_const_of_ne (p := -(((n : ℝ) + 1) / ((n : ℝ) + 2))) (hpos x hx).det_pos.ne'
  refine ContDiffAt.contDiffWithinAt ?_
  unfold OAI.AffineBernstein.affineWeight
  simpa only [Real.rpow_eq_pow] using this

/-- Second Fréchet derivatives depend only on the germ. -/
lemma hessMat_congr {n : ℕ} {f g : OAI.AffineBernstein.Space n → ℝ} {x : OAI.AffineBernstein.Space n}
    (h : f =ᶠ[𝓝 x] g) : ReaderA.hessMat f x = ReaderA.hessMat g x := by
  ext i j
  unfold ReaderA.hessMat
  rw [h.fderiv.fderiv_eq]

/-- The readers' hypotheses (Hessian, positive definiteness, equation, all in reader A's form,
which is literally reader B's and, by `hessC_eq`, reader C's) give the frozen ones. -/
lemma frozen_hyps {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hpd : ∀ x ∈ Ω, (ReaderA.hessMat u x).PosDef) (hmax : ReaderA.AffineMaximal Ω u) :
    (∀ x ∈ Ω, (OAI.AffineBernstein.hessian u x).PosDef) ∧ OAI.AffineBernstein.AffineMaximalOn Ω u := by
  have hH : ∀ x ∈ Ω, OAI.AffineBernstein.hessian u x = ReaderA.hessMat u x := fun x hx =>
    hessian_eq u x (fderiv_differentiableAt hΩ hu hx)
  have hpos : ∀ x ∈ Ω, (OAI.AffineBernstein.hessian u x).PosDef := fun x hx => by
    rw [hH x hx]; exact hpd x hx
  refine ⟨hpos, fun x hx => ?_⟩
  have hw : ReaderA.wFun n u =ᶠ[𝓝 x] OAI.AffineBernstein.affineWeight u := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    simp only [ReaderA.wFun, OAI.AffineBernstein.affineWeight, hH y hy, neg_div, Real.rpow_eq_pow]
  have hW : OAI.AffineBernstein.hessian (OAI.AffineBernstein.affineWeight u) x =
      ReaderA.hessMat (ReaderA.wFun n u) x := by
    rw [hessian_eq _ x (fderiv_differentiableAt hΩ (affineWeight_contDiffOn hΩ hu hpos) hx),
      hessMat_congr hw]
  have hC : OAI.AffineBernstein.cofactorHessian u x = ReaderA.cofU u x := by
    simp only [OAI.AffineBernstein.cofactorHessian, ReaderA.cofU, hH x hx]
  have := hmax x hx
  simpa only [hW, hC] using this

/-! ## Completeness: local estimate (Euclidean convergence ⟹ intrinsic convergence) -/

/-- Near a point `y ∈ Ω` the frozen intrinsic distance is bounded by a multiple of the Euclidean
distance (straight segments; `‖Du‖` is bounded on a closed ball in `Ω`). -/
lemma local_bound {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    {y : OAI.AffineBernstein.Space n} (hy : y ∈ Ω) :
    ∃ r > 0, ∃ K > 0, ∀ z, ‖z - y‖ < r →
      OAI.AffineBernstein.graphEDist Ω u z y ≤ ENNReal.ofReal (K * ‖z - y‖) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ y hy
  have hcb : Metric.closedBall y (r / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall y (r / 2)).exists_bound_of_continuousOn
      ((hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hcb)
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨r / 2, half_pos hr, 1 + max M 0, by positivity, fun z hz => ?_⟩
  set γ : ℝ → OAI.AffineBernstein.Space n := fun t => z + t • (y - z) with hγ
  have hγd : ∀ t, HasDerivAt γ (y - z) t := fun t => by
    simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const (y - z)).const_add z
  have hγC : ContDiffOn ℝ 1 γ (Icc 0 1) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  have hγmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall y (r / 2) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : γ t - y = (1 - t) • (z - y) := by simp only [hγ]; module
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    calc (1 - t) * ‖z - y‖ ≤ 1 * ‖z - y‖ := by gcongr; linarith [ht.1]
    _ ≤ r / 2 := by linarith
  have hle : OAI.AffineBernstein.graphEDist Ω u z y ≤ OAI.AffineBernstein.graphPathLength u γ :=
    iInf_le_of_le γ (iInf_le_of_le hγC (iInf_le_of_le (fun t ht => hcb (hγmem t ht))
      (iInf_le_of_le (by simp [hγ]) (iInf_le_of_le (by simp [hγ]) le_rfl))))
  refine hle.trans ?_
  unfold OAI.AffineBernstein.graphPathLength
  calc _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 + max M 0) * ‖z - y‖) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_
        rw [(hγd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        have hL : |fderiv ℝ u (γ t) (y - z)| ≤ max M 0 * ‖z - y‖ := by
          have := (fderiv ℝ u (γ t)).le_opNorm (y - z)
          rw [Real.norm_eq_abs, norm_sub_rev] at this
          exact this.trans (by gcongr; exact (hM _ (hγmem t ht)).trans (le_max_left _ _))
        have hL2 : (fderiv ℝ u (γ t) (y - z)) ^ 2 ≤ (max M 0 * ‖z - y‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
        rw [Real.sqrt_le_left (by positivity), norm_sub_rev]
        nlinarith [mul_nonneg hM0 (sq_nonneg ‖z - y‖)]
    _ = ENNReal.ofReal ((1 + max M 0) * ‖z - y‖) := by
        rw [setLIntegral_const, Real.volume_Icc]; simp

lemma tendsto_graphEDist {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    {y : OAI.AffineBernstein.Space n} (hy : y ∈ Ω) {x : ℕ → OAI.AffineBernstein.Space n}
    (hx : Tendsto x atTop (𝓝 y)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N,
      OAI.AffineBernstein.graphEDist Ω u (x i) y < ENNReal.ofReal ε := by
  obtain ⟨r, hr, K, hK, hb⟩ := local_bound hΩ hu hy
  intro ε hε
  have hδ : 0 < min r (ε / (2 * K)) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hx) _ hδ
  refine ⟨N, fun i hi => ?_⟩
  have hd := hN i hi
  rw [dist_eq_norm] at hd
  refine (hb _ (hd.trans_le (min_le_left _ _))).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
  have : ‖x i - y‖ < ε / (2 * K) := hd.trans_le (min_le_right _ _)
  calc K * ‖x i - y‖ ≤ K * (ε / (2 * K)) := by gcongr
     _ = ε / 2 := by field_simp
     _ < ε := by linarith

/-! ## Reader C's completeness implies the frozen completeness -/

lemma intrinsicDist_lt {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} {x y : OAI.AffineBernstein.Space n} {ε : ℝ}
    (h : OAI.AffineBernstein.graphEDist Ω u x y < ENNReal.ofReal ε) :
    ReaderC.intrinsicDist u Ω x y < ε := by
  unfold OAI.AffineBernstein.graphEDist at h
  simp only [iInf_lt_iff] at h
  obtain ⟨γ, hC, hM, h0, h1, hL⟩ := h
  set G : ℝ → ℝ := fun t => Real.sqrt (‖derivWithin γ (Icc (0 : ℝ) 1) t‖ ^ 2 +
      (fderiv ℝ u (γ t) (derivWithin γ (Icc (0 : ℝ) 1) t)) ^ 2) with hG
  have hlen : ReaderC.curveLength u γ < ε := by
    have hCG : ReaderC.curveLength u γ = ∫ t in Ioc (0 : ℝ) 1, G t := by
      rw [ReaderC.curveLength, intervalIntegral.integral_of_le zero_le_one]
      simp [hG, gradient, InnerProductSpace.toDual_symm_apply]
    have key : ∫ t in Ioc (0 : ℝ) 1, G t ≤ (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (G t)).toReal := by
      by_cases hm : AEStronglyMeasurable G (volume.restrict (Ioc (0 : ℝ) 1))
      · exact (integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun t => Real.sqrt_nonneg _) hm).le
      · rw [integral_non_aestronglyMeasurable hm]; exact ENNReal.toReal_nonneg
    have hmono : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (G t) ≤
        OAI.AffineBernstein.graphPathLength u γ := lintegral_mono_set Ioc_subset_Icc_self
    rw [hCG]
    exact key.trans_lt (ENNReal.toReal_lt_of_lt_ofReal (hmono.trans_lt hL))
  refine lt_of_le_of_lt (csInf_le ⟨0, ?_⟩ ⟨γ, hC, hM, h0, h1, rfl⟩) hlen
  rintro L ⟨γ', -, -, -, -, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.sqrt_nonneg _

/-- Reader C's completeness (Cauchy sequences for its real-valued intrinsic distance converge in
`ℝⁿ` to a point of `Ω`) implies the frozen `EuclideanGraphComplete`. -/
theorem complete_of_readerC {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (h : ReaderC.GraphComplete Ω u) : OAI.AffineBernstein.EuclideanGraphComplete Ω u := by
  intro x hxΩ hcau
  obtain ⟨y, hy, hlim⟩ := h x hxΩ fun ε hε => by
    obtain ⟨N, hN⟩ := hcau ε hε
    exact ⟨N, fun k hk l hl => intrinsicDist_lt (hN k hk l hl)⟩
  exact ⟨y, hy, tendsto_graphEDist hΩ hu hy hlim⟩

/-! ## Euclidean distance is below the frozen intrinsic distance (FTC) -/

lemma norm_sub_le_pathLength {n : ℕ} {u : OAI.AffineBernstein.Space n → ℝ}
    {γ : ℝ → OAI.AffineBernstein.Space n} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    ENNReal.ofReal ‖γ 1 - γ 0‖ ≤ OAI.AffineBernstein.graphPathLength u γ := by
  set γ' := derivWithin γ (Icc (0 : ℝ) 1) with hγ'
  have hcont : ContinuousOn γ' (Icc 0 1) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hint : IntervalIntegrable γ' volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hcont)
  have hftc : ∫ t in (0 : ℝ)..1, γ' t = γ 1 - γ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hγ.continuousOn
      (fun t ht => ?_) hint
    have hd : HasDerivWithinAt γ (γ' t) (Icc 0 1) t :=
      (hγ.differentiableOn (by simp) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    exact (hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  have h1 : ‖γ 1 - γ 0‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ :=
    hftc ▸ intervalIntegral.norm_integral_le_integral_norm zero_le_one
  rw [intervalIntegral.integral_of_le zero_le_one] at h1
  unfold OAI.AffineBernstein.graphPathLength
  calc ENNReal.ofReal ‖γ 1 - γ 0‖ ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖γ' t‖) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖γ' t‖ :=
        ofReal_integral_eq_lintegral_ofReal hint.1.norm (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (‖γ' t‖ ^ 2 +
          (fderiv ℝ u (γ t) (γ' t)) ^ 2)) :=
        lintegral_mono fun t => ENNReal.ofReal_le_ofReal
          ((Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _)))
    _ ≤ _ := lintegral_mono_set Ioc_subset_Icc_self

lemma norm_le_graphEDist {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} (x y : OAI.AffineBernstein.Space n) :
    ENNReal.ofReal ‖y - x‖ ≤ OAI.AffineBernstein.graphEDist Ω u x y := by
  unfold OAI.AffineBernstein.graphEDist
  refine le_iInf fun γ => le_iInf fun hC => le_iInf fun _ => le_iInf fun h0 => le_iInf fun h1 => ?_
  rw [← h0, ← h1]; exact norm_sub_le_pathLength hC

/-- A frozen-intrinsic Cauchy sequence is Euclidean-Cauchy, hence converges in `ℝⁿ`. -/
lemma exists_tendsto_of_cauchy {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} {x : ℕ → OAI.AffineBernstein.Space n}
    (hcau : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      OAI.AffineBernstein.graphEDist Ω u (x i) (x j) < ENNReal.ofReal ε) :
    ∃ y, Tendsto x atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := hcau ε hε
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 ((norm_le_graphEDist (x j) (x i)).trans_lt (hN j hj i hi))

/-! ## Readers A and B: completeness modulo one curve-construction bridge -/

/-- **The missing bridge for readers A and B (open).** A frozen-intrinsic Cauchy sequence in `Ω`
whose Euclidean limit `y` lies outside `Ω` is traced (in the limit) by a `C¹` curve
`γ : (0,1) → Ω` of finite reader-A/B length tending to `y` as `t → 1⁻`. Mathematically: pass to a
subsequence with `graphEDist (x k) (x (k+1)) < 2^{-k}`, join consecutive points by `C¹` paths in `Ω`
of length `< 2^{-k}`, reparametrize each by a smooth step with vanishing derivative at the ends
and concatenate on `[1 - 2^{-k}, 1 - 2^{-k-1}]`. Mathlib has no infinite (or finite) `C¹`
concatenation of paths with length additivity. -/
def CurveBridge : Prop :=
  ∀ (n : ℕ) (Ω : Set (OAI.AffineBernstein.Space n)) (u : OAI.AffineBernstein.Space n → ℝ),
    IsOpen Ω → Convex ℝ Ω → ContDiffOn ℝ ∞ u Ω →
    ∀ x : ℕ → OAI.AffineBernstein.Space n, (∀ i, x i ∈ Ω) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      OAI.AffineBernstein.graphEDist Ω u (x i) (x j) < ENNReal.ofReal ε) →
    ∀ y, y ∉ Ω → Tendsto x atTop (𝓝 y) →
    ∃ γ : ℝ → OAI.AffineBernstein.Space n, ContDiffOn ℝ 1 γ (Ioo 0 1) ∧ MapsTo γ (Ioo 0 1) Ω ∧
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (ReaderA.gSpeed u γ t)) < ⊤ ∧
      Tendsto γ (𝓝[<] 1) (𝓝 y)

/-- Reader A's completeness implies the frozen completeness, given `CurveBridge`. -/
theorem complete_of_readerA (hB : CurveBridge) {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)}
    {u : OAI.AffineBernstein.Space n → ℝ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (h : ReaderA.GraphComplete Ω u) :
    OAI.AffineBernstein.EuclideanGraphComplete Ω u := by
  intro x hxΩ hcau
  obtain ⟨y, hy⟩ := exists_tendsto_of_cauchy hcau
  by_cases hyΩ : y ∈ Ω
  · exact ⟨y, hyΩ, tendsto_graphEDist hΩ hu hyΩ hy⟩
  · exfalso
    obtain ⟨γ, hC, hM, hL, hγy⟩ := hB n Ω u hΩ hconv hu x hxΩ hcau y hyΩ hy
    obtain ⟨p, hp, hγp⟩ := h γ hC hM hL
    exact hyΩ (tendsto_nhds_unique hγy hγp ▸ hp)

/-! ## Conclusion bridges -/

lemma stdParaboloid_eq (n : ℕ) :
    ReaderA.stdParaboloid n = OAI.AffineBernstein.standardParaboloid n := by
  ext p
  simp [ReaderA.stdParaboloid, OAI.AffineBernstein.standardParaboloid,
    EuclideanSpace.real_norm_sq_eq]

/-- Doubling the height. -/
noncomputable def S2 (n : ℕ) : (OAI.AffineBernstein.Space n × ℝ) ≃ₗ[ℝ] (OAI.AffineBernstein.Space n × ℝ) where
  toFun q := (q.1, 2 * q.2)
  invFun q := (q.1, q.2 / 2)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' c p := by ext <;> simp; ring
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp [mul_div_cancel₀]

lemma S2_image (n : ℕ) :
    (S2 n) '' {p : OAI.AffineBernstein.Space n × ℝ | p.2 = ‖p.1‖ ^ 2 / 2} =
      OAI.AffineBernstein.standardParaboloid n := by
  ext q
  simp only [mem_image, mem_setOf_eq, OAI.AffineBernstein.standardParaboloid]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp [S2, hp, EuclideanSpace.real_norm_sq_eq, mul_div_cancel₀]
  · intro hq
    refine ⟨(q.1, q.2 / 2), ?_, ?_⟩
    · simp [hq, EuclideanSpace.real_norm_sq_eq]
    · ext <;> simp [S2, mul_div_cancel₀]

/-- `Fin (n+1) → ℝ` versus `ℝⁿ × ℝ` (last coordinate = height). -/
noncomputable def Φ (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (OAI.AffineBernstein.Space n × ℝ) where
  toFun p := ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => p i.castSucc), p (Fin.last n))
  invFun q := Fin.snoc (α := fun _ => ℝ) (fun i => q.1 i) q.2
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp
  left_inv p := by
    ext k
    refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
  right_inv q := by ext <;> simp

/-- Image under a linear equivalence is the preimage under its inverse (stated here to avoid
depending on the current Mathlib name). -/
lemma image_eq_preimage' {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N]
    (e : M ≃ₗ[ℝ] N) (s : Set M) : e '' s = e.symm ⁻¹' s :=
  Set.ext fun p => ⟨by rintro ⟨q, hq, rfl⟩; simpa using hq, fun h => ⟨_, h, e.apply_symm_apply p⟩⟩

lemma Φ_image_paraboloid (n : ℕ) :
    (Φ n) '' ReaderC.paraboloid n = {p : OAI.AffineBernstein.Space n × ℝ | p.2 = ‖p.1‖ ^ 2 / 2} := by
  rw [image_eq_preimage']
  ext p
  simp [ReaderC.paraboloid, Φ, EuclideanSpace.real_norm_sq_eq]
  constructor <;> intro h <;> linarith

lemma Φ_image_graph {n : ℕ} (Ω : Set (OAI.AffineBernstein.Space n))
    (u : OAI.AffineBernstein.Space n → ℝ) :
    (Φ n).symm '' OAI.AffineBernstein.graph Ω u = ReaderC.graphSet Ω u := by
  rw [image_eq_preimage', LinearEquiv.symm_symm]
  ext p
  simp only [mem_preimage, OAI.AffineBernstein.graph, mem_setOf_eq, ReaderC.graphSet]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, fun i => by simp [Φ], h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    have : ((Φ n) p).1 = x := by ext i; simp [Φ, h1]
    exact ⟨this ▸ hx, by rw [this]; simpa [Φ] using h2⟩

/-! ## Reader C: hypotheses -/

lemma wfunC_eq {n : ℕ} (u : OAI.AffineBernstein.Space n → ℝ) : ReaderC.wfun u = ReaderA.wFun n u := by
  funext y; simp only [ReaderC.wfun, ReaderA.wFun, hessC_eq]

lemma maximalC {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)} {u : OAI.AffineBernstein.Space n → ℝ}
    (h : ReaderC.affineMaximal Ω u) : ReaderA.AffineMaximal Ω u := by
  intro x hx
  have := h x hx
  have e1 : ∀ i j, iteratedFDeriv ℝ 2 (ReaderC.wfun u) x ![ReaderC.ei i, ReaderC.ei j] =
      ReaderA.hessMat (ReaderA.wFun n u) x i j := by
    intro i j; rw [← wfunC_eq, ← hessC_eq]; rfl
  have e2 : ReaderC.Ucof u x = ReaderA.cofU u x := by
    simp only [ReaderC.Ucof, ReaderA.cofU, hessC_eq]
  simpa only [e1, e2] using this

/-! ## Closures -/

/-- Reader C, main theorem: closed. -/
theorem closure_C_reading_main : type_of% @ReaderC.reading_main := by
  intro n hn Ω u hΩ hne hconv hsmooth hpd hmax hcomp
  rw [hessC_eq] at hpd
  obtain ⟨hpos, hmax'⟩ := frozen_hyps hΩ hsmooth hpd (maximalC hmax)
  obtain ⟨hU, ⟨A, b, c, -, hA, hq⟩, -⟩ := OAI.AffineBernstein.affine_bernstein n hn.1 hn.2 Ω hne hΩ
    hconv u hsmooth hpos hmax' (complete_of_readerC hΩ hsmooth hcomp)
  refine ⟨hU, A, fun i => b i, c, hA, fun x _ => ?_⟩
  rw [hq x]
  have : ∀ i j, x i * A i j * x j = A i j * x i * x j := fun i j => by ring
  simp only [this]

/-- Reader C, "in particular": closed. -/
theorem closure_C_reading_in_particular : type_of% @ReaderC.reading_in_particular := by
  intro n hn Ω u hΩ hne hconv hsmooth hpd hmax hcomp
  rw [hessC_eq] at hpd
  obtain ⟨hpos, hmax'⟩ := frozen_hyps hΩ hsmooth hpd (maximalC hmax)
  obtain ⟨-, -, e, he⟩ := OAI.AffineBernstein.affine_bernstein n hn.1 hn.2 Ω hne hΩ
    hconv u hsmooth hpos hmax' (complete_of_readerC hΩ hsmooth hcomp)
  let F : (Fin (n + 1) → ℝ) ≃ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
    (Φ n).toAffineEquiv.trans (((S2 n).toAffineEquiv.trans e).trans (Φ n).symm.toAffineEquiv)
  have hF : (F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) '' ReaderC.paraboloid n =
      ReaderC.graphSet Ω u := by
    simp only [F, AffineEquiv.coe_trans, LinearEquiv.coe_toAffineEquiv, Set.image_comp,
      Φ_image_paraboloid, S2_image, he, Φ_image_graph]
  refine ⟨LinearMap.toMatrix' (F.linear : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)), F 0, ?_, ?_⟩
  · rw [LinearMap.det_toMatrix']; exact F.linear.isUnit_det'
  · rw [← hF]
    congr 1
    funext p
    rw [LinearMap.toMatrix'_mulVec]
    have := congrFun (AffineMap.decomp F.toAffineMap) p
    simpa using this

/-- Reader A, main theorem, given the completeness bridge `CurveBridge` (open: see module doc). -/
theorem closure_A_readingMain_of_bridge (hB : CurveBridge) : type_of% @ReaderA.readingMain := by
  intro n hn3 hn9 Ω u h
  obtain ⟨hpos, hmax⟩ := frozen_hyps h.isOpen h.smooth h.posDef h.maximal
  obtain ⟨hU, ⟨A, b, c, hS, hA, hq⟩, -⟩ := OAI.AffineBernstein.affine_bernstein n hn3 hn9 Ω
    h.nonempty h.isOpen h.convex u h.smooth hpos hmax
    (complete_of_readerA hB h.isOpen h.convex h.smooth h.complete)
  exact ⟨hU, A, hS, hA, b, c, hq⟩

/-- Reader A, "in particular", given `CurveBridge`. -/
theorem closure_A_readingInParticular_of_bridge (hB : CurveBridge) :
    type_of% @ReaderA.readingInParticular := by
  intro n hn3 hn9 Ω u h
  obtain ⟨hpos, hmax⟩ := frozen_hyps h.isOpen h.smooth h.posDef h.maximal
  obtain ⟨-, -, e, he⟩ := OAI.AffineBernstein.affine_bernstein n hn3 hn9 Ω
    h.nonempty h.isOpen h.convex u h.smooth hpos hmax
    (complete_of_readerA hB h.isOpen h.convex h.smooth h.complete)
  exact ⟨e, by rw [stdParaboloid_eq, he]; rfl⟩

/-- Reader B's hypotheses are reader A's (definitionally). -/
lemma hypB {n : ℕ} {Ω : Set (OAI.AffineBernstein.Space n)} {u : OAI.AffineBernstein.Space n → ℝ}
    (h : ReaderB.Hyp Ω u) : ReaderA.Hyp n Ω u := by
  obtain ⟨hne, hΩ, hconv, hs, hpd, hmax, hc⟩ := h
  exact ⟨hne, hΩ, hconv, hs, hpd, fun x hx => hmax x hx, fun γ h1 h2 h3 => hc γ h1 h2 h3⟩

/-- Reader B, main theorem, given `CurveBridge`. -/
theorem closure_B_readingMain_of_bridge (hB : CurveBridge) : type_of% @ReaderB.readingMain := by
  intro n hn3 hn9 Ω u h
  obtain ⟨hU, A, -, hA, b, c, hq⟩ := closure_A_readingMain_of_bridge hB n hn3 hn9 Ω u (hypB h)
  refine ⟨hU, A, hA, b, c, fun x => ?_⟩
  rw [hq x, ReaderB.quad]; ring

/-- Reader B, "in particular", given `CurveBridge`. -/
theorem closure_B_readingInParticular_of_bridge (hB : CurveBridge) :
    type_of% @ReaderB.readingInParticular := by
  intro n hn3 hn9 Ω u h
  have hA := hypB h
  obtain ⟨hpos, hmax⟩ := frozen_hyps hA.isOpen hA.smooth hA.posDef hA.maximal
  obtain ⟨-, -, e, he⟩ := OAI.AffineBernstein.affine_bernstein n hn3 hn9 Ω
    hA.nonempty hA.isOpen hA.convex u hA.smooth hpos hmax
    (complete_of_readerA hB hA.isOpen hA.convex hA.smooth hA.complete)
  refine ⟨(S2 n).toAffineEquiv.trans e, ?_⟩
  rw [AffineEquiv.coe_trans, LinearEquiv.coe_toAffineEquiv, Set.image_comp]
  exact (congrArg _ (S2_image n)).trans he

/-! ## Non-vacuity of the frozen completeness hypothesis -/

/-- The frozen `EuclideanGraphComplete` holds for `Ω = ℝⁿ` and every `u` smooth on `ℝⁿ`
(so the frozen completeness hypothesis is not vacuous). -/
theorem euclideanGraphComplete_univ {n : ℕ} {u : OAI.AffineBernstein.Space n → ℝ}
    (hu : ContDiffOn ℝ ∞ u univ) : OAI.AffineBernstein.EuclideanGraphComplete univ u := by
  intro x _ hcau
  obtain ⟨y, hy⟩ := exists_tendsto_of_cauchy hcau
  exact ⟨y, mem_univ y, tendsto_graphEDist isOpen_univ hu (mem_univ y) hy⟩

end ClosureAffine

#print axioms ClosureAffine.euclideanGraphComplete_univ
#print axioms ClosureAffine.closure_C_reading_main
#print axioms ClosureAffine.closure_C_reading_in_particular
#print axioms ClosureAffine.closure_A_readingMain_of_bridge
#print axioms ClosureAffine.closure_A_readingInParticular_of_bridge
#print axioms ClosureAffine.closure_B_readingMain_of_bridge
#print axioms ClosureAffine.closure_B_readingInParticular_of_bridge
