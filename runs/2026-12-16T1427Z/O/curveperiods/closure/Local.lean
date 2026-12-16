import Mathlib
import Readings.CurveB
import Closure.CurveAlgPoint

/-!
# Algebraic points near a point of reader B's curve, reached by a `C¹` path inside the curve

Chart data: `σ : Fin N ≃ Fin n ⊕ Unit` (free coordinate `kk σ = σ.symm (Sum.inr ())`), `e : Fin n → Fin m`
picks `n` equations whose Jacobian minor in the solved coordinates is nonzero at `p`.
-/

open MvPolynomial

namespace TargetO.CurveLocal

local notation "ℚ̄" => algebraicClosure ℚ ℂ

section

variable {N m n : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ) (σ : Fin N ≃ Fin n ⊕ Unit) (e : Fin n → Fin m)

/-- The free coordinate of the chart. -/
def kk : Fin N := σ.symm (Sum.inr ())

/-- The Jacobian minor of the chart at `x`. -/
noncomputable def minorAt (x : Fin N → ℂ) : ℂ :=
  (Matrix.of fun i j : Fin n => eval x (pderiv (σ.symm (Sum.inl j)) (f (e i)))).det

lemma continuous_minorAt : Continuous (minorAt f σ e) := by
  unfold minorAt
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun i j => ?_
  exact MvPolynomial.continuous_eval _

/-! ## Lifting to `ℚ̄` (copied from `SingleChartB.lean`) -/

lemma exists_lift {ι : Type*} (p : MvPolynomial ι ℂ) (hp : ∀ m, IsAlgebraic ℚ (p.coeff m)) :
    ∃ q : MvPolynomial ι ℚ̄, map (algebraMap ℚ̄ ℂ) q = p := by
  have : p ∈ Set.range (MvPolynomial.map (algebraMap ℚ̄ ℂ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro z hz
    simp only [Finset.mem_coe, mem_coeffs_iff] at hz
    obtain ⟨m, -, rfl⟩ := hz
    exact ⟨⟨_, mem_algebraicClosure_iff.mpr (hp m)⟩, rfl⟩
  exact this

/-! ## Step 3: a curve point with algebraic free coordinate and nonzero minor is algebraic -/

lemma isAlgebraic_of_minor (hf : ∀ i, ReaderCurveB.IsAlgPoly (f i)) (q : Fin N → ℂ)
    (hq : ∀ i, eval q (f (e i)) = 0) (hk : IsAlgebraic ℚ (q (kk σ)))
    (hm : minorAt f σ e q ≠ 0) : ∀ j, IsAlgebraic ℚ (q j) := by
  classical
  have hwq : q (kk σ) ∈ ℚ̄ := mem_algebraicClosure_iff.mpr hk
  let wq : ℚ̄ := ⟨q (kk σ), hwq⟩
  let ψ : Fin N → MvPolynomial (Fin n) ℚ̄ := fun v => Sum.elim (fun j => X j) (fun _ => C wq) (σ v)
  choose g hg using fun i => exists_lift (f (e i)) (hf (e i))
  let h : Fin n → MvPolynomial (Fin n) ℚ̄ := fun i => aeval ψ (g i)
  let z : Fin n → ℂ := fun j => q (σ.symm (Sum.inl j))
  have hzψ : (fun v => aeval z (ψ v)) = q := by
    funext v
    obtain ⟨s, rfl⟩ := σ.symm.surjective v
    cases s with
    | inl j => simp [ψ, z]
    | inr t => cases t; simp [ψ, wq, kk]
  have hcomp : ∀ P : MvPolynomial (Fin N) ℚ̄,
      aeval z (aeval ψ P) = eval q (map (algebraMap ℚ̄ ℂ) P) := by
    intro P
    rw [aeval_eq_bind₁ ψ, aeval_bind₁, hzψ, aeval_def, eval_map]
  have hz : ∀ i, aeval z (h i) = 0 := fun i => by
    simp only [h, hcomp, hg, hq]
  have hder : ∀ i j, aeval z (pderiv j (h i)) =
      eval q (pderiv (σ.symm (Sum.inl j)) (f (e i))) := by
    intro i j
    have h1 := TargetO.CurveAlgPoint.derivation_aeval (pderiv j) ψ (g i)
    have h2 : pderiv j (h i) = aeval ψ (pderiv (σ.symm (Sum.inl j)) (g i)) := by
      simp only [h]
      rw [h1, ← Equiv.sum_comp σ.symm, Fintype.sum_sum_type]
      simp [ψ, pderiv_X, Pi.single_apply]
    rw [h2, hcomp, ← pderiv_map, hg]
  have hJ : (Matrix.of fun i j => aeval z (pderiv j (h i))).det ≠ 0 := by
    have : (Matrix.of fun i j => aeval z (pderiv j (h i))) =
        Matrix.of fun i j : Fin n => eval q (pderiv (σ.symm (Sum.inl j)) (f (e i))) := by
      ext i j; simp only [Matrix.of_apply, hder]
    rw [this]; exact hm
  have halg := TargetO.CurveAlgPoint.isAlgebraic_of_jacobian_ne_zero h z hz hJ
  intro u
  obtain ⟨s, rfl⟩ := σ.symm.surjective u
  cases s with
  | inl j => exact (halg j).restrictScalars ℚ
  | inr t => cases t; exact hk

/-! ## Gaussian rationals are dense -/

lemma exists_alg_near (c : ℂ) {r : ℝ} (hr : 0 < r) : ∃ w : ℂ, IsAlgebraic ℚ w ∧ dist w c < r := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show c.re - r / 2 < c.re + r / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show c.im - r / 2 < c.im + r / 2 by linarith)
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, (Polynomial.monic_X_pow_add_C 1 two_ne_zero).ne_zero, ?_⟩
    simp [Complex.I_sq]
  have hrat : ∀ x : ℚ, IsAlgebraic ℚ (x : ℂ) := fun x => by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) x
  refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, (hrat a).add ((hrat b).mul hI), ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ratCast_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  have e1 : |(a : ℝ) + ((b : ℝ) * 0 - 0 * 1) - c.re| < r / 2 := by
    rw [abs_lt]; constructor <;> linarith
  have e2 : |(0 : ℝ) + ((b : ℝ) * 1 + 0 * 0) - c.im| < r / 2 := by
    rw [abs_lt]; constructor <;> linarith
  exact lt_of_lt_of_eq (add_lt_add e1 e2) (by ring)

/-! ## Derivative of polynomial evaluation -/

lemma hasFDerivAt_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) (p : ι → ℂ) :
    HasFDerivAt (fun x : ι → ℂ => eval x P)
      (∑ u, eval p (pderiv u P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) u) p := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    refine (hasFDerivAt_const a p).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp
  | add P Q hP hQ =>
    simp only [map_add]
    refine (hP.add hQ).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp [Finset.sum_add_distrib, add_mul]
  | mul_X P i hP =>
    simp only [map_mul, eval_X]
    refine (hP.mul (hasFDerivAt_apply (𝕜 := ℂ) i p)).congr_fderiv
      (ContinuousLinearMap.ext fun h => ?_)
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, add_mul,
      Finset.mul_sum]
    simp only [apply_ite (eval p), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, mul_assoc]

lemma differentiable_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) :
    Differentiable ℂ (fun x : ι → ℂ => eval x P) := fun p => (hasFDerivAt_eval P p).differentiableAt

/-! ## Step 1: local graph (inverse function theorem) -/

lemma contDiff_evalC {ι : Type*} [Fintype ι] (q : MvPolynomial ι ℂ) :
    ContDiff ℂ 1 (fun x : ι → ℂ => eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℂ 1 (fun _ : ι → ℂ => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

lemma exists_local_graph (p : Fin N → ℂ) (hp : ∀ i, eval p (f (e i)) = 0)
    (hmin : minorAt f σ e p ≠ 0) :
    ∃ φ : ℂ → Fin N → ℂ, φ (p (kk σ)) = p ∧
      (∀ᶠ w in nhds (p (kk σ)), DifferentiableAt ℂ φ w ∧ (∀ i, eval (φ w) (f (e i)) = 0) ∧
        φ w (kk σ) = w) ∧
      (∀ᶠ x in nhds p, (∀ i, eval x (f (e i)) = 0) → φ (x (kk σ)) = x) := by
  classical
  set k := kk σ with hk
  let G : Fin N → MvPolynomial (Fin N) ℂ := fun v => Sum.elim (fun i => f (e i)) (fun _ => X k) (σ v)
  let Φ : (Fin N → ℂ) → (Fin N → ℂ) := fun x v => eval x (G v)
  let Lc : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) := ContinuousLinearMap.pi fun v =>
    ∑ u, eval p (pderiv u (G v)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) u
  have hΦ : HasFDerivAt Φ Lc p := hasFDerivAt_pi.mpr fun v => hasFDerivAt_eval (G v) p
  have hinj : Function.Injective (Lc : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    have happ : ∀ v, ∑ u, eval p (pderiv u (G v)) * h u = 0 := fun v => by
      have := congr_fun hh v
      simpa [Lc] using this
    have hk0 : h k = 0 := by
      have := happ k
      simpa [G, hk, kk, pderiv_X, Pi.single_apply] using this
    have hv : Matrix.mulVec (Matrix.of fun i j : Fin n => eval p (pderiv (σ.symm (Sum.inl j)) (f (e i))))
        (fun j => h (σ.symm (Sum.inl j))) = 0 := by
      funext i
      have := happ (σ.symm (Sum.inl i))
      rw [← Equiv.sum_comp σ.symm, Fintype.sum_sum_type] at this
      have hk0' : h (σ.symm (Sum.inr ())) = 0 := hk0
      simpa [G, Matrix.mulVec, dotProduct, hk0'] using this
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hmin hv
    funext u
    obtain ⟨s, rfl⟩ := σ.symm.surjective u
    cases s with
    | inl j => exact congr_fun h0 j
    | inr t => cases t; exact hk0
  let Le : (Fin N → ℂ) ≃L[ℂ] (Fin N → ℂ) :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hΦ' : HasFDerivAt Φ (Le : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) p := by
    convert hΦ using 1
    exact ContinuousLinearMap.ext fun x => rfl
  have hcd : ContDiff ℂ 1 Φ := contDiff_pi.mpr fun v => contDiff_evalC (G v)
  have hs : HasStrictFDerivAt Φ (Le : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) p :=
    hcd.contDiffAt.hasStrictFDerivAt' hΦ' one_ne_zero
  set ψ := hs.localInverse Φ Le p with hψ
  have hψcd : ContDiffAt ℂ 1 ψ (Φ p) := hcd.contDiffAt.to_localInverse hΦ' one_ne_zero
  let b : Fin N → ℂ := fun v => Sum.elim (fun _ => 0) (fun _ => 1) (σ v)
  let y : ℂ → Fin N → ℂ := fun w => w • b
  have hΦy : ∀ x w, Φ x = y w ↔ (∀ i, eval x (f (e i)) = 0) ∧ x k = w := by
    intro x w
    constructor
    · intro H
      refine ⟨fun i => ?_, ?_⟩
      · simpa [Φ, G, y, b] using congr_fun H (σ.symm (Sum.inl i))
      · simpa [Φ, G, y, b, hk, kk] using congr_fun H k
    · rintro ⟨H1, H2⟩
      funext v
      obtain ⟨s, rfl⟩ := σ.symm.surjective v
      cases s with
      | inl j => simp [Φ, G, y, b, H1]
      | inr t => cases t; simp [Φ, G, y, b, ← H2, hk, kk]
  have hyc : y (p k) = Φ p := ((hΦy p (p k)).mpr ⟨hp, rfl⟩).symm
  have hyd : Differentiable ℂ y := differentiable_id.smul_const b
  refine ⟨fun w => ψ (y w), ?_, ?_, ?_⟩
  · simp only [hyc, hψ]
    exact hs.localInverse_apply_image
  · have ht : Filter.Tendsto y (nhds (p k)) (nhds (Φ p)) := by
      rw [← hyc]; exact hyd.continuous.tendsto _
    have h1 := ht.eventually (hψcd.eventually (by norm_num))
    have h2 := ht.eventually hs.eventually_right_inverse
    filter_upwards [h1, h2] with w hw1 hw2
    have hw3 := (hΦy _ w).mp hw2
    exact ⟨(hw1.differentiableAt (by norm_num)).comp w (hyd w), hw3.1, hw3.2⟩
  · filter_upwards [hs.eventually_left_inverse] with x hx hxz
    have : Φ x = y (x k) := (hΦy x (x k)).mpr ⟨hxz, rfl⟩
    simp only [← this]
    exact hx

/-! ## Step 2: identity theorem -/

lemma exists_local_param (hf : ReaderCurveB.IsSmoothAffineCurveEqs f) (p : Fin N → ℂ)
    (hp : p ∈ ReaderCurveB.zeroSet f) (hmin : minorAt f σ e p ≠ 0) :
    ∃ r > 0, ∃ φ : ℂ → Fin N → ℂ, DifferentiableOn ℂ φ (Metric.ball (p (kk σ)) r) ∧
      φ (p (kk σ)) = p ∧
      ∀ w ∈ Metric.ball (p (kk σ)) r, φ w ∈ ReaderCurveB.zeroSet f ∧ φ w (kk σ) = w := by
  obtain ⟨φ, hφp, hgr, huniq⟩ := exists_local_graph f σ e p (fun i => hp (e i)) hmin
  set c := p (kk σ) with hc
  -- every equation vanishes along the graph near `c`
  have hall : ∀ l, ∀ᶠ w in nhds c, eval (φ w) (f l) = 0 := by
    intro l
    obtain ⟨r0, hr0, hb0⟩ := Metric.mem_nhds_iff.mp hgr
    have hdiff : DifferentiableOn ℂ (fun w => eval (φ w) (f l)) (Metric.ball c r0) := by
      intro w hw
      exact ((differentiable_eval (f l) (φ w)).comp w (hb0 hw).1).differentiableWithinAt
    have han : AnalyticAt ℂ (fun w => eval (φ w) (f l)) c :=
      hdiff.analyticAt (Metric.ball_mem_nhds c hr0)
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      -- a neighbourhood `s` of `c` on which the function has no zero except possibly at `c`
      rw [eventually_nhdsWithin_iff] at h
      have hU : {x : Fin N → ℂ | x (kk σ) ∈ {w | w ∈ ({c}ᶜ : Set ℂ) → eval (φ w) (f l) ≠ 0}} ∩
          {x | (∀ i, eval x (f (e i)) = 0) → φ (x (kk σ)) = x} ∈ nhds p := by
        refine Filter.inter_mem ?_ huniq
        exact (continuous_apply (kk σ)).continuousAt.preimage_mem_nhds h
      obtain ⟨y, ⟨⟨hy1, hy2⟩, hyZ⟩, hyne⟩ := (accPt_iff_nhds.mp ((hf.2 p hp).2)) _ hU
      have hyk : y (kk σ) ≠ c := by
        intro hyc
        apply hyne
        rw [← hy2 (fun i => hyZ (e i)), hyc, hφp]
      apply hy1 hyk
      rw [hy2 (fun i => hyZ (e i))]
      exact hyZ l
  have hev := hgr.and (Filter.eventually_all.mpr hall)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr, φ, fun w hw => (hb hw).1.1.differentiableWithinAt, hφp, fun w hw => ⟨(hb hw).2, (hb hw).1.2.2⟩⟩
end

/-! ## Step 4: the path -/

theorem exists_alg_path {N m n : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hf : ReaderCurveB.IsSmoothAffineCurveEqs f)
    (σ : Fin N ≃ Fin n ⊕ Unit) (e : Fin n → Fin m)
    (p : Fin N → ℂ) (hp : p ∈ ReaderCurveB.zeroSet f)
    (hmin : (Matrix.of fun i j : Fin n =>
          MvPolynomial.eval p (MvPolynomial.pderiv (σ.symm (Sum.inl j)) (f (e i)))).det ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ → Fin N → ℂ, ContDiffOn ℝ 1 δ (Set.Icc 0 1) ∧ δ 0 = p ∧ (∀ j, IsAlgebraic ℚ (δ 1 j)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, δ t ∈ ReaderCurveB.zeroSet f ∧ dist (δ t) p < ε := by
  have hmin' : minorAt f σ e p ≠ 0 := hmin
  obtain ⟨r, hr, φ, hφd, hφp, hφ⟩ := exists_local_param f σ e hf p hp hmin'
  set c := p (kk σ) with hc
  have hφc : ContinuousAt φ c :=
    (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt
  have h1 : ∀ᶠ w in nhds c, dist (φ w) p < ε := by
    have := hφc (by rw [hφp]; exact Metric.ball_mem_nhds p hε)
    exact this
  have h2 : ∀ᶠ w in nhds c, minorAt f σ e (φ w) ≠ 0 := by
    have hc2 : ContinuousAt (fun w => minorAt f σ e (φ w)) c :=
      (continuous_minorAt f σ e).continuousAt.comp hφc
    have := hc2.eventually (isOpen_ne.mem_nhds (by simpa [hφp] using hmin'))
    exact this
  have h3 : ∀ᶠ w in nhds c, w ∈ Metric.ball c r := Metric.ball_mem_nhds c hr
  obtain ⟨r1, hr1, hball⟩ := Metric.mem_nhds_iff.mp (h1.and (h2.and h3))
  obtain ⟨w, hwalg, hw⟩ := exists_alg_near c hr1
  let a : ℝ → ℂ := fun t => c + (t : ℂ) * (w - c)
  have ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, a t ∈ Metric.ball c r1 := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [a, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg ht.1]
    calc t * ‖w - c‖ ≤ 1 * ‖w - c‖ := by gcongr; exact ht.2
      _ < r1 := by rw [one_mul, ← dist_eq_norm]; exact hw
  refine ⟨fun t => φ (a t), ?_, ?_, ?_, ?_⟩
  · have hcd : ContDiffOn ℂ 1 φ (Metric.ball c r) := hφd.contDiffOn Metric.isOpen_ball
    have hcdR : ContDiffOn ℝ 1 φ (Metric.ball c r) := hcd.restrict_scalars ℝ
    have ha_cd : ContDiff ℝ 1 a :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    refine hcdR.comp ha_cd.contDiffOn ?_
    intro t ht
    exact (hball (ha t ht)).2.2
  · simp [a, hφp]
  · have hw1 : a 1 = w := by simp [a]
    simp only [hw1]
    have hwb : w ∈ Metric.ball c r := (hball (Metric.mem_ball.mpr hw)).2.2
    obtain ⟨hz, hk⟩ := hφ w hwb
    exact isAlgebraic_of_minor f σ e hf.1 (φ w) (fun i => hz (e i)) (by rw [hk]; exact hwalg)
      (hball (Metric.mem_ball.mpr hw)).2.1
  · intro t ht
    have hb := hball (ha t ht)
    exact ⟨(hφ _ hb.2.2).1, hb.1⟩

end TargetO.CurveLocal
