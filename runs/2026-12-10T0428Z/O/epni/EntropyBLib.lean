-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T1428Z/O/epni/ortho/EntropyB.lean with the comparator challenge import replaced by OpenAI's library
-- module OAI.InformationTheory.PhotonNumber.Inequality (which restates the challenge's declarations) and earlier
-- closure imports replaced by their library-environment copies (Closure.X -> Closure.XLib), so that library
-- theorems can be used alongside (a module cannot import both).
import OAI.InformationTheory.PhotonNumber.Inequality
import Closure.EpniBaseLib
import Closure.EpniSummableLib
import Closure.EpniBridgeBLib

namespace EpniEntropyB

open OAI.EntropyPhotonNumber Finset Filter Topology
open EpniSummable (fR cfc_frozen_eq re_inner_mono cfc_affine fR_upper fR_lower norm_numberKet)

noncomputable section

/-! ## 1. Generic Hilbert-space lemmas -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem aeval_eigen (T : E →L[ℂ] E) (x : E) (l : ℝ) (hx : T x = (l : ℂ) • x)
    (q : Polynomial ℝ) : (Polynomial.aeval T q) x = ((q.eval l : ℝ) : ℂ) • x := by
  have hpow : ∀ m : ℕ, (T ^ m) x = ((l ^ m : ℝ) : ℂ) • x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hx, smul_smul]
      push_cast
      ring_nf
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, ContinuousLinearMap.add_apply, hp, hq, Polynomial.eval_add, Complex.ofReal_add,
      add_smul]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, ContinuousLinearMap.mul_apply, hpow,
      Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, Polynomial.eval_monomial, ← Complex.coe_smul, smul_smul]
    push_cast
    ring_nf

/-- The real continuous functional calculus acts on an eigenvector by the eigenvalue. -/
theorem cfc_real_eigen (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (f : ℝ → ℝ) (hf : Continuous f)
    (x : E) (l : ℝ) (hx : T x = (l : ℂ) • x) : cfc f T x = ((f l : ℝ) : ℂ) • x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  have hl : |l| ≤ ‖T‖ := by
    have h1 : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 hx0)
  apply eq_of_forall_dist_le
  intro ε hε
  have hxp : 0 < ‖x‖ + 1 := by positivity
  set δ := ε / (2 * (‖x‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-‖T‖) ‖T‖ f hf.continuousOn δ hδ0
  have hnorm : ‖cfc f T - Polynomial.aeval T q‖ ≤ δ := by
    rw [← cfc_polynomial q T, ← cfc_sub f (fun y => q.eval y) T]
    refine norm_cfc_le hδ0.le fun y hy => ?_
    have hyR : ‖y‖ ≤ ‖T‖ := spectrum.norm_le_norm_of_mem hy
    rw [Real.norm_eq_abs] at hyR ⊢
    rw [abs_sub_comm]
    exact (hq y ⟨(abs_le.1 hyR).1, (abs_le.1 hyR).2⟩).le
  have key : cfc f T x - ((f l : ℝ) : ℂ) • x =
      (cfc f T - Polynomial.aeval T q) x + ((q.eval l - f l : ℝ) : ℂ) • x := by
    rw [ContinuousLinearMap.sub_apply, aeval_eigen T x l hx q, Complex.ofReal_sub, sub_smul]
    abel
  rw [dist_eq_norm, key]
  calc ‖(cfc f T - Polynomial.aeval T q) x + ((q.eval l - f l : ℝ) : ℂ) • x‖
      ≤ ‖(cfc f T - Polynomial.aeval T q) x‖ + ‖((q.eval l - f l : ℝ) : ℂ) • x‖ :=
        norm_add_le _ _
    _ ≤ δ * ‖x‖ + δ * ‖x‖ := by
        refine add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))) ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (hq l ⟨(abs_le.1 hl).1, (abs_le.1 hl).2⟩).le (norm_nonneg _)
    _ = ε * (‖x‖ / (‖x‖ + 1)) := by rw [hδ]; field_simp; ring
    _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one hxp).2 (by linarith))

theorem fR_continuous : Continuous fR := by
  unfold fR
  exact Real.continuous_mul_log.neg

/-- The frozen `cfc` acts on an eigenvector by `fR` of the eigenvalue. -/
theorem cfc_frozen_eigen (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (x : E) (l : ℝ)
    (hx : T x = (l : ℂ) • x) :
    cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T x = ((fR l : ℝ) : ℂ) • x := by
  rw [cfc_frozen_eq T hT]
  exact cfc_real_eigen T hT fR fR_continuous x l hx

theorem cfc_frozen_selfAdjoint (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T) := by
  rw [cfc_frozen_eq T hT]
  exact cfc_predicate fR T

/-- Splitting a quadratic form along finitely many orthonormal eigenvectors. -/
theorem split_form {ι : Type*} (B : E →L[ℂ] E)
    (hB : ∀ u v, inner ℂ (B u) v = inner ℂ u (B v))
    {ψ : ι → E} (hψ : Orthonormal ℂ ψ) (μ : ι → ℝ) (I : Finset ι)
    (hμ : ∀ i ∈ I, B (ψ i) = (μ i : ℂ) • ψ i) (v : E) :
    (inner ℂ v (B v)).re = ∑ i ∈ I, μ i * Complex.normSq (inner ℂ (ψ i) v) +
      (inner ℂ (v - ∑ i ∈ I, inner ℂ (ψ i) v • ψ i)
        (B (v - ∑ i ∈ I, inner ℂ (ψ i) v • ψ i))).re := by
  set c : ι → ℂ := fun i => inner ℂ (ψ i) v with hc
  set u := ∑ i ∈ I, c i • ψ i with hu
  set w := v - u with hw'
  have hw : ∀ j ∈ I, inner ℂ (ψ j) w = 0 := by
    intro j hj
    rw [hw', inner_sub_right, hu, hψ.inner_right_sum c hj, hc, sub_self]
  have hBu : B u = ∑ i ∈ I, (c i * μ i) • ψ i := by
    rw [hu, map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul, hμ i hi, smul_smul, mul_comm]
  have h1 : inner ℂ w (B u) = 0 := by
    rw [hBu, inner_sum]
    refine sum_eq_zero fun i hi => ?_
    rw [inner_smul_right, ← inner_conj_symm, hw i hi, map_zero, mul_zero]
  have h2 : inner ℂ u (B w) = 0 := by
    rw [← hB, hBu, sum_inner]
    refine sum_eq_zero fun i hi => ?_
    rw [inner_smul_left, hw i hi, mul_zero]
  have h3 : (inner ℂ u (B u)).re = ∑ i ∈ I, μ i * Complex.normSq (c i) := by
    rw [hBu, hu, hψ.inner_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  have hv : v = u + w := by rw [hw']; abel
  conv_lhs => rw [hv]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2, add_zero, zero_add,
    Complex.add_re, h3]

theorem re_inner_affine' (T : E →L[ℂ] E) (c d : ℝ) (x : E) :
    (inner ℂ x ((c • T + algebraMap ℝ (E →L[ℂ] E) d) x)).re =
      c * (inner ℂ x (T x)).re + d * ‖x‖ ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right]
  rw [Complex.add_re]
  congr 1
  · rw [← Complex.coe_smul, inner_smul_right]; simp
  · rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    norm_cast

theorem diag_upper' (T : E →L[ℂ] E) (hT : T.IsPositive) (x : E) (t : ℝ) (ht : 0 < t) :
    (inner ℂ x (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T x)).re ≤
      (-Real.log t - 1) * (inner ℂ x (T x)).re + t * ‖x‖ ^ 2 := by
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have h0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  rw [cfc_frozen_eq T hsa, ← re_inner_affine' T _ _ x, ← cfc_affine T hsa]
  apply re_inner_mono
  exact cfc_mono (hf := (Real.continuous_mul_log.neg).continuousOn) (hg := by fun_prop)
    (fun y hy => fR_upper t ht y (spectrum_nonneg_of_nonneg h0 hy))

theorem diag_lower' [Nontrivial E] (T : E →L[ℂ] E) (hT : T.IsPositive) (x : E) :
    (1 - ‖T‖) * (inner ℂ x (T x)).re ≤
      (inner ℂ x (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T x)).re := by
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have h0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  rw [cfc_frozen_eq T hsa]
  have h1 := re_inner_affine' T (1 - ‖T‖) 0 x
  rw [zero_mul, add_zero] at h1
  rw [← h1, ← cfc_affine T hsa]
  apply re_inner_mono
  exact cfc_mono (hf := by fun_prop) (hg := (Real.continuous_mul_log.neg).continuousOn)
    (fun y hy => by
      have hy0 := spectrum_nonneg_of_nonneg h0 hy
      have hyM : ‖y‖ ≤ ‖T‖ := spectrum.norm_le_norm_of_mem hy
      rw [Real.norm_of_nonneg hy0] at hyM
      simpa using fR_lower ‖T‖ y hy0 hyM)

end Generic

/-! ## 2. Real series helpers -/

theorem hasSum_of_ennreal {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (r : ℝ) (hr : 0 ≤ r)
    (h : ∑' a, ENNReal.ofReal (f a) = ENNReal.ofReal r) : HasSum f r := by
  have hs : Summable f := by
    have := ENNReal.summable_toReal (f := fun a => ENNReal.ofReal (f a))
      (by rw [h]; exact ENNReal.ofReal_ne_top)
    simpa [ENNReal.toReal_ofReal (h0 _)] using this
  have e := ENNReal.ofReal_tsum_of_nonneg h0 hs
  rw [h] at e
  have := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h0) hr).1 e
  rw [← this]
  exact hs.hasSum

theorem ennreal_swap {α β : Type*} (g : β → ℝ) (h : α → β → ℝ) (hg : ∀ b, 0 ≤ g b)
    (hh : ∀ a b, 0 ≤ h a b) (hpar : ∀ b, HasSum (fun a => h a b) 1) (F : α → ℝ)
    (hF : ∀ a, HasSum (fun b => g b * h a b) (F a)) :
    ∑' a, ENNReal.ofReal (F a) = ∑' b, ENNReal.ofReal (g b) := by
  calc ∑' a, ENNReal.ofReal (F a) = ∑' a, ∑' b, ENNReal.ofReal (g b * h a b) := by
        congr 1; funext a
        rw [← (hF a).tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun b => mul_nonneg (hg b) (hh a b)) (hF a).summable]
    _ = ∑' b, ∑' a, ENNReal.ofReal (g b * h a b) := ENNReal.tsum_comm
    _ = ∑' b, ENNReal.ofReal (g b) * ∑' a, ENNReal.ofReal (h a b) := by
        congr 1; funext b
        rw [← ENNReal.tsum_mul_left]
        congr 1; funext a
        rw [ENNReal.ofReal_mul (hg b)]
    _ = ∑' b, ENNReal.ofReal (g b) := by
        congr 1; funext b
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => hh a b) (hpar b).summable,
          (hpar b).tsum_eq, ENNReal.ofReal_one, mul_one]

/-! ## 3. The number-basis diagonals -/

section Fock

variable {n : ℕ} {ι : Type*}

/-- `|⟨ψ_i, k⟩|²`. -/
def qq (ψ : ι → Fock n) (i : ι) (k : NumberIndex n) : ℝ :=
  Complex.normSq (inner ℂ (ψ i) (numberKet k))

theorem qq_nonneg (ψ : ι → Fock n) (i : ι) (k : NumberIndex n) : 0 ≤ qq ψ i k :=
  Complex.normSq_nonneg _

theorem qq_parseval (ψ : ι → Fock n) (hψ : Orthonormal ℂ ψ) (i : ι) :
    HasSum (fun k => qq ψ i k) 1 := by
  have := lp.hasSum_norm (p := 2) (by norm_num) (ψ i)
  rw [hψ.1 i, Real.one_rpow] at this
  convert this using 1
  funext k
  unfold qq numberKet
  rw [← inner_conj_symm, lp.inner_single_left, Complex.normSq_conj, Complex.normSq_eq_norm_sq]
  simp

theorem entry_eq_inner (T : Fock n →L[ℂ] Fock n) (k : NumberIndex n) :
    entry T k k = inner ℂ (numberKet k) (T (numberKet k)) := rfl

/-- Per-`k` completeness: the trace condition forces `⟨k|ρ|k⟩ = ∑ᵢ pᵢ |⟨ψᵢ,k⟩|²`. -/
theorem diag_rho (S : State n) (ψ : ι → Fock n) (p : ι → ℝ) (hψ : Orthonormal ℂ ψ)
    (heig : ∀ i, S.op (ψ i) = (p i : ℂ) • ψ i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (k : NumberIndex n) : HasSum (fun i => p i * qq ψ i k) (entry S.op k k).re := by
  have hB : ∀ u v, inner ℂ (S.op u) v = inner ℂ u (S.op v) :=
    fun u v => S.positive.inner_left_eq_inner_right u v
  have hqle : ∀ i k, qq ψ i k ≤ 1 := fun i k =>
    le_hasSum (qq_parseval ψ hψ i) k (fun j _ => qq_nonneg ψ i j)
  have hsumm : ∀ k, Summable (fun i => p i * qq ψ i k) := fun k =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hp0 i) (qq_nonneg ψ i k))
      (fun i => mul_le_of_le_one_right (hp0 i) (hqle i k)) hp1.summable
  -- `E k ≤ D k`
  have hle : ∀ k, ∑' i, p i * qq ψ i k ≤ (entry S.op k k).re := by
    intro k
    refine hasSum_le_of_sum_le (hsumm k).hasSum fun I => ?_
    have h := split_form S.op hB hψ p I (fun i _ => heig i) (numberKet k)
    rw [← entry_eq_inner] at h
    have hpos : 0 ≤ (inner ℂ (numberKet k - ∑ i ∈ I, inner ℂ (ψ i) (numberKet k) • ψ i)
        (S.op (numberKet k - ∑ i ∈ I, inner ℂ (ψ i) (numberKet k) • ψ i))).re :=
      S.positive.re_inner_nonneg_right _
    unfold qq
    linarith
  -- total sums
  have hE : HasSum (fun k => ∑' i, p i * qq ψ i k) 1 := by
    refine hasSum_of_ennreal (fun k => tsum_nonneg fun i => mul_nonneg (hp0 i) (qq_nonneg ψ i k))
      1 zero_le_one ?_
    rw [ennreal_swap p (fun k i => qq ψ i k) hp0 (fun k i => qq_nonneg ψ i k)
      (qq_parseval ψ hψ) _ (fun k => (hsumm k).hasSum), ← ENNReal.ofReal_tsum_of_nonneg hp0
      hp1.summable, hp1.tsum_eq]
  have hdiff : HasSum (fun k => (entry S.op k k).re - ∑' i, p i * qq ψ i k) 0 := by
    have := S.trace_one.sub hE
    rwa [sub_self] at this
  have hk : (entry S.op k k).re - ∑' i, p i * qq ψ i k ≤ 0 :=
    le_hasSum hdiff k (fun j _ => sub_nonneg.2 (hle j))
  have heq : ∑' i, p i * qq ψ i k = (entry S.op k k).re := le_antisymm (hle k) (by linarith)
  rw [← heq]
  exact (hsumm k).hasSum

theorem fR_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ fR x := by
  have := Real.negMulLog_nonneg h0 h1
  unfold fR
  unfold Real.negMulLog at this
  linarith

/-- The frozen `cfc` diagonal: `⟨k|f(ρ)|k⟩ = ∑ᵢ f(pᵢ) |⟨ψᵢ,k⟩|²`. -/
theorem diag_cfc (S : State n) (ψ : ι → Fock n) (p : ι → ℝ) (hψ : Orthonormal ℂ ψ)
    (heig : ∀ i, S.op (ψ i) = (p i : ℂ) • ψ i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (k : NumberIndex n) :
    HasSum (fun i => fR (p i) * qq ψ i k)
      (entry (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) S.op) k k).re := by
  set A := cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) S.op with hAdef
  have hsa : IsSelfAdjoint S.op := S.positive.isSelfAdjoint
  have hAsa : IsSelfAdjoint A := cfc_frozen_selfAdjoint S.op hsa
  have hAB : ∀ u v, inner ℂ (A u) v = inner ℂ u (A v) := fun u v => hAsa.isSymmetric u v
  have hAeig : ∀ i, A (ψ i) = ((fR (p i) : ℝ) : ℂ) • ψ i := fun i =>
    cfc_frozen_eigen S.op hsa (ψ i) (p i) (heig i)
  have hB : ∀ u v, inner ℂ (S.op u) v = inner ℂ u (S.op v) :=
    fun u v => S.positive.inner_left_eq_inner_right u v
  have hId : ∀ u v, inner ℂ ((ContinuousLinearMap.id ℂ (Fock n)) u) v =
      inner ℂ u ((ContinuousLinearMap.id ℂ (Fock n)) v) := fun u v => rfl
  have hD := diag_rho S ψ p hψ heig hp0 hp1 k
  set e := numberKet k
  set w : Finset ι → Fock n := fun I => e - ∑ i ∈ I, inner ℂ (ψ i) e • ψ i
  set δ : Finset ι → ℝ := fun I => (entry S.op k k).re - ∑ i ∈ I, p i * qq ψ i k
  set R : Finset ι → ℝ := fun I => (entry A k k).re - ∑ i ∈ I, fR (p i) * qq ψ i k
  have hδw : ∀ I, δ I = (inner ℂ (w I) (S.op (w I))).re := by
    intro I
    have h := split_form S.op hB hψ p I (fun i _ => heig i) e
    simp only [δ, w, qq, entry_eq_inner]
    linarith
  have hRw : ∀ I, R I = (inner ℂ (w I) (A (w I))).re := by
    intro I
    have h := split_form A hAB hψ (fun i => fR (p i)) I (fun i _ => hAeig i) e
    simp only [R, w, qq, entry_eq_inner]
    linarith
  have hw1 : ∀ I, ‖w I‖ ^ 2 ≤ 1 := by
    intro I
    have h := split_form (ContinuousLinearMap.id ℂ (Fock n)) hId hψ (fun _ => 1) I
      (fun i _ => by simp) e
    have hn : ∀ x : Fock n, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
    simp only [ContinuousLinearMap.id_apply] at h
    rw [hn, hn, norm_numberKet k] at h
    have hnn : 0 ≤ ∑ i ∈ I, (1 : ℝ) * Complex.normSq (inner ℂ (ψ i) e) :=
      sum_nonneg fun i _ => mul_nonneg zero_le_one (Complex.normSq_nonneg _)
    simp only [w]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (entry S.op k k).re)).sub hD
    simpa [δ] using this
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      have h1 := hδ.const_mul (1 - ‖S.op‖)
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (lt_mem_nhds hb)] with I hI
      rw [hRw]
      exact lt_of_lt_of_le hI (by rw [hδw]; exact diag_lower' S.op S.positive (w I))
    · intro b hb
      have ht : 0 < b / 2 := by positivity
      have h1 := hδ.const_mul (-Real.log (b / 2) - 1)
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (gt_mem_nhds ht)] with I hI
      rw [hRw]
      have hup := diag_upper' S.op S.positive (w I) (b / 2) ht
      rw [← hδw] at hup
      have := mul_le_mul_of_nonneg_left (hw1 I) ht.le
      linarith
  have hfin : Tendsto (fun I : Finset ι => ∑ i ∈ I, fR (p i) * qq ψ i k) atTop
      (𝓝 (entry A k k).re) := by
    have := (tendsto_const_nhds (x := (entry A k k).re)).sub hR
    simpa [R] using this
  exact hfin

end Fock

/-! ## 4. The bridge -/

theorem entropyBridgeB : EpniClosure.EntropyBridgeB := by
  intro n S s hs hent
  obtain ⟨ι, _, ψ, p, hψ, heig, hp0, hp1, hsum⟩ := hent
  have hp1' : ∀ i, p i ≤ 1 := fun i => le_hasSum hp1 i (fun j _ => hp0 j)
  have hD := diag_cfc S ψ p hψ heig hp0 hp1
  have ha0 : ∀ k, 0 ≤ (entry (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) S.op) k k).re :=
    fun k => (hD k).nonneg fun i => mul_nonneg (fR_nonneg (hp0 i) (hp1' i)) (qq_nonneg ψ i k)
  have key := ennreal_swap (fun i => fR (p i)) (fun k i => qq ψ i k)
    (fun i => fR_nonneg (hp0 i) (hp1' i)) (fun k i => qq_nonneg ψ i k) (qq_parseval ψ hψ) _ hD
  have hneg : ∀ i, Real.negMulLog (p i) = fR (p i) := by
    intro i; unfold fR Real.negMulLog; ring
  simp only [hneg] at hsum
  rw [hsum] at key
  exact (hasSum_of_ennreal ha0 s hs key).tsum_eq

theorem closure_B_thm_epni_uncond : type_of% @ReaderB.Epni.reading_thm_epni :=
  EpniOrtho.closure_B_thm_epni' entropyBridgeB

theorem closure_B_abstract_epni_uncond : type_of% @ReaderB.Epni.reading_abstract_epni :=
  EpniOrtho.closure_B_abstract_epni' entropyBridgeB

end

end EpniEntropyB

#print axioms EpniEntropyB.cfc_real_eigen
#print axioms EpniEntropyB.entropyBridgeB
#print axioms EpniEntropyB.closure_B_thm_epni_uncond
#print axioms EpniEntropyB.closure_B_abstract_epni_uncond
