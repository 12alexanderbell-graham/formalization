import Closure.HarmonicDimLib
import Closure.HarmonicPolyBound
-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T0828Z/harmonicpoly/Liouville.lean with `import Closure.HarmonicDim` replaced by
-- `import Closure.HarmonicDimLib` (the same closure over OpenAI's library instead of the comparator challenge).

/-!
# `EuclideanRankBoundA` reduced to the polynomial Liouville theorem (O136, reader A), run 2026-12-03T0828Z

The closure's named bridge `HarmonicdimClosure.EuclideanRankBoundA` (reader A's Euclidean space
`ℋ_k(ℝⁿ, g_E)` has rank at most the printed count) is proved here from one standard analytic fact,
stated as the named `Prop` `LiouvillePoly`: a `C²` function on `ℝⁿ` with zero coordinate Laplacian and
`|u(x)| ≤ C (1 + ‖x‖)^k` is a polynomial of total degree `≤ k`. Everything between that fact and
reader A's definitions is proved:
* for the constant identity metric, reader A's Christoffel symbols vanish and its Laplace-Beltrami
  operator is the coordinate Laplacian `∑ᵢ ∂ᵢ∂ᵢ u` (`laplace_gEucl`);
* reader A's Riemannian distance for `g_E` is at most the Euclidean norm (the segment), so reader A's
  growth bound gives the Euclidean one (`riemDist_gEucl_le`);
* the coordinate partial of a polynomial function is the function of the formal partial
  (`pd_fP`), so a harmonic polynomial function comes from a polynomial in reader A's
  `harmonicPolys` (`MvPolynomial.funext`);
* the rank bound for harmonic polynomials (`HarmonicPolyBound.rank_span_le`).
-/

namespace HarmonicdimClosure

open MeasureTheory MvPolynomial OAI.HarmonicCounterexample
open scoped ContDiff

/-- Evaluation of a polynomial at the coordinates of a point of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fP {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ReaderA.E n → ℝ :=
  fun x => eval (fun i => x i) p

/-- Evaluation as a linear map into functions. -/
noncomputable def evalL (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] (ReaderA.E n → ℝ) where
  toFun := fP
  map_add' p q := by funext x; simp [fP]
  map_smul' c p := by funext x; simp [fP, smul_eq_C_mul]

theorem fP_hasFDerivAt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ∀ x : ReaderA.E n, ∃ L : ReaderA.E n →L[ℝ] ℝ, HasFDerivAt (fP p) L x ∧
      ∀ i, L (EuclideanSpace.single i 1) = fP (pderiv i p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro x
    refine ⟨0, ?_, fun i => by simp [fP]⟩
    have : fP (C a : MvPolynomial (Fin n) ℝ) = fun _ => a := by funext y; simp [fP]
    rw [this]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    intro x
    obtain ⟨L1, h1, e1⟩ := hp x
    obtain ⟨L2, h2, e2⟩ := hq x
    refine ⟨L1 + L2, ?_, fun i => ?_⟩
    · have : fP (p + q) = fun y => fP p y + fP q y := by funext y; simp [fP]
      rw [this]; exact h1.add h2
    · simp [e1, e2, fP]
  | mul_X p j hp =>
    intro x
    obtain ⟨L1, h1, e1⟩ := hp x
    have hj : HasFDerivAt (fun y : ReaderA.E n => y j) (EuclideanSpace.proj j : ReaderA.E n →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj j : ReaderA.E n →L[ℝ] ℝ).hasFDerivAt
    refine ⟨fP p x • (EuclideanSpace.proj j : ReaderA.E n →L[ℝ] ℝ) + x j • L1, ?_, fun i => ?_⟩
    · have : fP (p * X j) = fun y => fP p y * y j := by funext y; simp [fP]
      rw [this]; exact h1.mul hj
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, e1, smul_eq_mul,
        EuclideanSpace.coe_proj, Derivation.leibniz, pderiv_X, fP, map_add, map_smul, eval_X,
        PiLp.single_apply, Pi.single_apply, map_mul]
      by_cases h : i = j
      · subst h; simp <;> ring
      · simp [Ne.symm h] <;> ring

theorem fP_differentiable {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Differentiable ℝ (fP p) :=
  fun x => by obtain ⟨L, h, -⟩ := fP_hasFDerivAt p x; exact h.differentiableAt

theorem pd_fP {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    ReaderA.pd i (fP p) = fP (pderiv i p) := by
  funext x
  obtain ⟨L, h, e⟩ := fP_hasFDerivAt p x
  simp only [ReaderA.pd, h.fderiv, e]

/-- For the Euclidean metric reader A's Laplace-Beltrami operator is the coordinate Laplacian. -/
theorem laplace_gEucl {n : ℕ} (u : ReaderA.E n → ℝ) (x : ReaderA.E n) :
    ReaderA.laplaceBeltrami (ReaderA.gEucl n) u x = ∑ i, ReaderA.pd i (ReaderA.pd i u) x := by
  have hc : ∀ k i j, ReaderA.christoffel (ReaderA.gEucl n) k i j x = 0 := by
    intro k i j
    simp [ReaderA.christoffel, ReaderA.pd, ReaderA.gEucl]
  have hg : ReaderA.ginv (ReaderA.gEucl n) x = 1 := by simp [ReaderA.ginv, ReaderA.gEucl]
  simp only [ReaderA.laplaceBeltrami, hc, hg, mul_zero, Finset.sum_const_zero, sub_zero,
    Matrix.one_apply]
  simp

theorem curveLength_nonneg {n : ℕ} (g : ReaderA.MetricField n) (γ : ℝ → ReaderA.E n) :
    0 ≤ ReaderA.curveLength g γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

theorem riemDist_nonneg {n : ℕ} (g : ReaderA.MetricField n) (x y : ReaderA.E n) :
    0 ≤ ReaderA.riemDist g x y := by
  apply Real.sInf_nonneg
  rintro L ⟨γ, -, -, -, rfl⟩
  exact curveLength_nonneg g γ

/-- Reader A's distance for `g_E` is at most the Euclidean norm (the segment `t ↦ t • x`). -/
theorem riemDist_gEucl_le {n : ℕ} (x : ReaderA.E n) :
    ReaderA.riemDist (ReaderA.gEucl n) 0 x ≤ ‖x‖ := by
  have hmem : ‖x‖ ∈ {L : ℝ | ∃ γ : ℝ → ReaderA.E n, ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧ γ 1 = x ∧
      ReaderA.curveLength (ReaderA.gEucl n) γ = L} := by
    refine ⟨fun t => t • x, contDiff_id.smul contDiff_const, by simp, by simp, ?_⟩
    have hd : ∀ t : ℝ, deriv (fun t : ℝ => t • x) t = x := fun t => by
      simpa using ((hasDerivAt_id t).smul_const x).deriv
    have hs : Real.sqrt (∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * x i * x j) = ‖x‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      simp [Matrix.one_apply, ← sq]
    simp only [ReaderA.curveLength, ReaderA.gEucl, hd, hs]
    simp
  refine csInf_le ⟨0, ?_⟩ hmem
  rintro L ⟨γ, -, -, -, rfl⟩
  exact curveLength_nonneg _ γ

/-- **Named analytic fact (the polynomial Liouville theorem).** A `C²` function on `ℝⁿ` with zero
coordinate Laplacian and polynomial growth of order `k` is a polynomial of total degree `≤ k`.
Classical (mean-value property and Cauchy estimates); not in Mathlib (Mathlib has the mean-value
property only in the plane). -/
def LiouvillePoly : Prop :=
  ∀ (n k : ℕ) (u : ReaderA.E n → ℝ), ContDiff ℝ 2 u →
    (∀ x, ∑ i, ReaderA.pd i (ReaderA.pd i u) x = 0) →
    (∃ C : ℝ, ∀ x, |u x| ≤ C * (1 + ‖x‖) ^ k) →
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k ∧ u = fP p

/-- A polynomial whose function has zero coordinate Laplacian is algebraically harmonic. -/
theorem lap_zero_of_fP {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (h : ∀ x, ∑ i, ReaderA.pd i (ReaderA.pd i (fP p)) x = 0) :
    ∑ i, pderiv i (pderiv i p) = 0 := by
  apply MvPolynomial.funext
  intro x
  have := h (WithLp.toLp 2 x)
  simp only [pd_fP, fP] at this
  simpa [map_sum] using this

theorem euclideanRankBoundA_of_liouville (hL : LiouvillePoly) : EuclideanRankBoundA := by
  intro n k hn hk
  have hsub : ReaderA.harmonicGrowth (ReaderA.gEucl n) k ⊆
      evalL n '' ReaderA.harmonicPolys n k := by
    rintro u ⟨⟨hu2, hlap⟩, C, hC⟩
    have hlap' : ∀ x, ∑ i, ReaderA.pd i (ReaderA.pd i u) x = 0 := fun x => by
      rw [← laplace_gEucl]; exact hlap x
    have hC0 : 0 ≤ C := by
      have h0 := hC 0
      have hpos : 0 < (1 + ReaderA.riemDist (ReaderA.gEucl n) 0 0) ^ k :=
        pow_pos (by linarith [riemDist_nonneg (ReaderA.gEucl n) 0 0]) k
      by_contra hneg
      have : C * (1 + ReaderA.riemDist (ReaderA.gEucl n) 0 0) ^ k < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      linarith [abs_nonneg (u 0)]
    have hgrowth : ∃ C : ℝ, ∀ x, |u x| ≤ C * (1 + ‖x‖) ^ k := by
      refine ⟨C, fun x => (hC x).trans ?_⟩
      have h1 := riemDist_nonneg (ReaderA.gEucl n) 0 x
      have h2 := riemDist_gEucl_le x
      have h3 : (1 + ReaderA.riemDist (ReaderA.gEucl n) 0 x) ^ k ≤ (1 + ‖x‖) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      exact mul_le_mul_of_nonneg_left h3 hC0
    obtain ⟨p, hdeg, rfl⟩ := hL n k u hu2 hlap' hgrowth
    exact ⟨p, ⟨hdeg, lap_zero_of_fP p hlap'⟩, rfl⟩
  have hspan : Submodule.span ℝ (ReaderA.harmonicGrowth (ReaderA.gEucl n) k) ≤
      (Submodule.span ℝ (ReaderA.harmonicPolys n k)).map (evalL n) := by
    rw [Submodule.map_span]
    exact Submodule.span_mono hsub
  calc ReaderA.hdim (ReaderA.gEucl n) k
      ≤ Module.rank ℝ ((Submodule.span ℝ (ReaderA.harmonicPolys n k)).map (evalL n)) :=
        Submodule.rank_mono hspan
    _ ≤ Module.rank ℝ (Submodule.span ℝ (ReaderA.harmonicPolys n k)) := rank_map_le _ _
    _ ≤ (euclideanDimension n k : Cardinal) :=
        HarmonicPolyBound.rank_span_le hn hk (ReaderA.harmonicPolys n k) fun _ hp => hp

/-- Reader A's thm:main, modulo only the polynomial Liouville theorem. -/
theorem closure_A_reading_thm_main_of_liouville (hL : LiouvillePoly) :
    type_of% @ReaderA.reading_thm_main :=
  closure_A_reading_thm_main (euclideanRankBoundA_of_liouville hL)

end HarmonicdimClosure

#print axioms HarmonicdimClosure.euclideanRankBoundA_of_liouville
#print axioms HarmonicdimClosure.closure_A_reading_thm_main_of_liouville
