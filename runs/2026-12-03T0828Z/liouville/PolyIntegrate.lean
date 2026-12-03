import Mathlib

namespace HarmonicPI

open MvPolynomial

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def pd {n : ℕ} (i : Fin n) (f : E n → ℝ) : E n → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)
noncomputable def fP {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : E n → ℝ :=
  fun x => MvPolynomial.eval (fun i => x i) p

/-- The Fréchet derivative expands in partial derivatives. -/
lemma fderiv_apply_eq_sum_pd {n : ℕ} (u : E n → ℝ) (x v : E n) :
    fderiv ℝ u x v = ∑ i, v i * pd i u x := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp [map_sum, map_smul, pd, EuclideanSpace.basisFun_repr]

/-- Degree of a multi-index. -/
def deg {n : ℕ} (s : Fin n →₀ ℕ) : ℕ := ∑ i, s i

/-- Integration operator on polynomials: `monomial s a ↦ monomial s (a / (deg s + 1))`. -/
noncomputable def Iop {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ s ∈ p.support, monomial s (p.coeff s / ((deg s : ℝ) + 1))

lemma totalDegree_Iop_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (Iop p).totalDegree ≤ p.totalDegree := by
  unfold Iop
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun s hs => ?_
  refine (totalDegree_monomial_le _ _).trans ?_
  exact le_totalDegree hs

lemma eval_smul_monomial {n : ℕ} (s : Fin n →₀ ℕ) (a t : ℝ) (x : E n) :
    eval (fun i => (t • x) i) (monomial s a) = t ^ deg s * eval (fun i => x i) (monomial s a) := by
  rw [eval_monomial, eval_monomial, Finsupp.prod_pow, Finsupp.prod_pow]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, deg]
  ring

lemma continuous_eval_smul {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : E n) :
    Continuous fun t : ℝ => eval (fun i => (t • x) i) p := by
  have h1 : Continuous fun y : Fin n → ℝ => eval y p := MvPolynomial.continuous_eval p
  have h2 : Continuous fun t : ℝ => fun i => (t • x) i := by
    refine continuous_pi fun i => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    fun_prop
  exact h1.comp h2

lemma integral_eval_smul {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : E n) :
    ∫ t in (0:ℝ)..1, eval (fun i => (t • x) i) p = eval (fun i => x i) (Iop p) := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, Iop]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [eval_smul_monomial]
    rw [intervalIntegral.integral_mul_const, integral_pow]
    simp only [eval_monomial]
    have : (deg s : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    simp
  · intro s _
    exact (continuous_eval_smul _ x).intervalIntegrable _ _

lemma hasDerivAt_segment {n : ℕ} {u : E n → ℝ} (hu : Differentiable ℝ u) (x : E n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => u (t • x)) (∑ i, x i * pd i u (t • x)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  have := (hu (t • x)).hasFDerivAt.comp_hasDerivAt t h1
  rw [fderiv_apply_eq_sum_pd] at this
  exact this

theorem const_of_pd_zero {n : ℕ} {u : E n → ℝ} (hu : Differentiable ℝ u)
    (h : ∀ i, pd i u = 0) : ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ 0 ∧ u = fP q := by
  refine ⟨C (u 0), by simp, ?_⟩
  have hf : ∀ x, fderiv ℝ u x = 0 := by
    intro x
    ext v
    rw [fderiv_apply_eq_sum_pd]
    simp [h]
  funext x
  simp [fP, is_const_of_fderiv_eq_zero hu hf x 0]

theorem poly_of_pd_poly {n k : ℕ} {u : E n → ℝ} (hu : Differentiable ℝ u)
    (p : Fin n → MvPolynomial (Fin n) ℝ) (hp : ∀ i, (p i).totalDegree ≤ k)
    (h : ∀ i, pd i u = fP (p i)) : ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ k + 1 ∧ u = fP q := by
  refine ⟨C (u 0) + ∑ i, X i * Iop (p i), ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := (totalDegree_Iop_le (p i)).trans (hp i)
    have hX : (X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by simp
    omega
  · funext x
    have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => u (t • x))
        (∑ i, x i * eval (fun j => (t • x) j) (p i)) t := by
      intro t _
      have := hasDerivAt_segment hu x t
      simp only [h, fP] at this
      exact this
    have hint : IntervalIntegrable (fun t : ℝ => ∑ i, x i * eval (fun j => (t • x) j) (p i))
        MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_finsetSum _ fun i _ => ?_
      exact continuous_const.mul (continuous_eval_smul _ x)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_smul, zero_smul] at hftc
    rw [intervalIntegral.integral_finsetSum] at hftc
    · simp only [intervalIntegral.integral_const_mul, integral_eval_smul] at hftc
      simp only [fP, map_add, eval_C, map_sum, map_mul, eval_X]
      linarith
    · intro i _
      exact (continuous_const.mul (continuous_eval_smul _ x)).intervalIntegrable _ _

end HarmonicPI

#print axioms HarmonicPI.const_of_pd_zero
#print axioms HarmonicPI.poly_of_pd_poly
