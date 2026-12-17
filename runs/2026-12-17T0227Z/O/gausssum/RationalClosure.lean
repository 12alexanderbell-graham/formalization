import Mathlib
import Readings.gausssum
import OAI.NumberTheory.CubicMoment.Theta.CubicThetaMains
import Closure.GaussSumRationalSum

/-! # O127 rational form, step 5 (run 2026-12-17T0227Z): the rational-prime asymptotic, closed.

From the frozen `patterson_firstMoment` and step 4: `∑_{p ≤ X, p ≡ 1 (3)} S_p/(2√p) - (3/5) c_* X^{5/6}/log X`
is half of `(∑_{Nπ ≤ X} G(π) - (6/5) c_* X^{5/6}/log X) - R(X)`, with `‖R(X)‖ ≤ 2(√X + 1) = o(X^{5/6}/log X)`;
`c_* > 0` turns `o(X^{5/6}/log X)` into `o` of the main term, which is `IsEquivalent`. -/

namespace GaussSumRational

open Filter Asymptotics

/-- `√X + 1 = o(X^{5/6}/log X)`. -/
theorem sqrt_isLittleO :
    (fun X : ℝ => Real.sqrt X + 1) =o[atTop] OAI.CubicFirstMoment.firstMomentScale := by
  have hlog : (fun X : ℝ => Real.log X) =o[atTop] (fun X => X ^ ((1 : ℝ) / 3)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h1 : (fun X : ℝ => X ^ ((1 : ℝ) / 2) * Real.log X * (Real.log X)⁻¹) =o[atTop]
      (fun X : ℝ => X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 3) * (Real.log X)⁻¹) :=
    ((isBigO_refl (fun X : ℝ => X ^ ((1 : ℝ) / 2)) atTop).mul_isLittleO hlog).mul_isBigO (isBigO_refl _ _)
  have h2 : (fun X : ℝ => X ^ ((1 : ℝ) / 2)) =o[atTop] OAI.CubicFirstMoment.firstMomentScale := by
    refine h1.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have : Real.log X ≠ 0 := (Real.log_pos hX).ne'
      field_simp
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      unfold OAI.CubicFirstMoment.firstMomentScale
      rw [← Real.rpow_add hX, div_eq_mul_inv]; norm_num [div_eq_mul_inv]
  have h3 : (fun X : ℝ => Real.sqrt X + 1) =O[atTop] (fun X : ℝ => X ^ ((1 : ℝ) / 2)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
    linarith
  exact h3.trans_isLittleO h2

theorem cStar_pos : 0 < OAI.CubicFirstMoment.cStar := by
  unfold OAI.CubicFirstMoment.cStar
  exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)))

/-- The rational-prime asymptotic in the frozen vocabulary. -/
theorem rational_main (H : OAI.CubicFirstMoment.FirstMomentStatement) :
    (fun X : ℝ => (∑ p ∈ ratPrimes X, kummer p / (2 * (Real.sqrt p : ℂ))) -
        (((3 : ℝ) / 5 * OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.firstMomentScale X : ℝ) : ℂ))
      =o[atTop] OAI.CubicFirstMoment.firstMomentScale := by
  unfold OAI.CubicFirstMoment.FirstMomentStatement at H
  set R : ℝ → ℂ := fun X => ∑ z ∈ (OAI.CubicFirstMoment.primeCutoff X).filter
    (fun z => ¬ (OAI.CubicFirstMoment.normNat z).Prime), OAI.CubicFirstMoment.gaussAtPrime z
  have hR : R =o[atTop] OAI.CubicFirstMoment.firstMomentScale := by
    refine IsBigO.trans_isLittleO ?_ sqrt_isLittleO
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    refine (rest_bound X hX).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hs : (Nat.sqrt ⌊X⌋₊ : ℝ) ≤ Real.sqrt X := by
      rw [show (Nat.sqrt ⌊X⌋₊ : ℝ) = Real.sqrt ((Nat.sqrt ⌊X⌋₊ : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      have h1 : ((Nat.sqrt ⌊X⌋₊ : ℕ) : ℝ) ^ 2 ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.sqrt_le' ⌊X⌋₊
      exact h1.trans (Nat.floor_le hX)
    linarith
  have hsum := (H.sub hR).const_mul_left ((1 : ℂ) / 2)
  refine hsum.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  rw [split X hX]
  simp only [R]
  rw [show ∑ p ∈ ratPrimes X, kummer p / (2 * (Real.sqrt p : ℂ)) =
      (1 / 2) * ∑ p ∈ ratPrimes X, kummer p / (Real.sqrt p : ℂ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring]
  push_cast
  ring

/-- Reader A's rational form from the frozen first moment. -/
theorem A_rational_of (H : OAI.CubicFirstMoment.FirstMomentStatement) :
    type_of% @ReaderA.reading_rational := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < (3 : ℝ) / 5 * OAI.CubicFirstMoment.cStar := by have := cStar_pos; positivity
    have hv : OAI.CubicFirstMoment.firstMomentScale =O[atTop]
        (fun X : ℝ => (((3 : ℝ) / 5 * ReaderA.cStar * ReaderA.scale X : ℝ) : ℂ)) := by
      refine IsBigO.of_bound ((3 / 5 * OAI.CubicFirstMoment.cStar)⁻¹) (Eventually.of_forall fun X => ?_)
      have e1 : ReaderA.cStar = OAI.CubicFirstMoment.cStar := rfl
      have e2 : ReaderA.scale X = OAI.CubicFirstMoment.firstMomentScale X := rfl
      rw [e1, e2, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    refine ((rational_main H).trans_isBigO hv).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    have hset : ∀ p : ℕ, (p.Prime ∧ p % 3 = 1 ∧ (p : ℝ) ≤ X) ↔ p ∈ (ratPrimes X : Set ℕ) := by
      intro p
      simp only [ratPrimes, Finset.coe_filter, Nat.mem_primesLE, Set.mem_setOf_eq, Nat.le_floor_iff hX]
      tauto
    simp only [Pi.sub_apply]
    simp_rw [hset]
    rw [finsum_mem_coe_finset]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold ReaderA.S kummer ex ReaderA.e
    push_cast
    rfl
  · unfold ReaderA.cStar
    have hg : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp

/-- Reader A's rational-prime asymptotic, closed from the frozen `patterson_firstMoment` (resolved in the library
environment to the solution's theorem). -/
theorem closure_A_reading_rational : type_of% @ReaderA.reading_rational :=
  A_rational_of OAI.CubicFirstMoment.patterson_firstMoment

/-- The rational-prime asymptotic as an equivalence, in the frozen vocabulary. -/
theorem rational_equiv (H : OAI.CubicFirstMoment.FirstMomentStatement) :
    IsEquivalent atTop (fun X : ℝ => ∑ p ∈ ratPrimes X, kummer p / (2 * (Real.sqrt p : ℂ)))
      (fun X : ℝ => (((3 : ℝ) / 5 * OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.firstMomentScale X : ℝ) : ℂ)) := by
  have hpos : 0 < (3 : ℝ) / 5 * OAI.CubicFirstMoment.cStar := by have := cStar_pos; positivity
  have hv : OAI.CubicFirstMoment.firstMomentScale =O[atTop]
      (fun X : ℝ => (((3 : ℝ) / 5 * OAI.CubicFirstMoment.cStar * OAI.CubicFirstMoment.firstMomentScale X : ℝ) : ℂ)) := by
    refine IsBigO.of_bound ((3 / 5 * OAI.CubicFirstMoment.cStar)⁻¹) (Eventually.of_forall fun X => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hpos, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]
  exact (rational_main H).trans_isBigO hv

/-- Reader B's rational form. -/
theorem B_rational_of (H : OAI.CubicFirstMoment.FirstMomentStatement) :
    type_of% @ReaderB.readingRational := by
  refine ⟨?_, ?_⟩
  · refine ((rational_equiv H).congr_left ?_).congr_right ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
      have hs : ratPrimes X = (Finset.Iic ⌊X⌋₊).filter (fun p => p.Prime ∧ p % 3 = 1) := by
        ext p
        simp only [ratPrimes, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Iic]
        tauto
      rw [hs]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold ReaderB.S kummer ex ReaderB.e
      push_cast
      rfl
    · filter_upwards with X
      have e1 : ReaderB.cstar = OAI.CubicFirstMoment.cStar := rfl
      rw [e1]
      unfold OAI.CubicFirstMoment.firstMomentScale
      push_cast
      ring
  · unfold ReaderB.cstar
    have hg : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp

/-- Reader C's rational-prime asymptotic. -/
theorem C_rational_of (H : OAI.CubicFirstMoment.FirstMomentStatement) :
    type_of% @ReaderC.reading_rational_prime := by
  refine ((rational_equiv H).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    have hs : ratPrimes X = (Finset.range (⌊X⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ p % 3 = 1) := by
      ext p
      simp only [ratPrimes, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_range, Nat.lt_succ_iff]
      tauto
    rw [hs]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold ReaderC.kummerS kummer ex ReaderC.e
    push_cast
    rfl
  · filter_upwards with X
    rfl

theorem closure_B_readingRational : type_of% @ReaderB.readingRational :=
  B_rational_of OAI.CubicFirstMoment.patterson_firstMoment

theorem closure_C_reading_rational_prime : type_of% @ReaderC.reading_rational_prime :=
  C_rational_of OAI.CubicFirstMoment.patterson_firstMoment

end GaussSumRational

#print axioms GaussSumRational.A_rational_of
#print axioms GaussSumRational.B_rational_of
#print axioms GaussSumRational.C_rational_of
