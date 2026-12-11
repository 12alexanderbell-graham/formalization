import Closure.Bridge4Defs

/-! # The rounded Gaussian error law of the frozen LWE, modulo `q`, against the readers' weights

Writer W3, run 2026-12-11T0228Z. Same statements as `Bridge4GaussIface.lean`. For `s > 0` the frozen
`realGaussian s` has variance `s²/(2π)` and density `exp(-π x²/s²)/s`; the mass of `t : ZMod q` under the pushed
law is the Gaussian measure of `{x | round x ≡ t}`, a disjoint union of the intervals `[j - 1/2, j + 1/2)`. -/

open QL QL.Common
open MeasureTheory ProbabilityTheory

namespace Bridge4

private lemma var_ne (s : ℝ) (hs : 0 < s) : (s ^ 2 / (2 * Real.pi)).toNNReal ≠ 0 := by
  have : 0 < s ^ 2 / (2 * Real.pi) := by positivity
  exact (Real.toNNReal_pos.2 this).ne'

private lemma pdf_eq (s : ℝ) (hs : 0 < s) (x : ℝ) :
    gaussianPDFReal 0 (s ^ 2 / (2 * Real.pi)).toNNReal x = Real.exp (-Real.pi * x ^ 2 / s ^ 2) / s := by
  have hv : ((s ^ 2 / (2 * Real.pi)).toNNReal : ℝ) = s ^ 2 / (2 * Real.pi) :=
    Real.coe_toNNReal _ (by positivity)
  rw [gaussianPDFReal_def]
  simp only [hv, sub_zero]
  have h1 : 2 * Real.pi * (s ^ 2 / (2 * Real.pi)) = s ^ 2 := by field_simp
  have h2 : -x ^ 2 / (2 * (s ^ 2 / (2 * Real.pi))) = -Real.pi * x ^ 2 / s ^ 2 := by field_simp
  rw [h1, h2, Real.sqrt_sq hs.le]
  ring

private lemma total (s : ℝ) (hs : 0 < s) : ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2 / s ^ 2) = s := by
  have h : ∀ x : ℝ, -Real.pi * x ^ 2 / s ^ 2 = -(Real.pi / s ^ 2) * x ^ 2 := fun x => by ring
  simp_rw [h]
  have h3 : Real.pi / (Real.pi / s ^ 2) = s ^ 2 := by field_simp
  rw [integral_gaussian, h3, Real.sqrt_sq hs.le]

private lemma meas_floor : Measurable fun e : ℝ => ⌊(1 / 2 : ℝ) + e⌋ :=
  (measurable_const.add measurable_id).floor

private lemma mass_eq (q : ℕ) [NeZero q] (s : ℝ) (t : ZMod q) :
    ((floorLaw s (1 / 2)).map fun z : ℤ => (z : ZMod q)) t =
      realGaussian s ((fun e : ℝ => ⌊(1 / 2 : ℝ) + e⌋) ⁻¹' ((fun z : ℤ => (z : ZMod q)) ⁻¹' {t})) := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete), floorLaw,
    Measure.toPMF_toMeasure, Measure.map_apply meas_floor (MeasurableSet.of_discrete)]

private lemma cast_eq_iff (q : ℕ) [NeZero q] (z : ℤ) (t : ZMod q) :
    (z : ZMod q) = t ↔ z % (q : ℤ) = (t.val : ℤ) := by
  rw [← ZMod.val_intCast]
  constructor
  · rintro rfl; rfl
  · intro h; exact ZMod.val_injective q (by exact_mod_cast h)

private lemma cast_eq_iff' (q : ℕ) [NeZero q] (z : ℤ) (t : ZMod q) :
    (z : ZMod q) = t ↔ ∃ k : ℤ, z = (t.val : ℤ) + k * q := by
  rw [cast_eq_iff]
  constructor
  · intro h
    exact ⟨z / q, by rw [← h]; linear_combination (Int.emod_add_mul_ediv z q).symm⟩
  · rintro ⟨k, rfl⟩
    rw [Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt t)

private lemma toReal_eq_integral (s : ℝ) (hs : 0 < s) (S : Set ℝ) :
    (realGaussian s S).toReal = ∫ x in S, Real.exp (-Real.pi * x ^ 2 / s ^ 2) / s := by
  rw [realGaussian, gaussianReal_apply_eq_integral _ (var_ne s hs),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  simp_rw [pdf_eq s hs]

theorem gauss_A (q : ℕ) [NeZero q] (s : ℝ) (hs : 0 < s) (t : ZMod q) :
    (((floorLaw s (1 / 2)).map fun z : ℤ => (z : ZMod q)) t).toReal = ReaderLat4A.roundedGaussMod q s t.val := by
  have hset : ((fun e : ℝ => ⌊(1 / 2 : ℝ) + e⌋) ⁻¹' ((fun z : ℤ => (z : ZMod q)) ⁻¹' {t})) =
      {x : ℝ | (round x : ℤ) % (q : ℤ) = ((t.val : ℕ) : ℤ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, round_eq, add_comm x]
    exact cast_eq_iff q _ t
  rw [mass_eq, hset, toReal_eq_integral s hs, ReaderLat4A.roundedGaussMod, ReaderLat4A.gaussMass,
    integral_div, total s hs]

theorem gauss_B (q : ℕ) [NeZero q] (s : ℝ) (hs : 0 < s) (t : ZMod q) :
    (((floorLaw s (1 / 2)).map fun z : ℤ => (z : ZMod q)) t).toReal = ReaderLat4B.errWeight q s t.val := by
  set j : ℤ → ℤ := fun k => (t.val : ℤ) + k * q with hj
  have hset : ((fun e : ℝ => ⌊(1 / 2 : ℝ) + e⌋) ⁻¹' ((fun z : ℤ => (z : ZMod q)) ⁻¹' {t})) =
      ⋃ k : ℤ, (fun e : ℝ => ⌊(1 / 2 : ℝ) + e⌋) ⁻¹' {j k} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, hj]
    exact cast_eq_iff' q _ t
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ => (fun e : ℝ => ⌊(1 / 2 : ℝ) + e⌋) ⁻¹' {j k}) := by
    intro k l hkl
    refine Disjoint.preimage _ (Set.disjoint_singleton.2 fun h => hkl ?_)
    have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
    simp only [hj, add_right_inj] at h
    exact mul_right_cancel₀ hq h
  rw [mass_eq, hset, measure_iUnion hdisj fun k => meas_floor (measurableSet_singleton _),
    ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _, ReaderLat4B.errWeight]
  refine tsum_congr fun k => ?_
  have hI : (fun e : ℝ => ⌊(1 / 2 : ℝ) + e⌋) ⁻¹' {j k} = Set.Ico ((j k : ℝ) - 1 / 2) ((j k : ℝ) + 1 / 2) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Int.floor_eq_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hI, toReal_eq_integral s hs, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ReaderLat4B.gaussRound]

end Bridge4

#print axioms Bridge4.gauss_A
#print axioms Bridge4.gauss_B
