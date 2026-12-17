import Readings.propeller

/-! # Target O, family O50 (Gaussian propeller): reader C's sharpness sentence is false as written
(run 2026-12-17T1227Z).

Reader C defines the planar sector of cell `j` as
`|arg ((a + b i) * exp (-(2πj/3) : ℝ) * I)| < π/3`, where `exp` is applied to the complex cast of a REAL number:
`exp (-(2πj/3))` is a positive real, not the rotation `exp (-(2πj/3) i)`. Multiplying by a positive real does not
change `arg`, so the three cells `j = 0, 1, 2` are one and the same sector (`|arg (i z)| < π/3`, the sector of
opening `2π/3` centred at angle `-π/2`). A family whose first three cells coincide with a set of positive Gaussian
measure is not a partition up to null sets (`γ(A₀ ∩ A₁) = γ(A₀) > 0`), so no `A` satisfies reader C's
`reading_propeller_sharp`, already for `d = 2`, `k = 3` (`refute_C_sharp`).

Class: REFUTED-LEAN, a translation error of reader C (the intended rotation is `exp (θ i)`), not a defect of the
frozen statement, whose `propeller` cells are three distinct sectors written with `√3` inequalities. -/

namespace TargetO.PropellerC

open MeasureTheory Complex

/-- Reader C's cell condition does not depend on `j`: the factor `exp (-(2πj/3))` is a positive real. -/
theorem sectorCell_indep (j : ℕ) (a b : ℝ) : ReaderC.sectorCell j a b ↔ ReaderC.sectorCell 0 a b := by
  unfold ReaderC.sectorCell
  have key : ∀ t : ℝ, arg (Complex.mk a b * Complex.exp (t : ℂ) * I) = arg (Complex.mk a b * I) := by
    intro t
    rw [← ofReal_exp, mul_comm (Complex.mk a b) _, mul_assoc, arg_real_mul _ (Real.exp_pos t)]
  rw [key, key]

/-- The single sector of reader C, in the plane of the first two coordinates of `ℝ²`. -/
def S : Set (ReaderC.Euc 2) := {x | ReaderC.sectorCell 0 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)}

/-- The point `(0, -1)` (planar `-i`, so `i z = 1`) has a ball around it inside `S`. -/
theorem ball_sub_S : ∃ p : ReaderC.Euc 2, ∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ S := by
  let p : ReaderC.Euc 2 := EuclideanSpace.single ⟨1, by omega⟩ (-1)
  let φ : ReaderC.Euc 2 → ℂ := fun x => ((x ⟨0, by omega⟩ : ℝ) : ℂ) + ((x ⟨1, by omega⟩ : ℝ) : ℂ) * I
  have hφc : Continuous φ := by fun_prop
  have hp0 : p ⟨0, by omega⟩ = 0 := by simp [p]
  have hp1 : p ⟨1, by omega⟩ = -1 := by simp [p]
  have hφp : φ p * I = 1 := by
    simp only [φ, hp0, hp1]; push_cast; ring_nf; rw [I_sq]; ring
  have hcont : ContinuousAt (fun x => arg (φ x * I)) p := by
    apply ContinuousAt.comp (g := arg) (f := fun x => φ x * I)
    · rw [hφp]; exact continuousAt_arg one_mem_slitPlane
    · exact (hφc.mul continuous_const).continuousAt
  have h1 : ∀ᶠ x in nhds p, |arg (φ x * I)| < Real.pi / 3 := by
    have hval : arg (φ p * I) = 0 := by rw [hφp, arg_one]
    have : Set.Ioo (-(Real.pi / 3)) (Real.pi / 3) ∈ nhds (arg (φ p * I)) := by
      rw [hval]; exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [hcont.preimage_mem_nhds this] with x hx
    exact abs_lt.2 hx
  have h2 : ∀ᶠ x in nhds p, φ x ≠ 0 := by
    have hne : φ p ≠ 0 := by
      intro h; have := hφp; rw [h, zero_mul] at this; exact zero_ne_one this
    exact hφc.continuousAt.eventually_ne hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (h1.and h2)
  refine ⟨p, r, hr, fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := hball hx
  have hmk : Complex.mk (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) = φ x := mk_eq_add_mul_I _ _
  show ReaderC.sectorCell 0 _ _
  unfold ReaderC.sectorCell
  refine ⟨?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hx2
    rw [← hmk, hcon.1, hcon.2]; rfl
  · simp only [CharP.cast_eq_zero, mul_zero, zero_div, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
      mul_one]
    rw [hmk]; exact hx1

/-- Reader C's Gaussian charges `S` positively (its density is positive everywhere). -/
theorem S_pos : ReaderC.gaussMeasure 2 S ≠ 0 := by
  intro h0
  obtain ⟨p, r, hr, hsub⟩ := ball_sub_S
  have hac : (volume : Measure (ReaderC.Euc 2)) ≪ ReaderC.gaussMeasure 2 := by
    unfold ReaderC.gaussMeasure
    refine withDensity_absolutelyContinuous' ?_ ?_
    · unfold ReaderC.gaussDensity; fun_prop
    · exact Filter.Eventually.of_forall fun x => by
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; unfold ReaderC.gaussDensity; positivity
  exact (Metric.measure_ball_pos volume p hr).ne' (hac (measure_mono_null hsub h0))

/-- **Reader C's `reading_propeller_sharp` is false** (at `d = 2`, `k = 3`). -/
theorem refute_C_sharp : ¬ (type_of% @ReaderC.reading_propeller_sharp) := by
  intro h
  obtain ⟨A, hA, -, hcell, -⟩ := h 2 3 le_rfl le_rfl
  have hA0 : A 0 = S := by
    ext x; exact (hcell 0 (by decide) x).trans (sectorCell_indep _ _ _)
  have hA1 : A 1 = S := by
    ext x; exact (hcell 1 (by decide) x).trans (sectorCell_indep _ _ _)
  have h01 := hA.2.1 0 1 (by decide)
  rw [hA0, hA1, Set.inter_self] at h01
  exact S_pos h01

end TargetO.PropellerC

#print axioms TargetO.PropellerC.refute_C_sharp
