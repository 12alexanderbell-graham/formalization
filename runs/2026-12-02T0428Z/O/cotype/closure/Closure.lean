import Readings.cotype
import ComparatorChallenges.Cotype

/-! # Target O, family O81 (scope document 326): Theorem 1.1 of readers A, B, C closed against the frozen statement
`OAI.Cotype.mainTarget_proved` (run 2026-12-02T0428Z).

Links: the frozen sign is `true ↦ -1`, the readers' `true ↦ 1`; the Rademacher projection uses the sign twice and the
cotype inequality only through a norm, so both are unchanged (`rad_*`, `rsum_*`). The `L₂` norms are the same average
(`2^s` is the number of sign vectors; reader B writes the square root as a power one half). The frozen constants are
nonnegative and reader A's `K`-convexity starts at `s = 1`: a reader's constant `K` gives the frozen one `max K 0`
(at `s = 0` the projection is zero). Reader A's approximation property (some `c < δ` bounds `‖Sx - x‖`) implies the
frozen one; readers B and C state the frozen one. The readers' forward implication without the approximation
property has no frozen statement (coverage gap, not closed). -/

open OAI.Cotype

namespace TargetO.Cotype

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem card_cube (s : ℕ) : (Fintype.card (Fin s → Bool) : ℝ) = 2 ^ s := by simp

theorem sign_eq (b : Bool) : sign b = -(if b then (1 : ℝ) else -1) := by cases b <;> simp [sign]

theorem cubeL2_nonneg {s : ℕ} (f : Cube s → X) : 0 ≤ cubeL2 X f := Real.sqrt_nonneg _

/-- The frozen projection at `s = 0` is zero. -/
theorem cubeL2_rad_zero (f : Cube 0 → X) : cubeL2 X (radProjection X f) = 0 := by
  simp [cubeL2, radProjection, rademacherSum, average]


/-! ## Reader A -/

theorem l2_A {s : ℕ} (f : Cube s → X) : ReaderA.l2Norm s f = cubeL2 X f := by
  simp only [ReaderA.l2Norm, ReaderA.signExpect, cubeL2, average, smul_eq_mul, card_cube]
  rw [div_eq_inv_mul]

theorem rad_A {s : ℕ} (f : Cube s → X) : ReaderA.radProj s f = radProjection X f := by
  funext ε
  simp only [ReaderA.radProj, radProjection, rademacherSum, moment, average, card_cube, ReaderA.sgn, sign_eq,
    neg_smul, Finset.sum_neg_distrib, smul_neg, neg_neg]

theorem rsum_A {s : ℕ} (y : Fin s → X) (ε : Cube s) :
    ‖∑ i, ReaderA.sgn (ε i) • y i‖ = ‖rademacherSum X y ε‖ := by
  simp only [rademacherSum, sign_eq, ReaderA.sgn, neg_smul, Finset.sum_neg_distrib, norm_neg]

theorem kconvex_A : ReaderA.KConvex X ↔ KConvex X := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨max K 0, le_max_right _ _, fun n f => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [cubeL2_rad_zero]; exact mul_nonneg (le_max_right _ _) (cubeL2_nonneg f)
    · have := hK n hn f
      rw [l2_A, l2_A, rad_A] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cubeL2_nonneg f))
  · rintro ⟨K, -, hK⟩
    exact ⟨K, fun s _ f => by rw [l2_A, l2_A, rad_A]; exact hK s f⟩

theorem cotype_A (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (∃ q : ℝ, 2 ≤ q ∧ ReaderA.CotypeFinite Y q) ↔ FiniteCotype Y := by
  constructor
  · rintro ⟨q, hq, C, hC⟩
    refine ⟨q, hq, max C 0, le_max_right _ _, fun n x => ?_⟩
    have := hC n x
    have h2 : ReaderA.signExpect n (fun ε => ‖∑ i, ReaderA.sgn (ε i) • x i‖ ^ 2) =
        average (fun ε => ‖rademacherSum Y x ε‖ ^ 2) := by
      simp only [ReaderA.signExpect, average, smul_eq_mul, card_cube, rsum_A]; rw [div_eq_inv_mul]
    rw [h2] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · rintro ⟨q, hq, C, -, hC⟩
    refine ⟨q, hq, C, fun n x => ?_⟩
    have h2 : ReaderA.signExpect n (fun ε => ‖∑ i, ReaderA.sgn (ε i) • x i‖ ^ 2) =
        average (fun ε => ‖rademacherSum Y x ε‖ ^ 2) := by
      simp only [ReaderA.signExpect, average, smul_eq_mul, card_cube, rsum_A]; rw [div_eq_inv_mul]
    rw [h2]; exact hC n x

theorem closure_A (hF : type_of% @mainTarget_proved.{u}) : type_of% @ReaderA.reading_thm_main.{u} := by
  intro X _ _ _ _ hAP
  have hAP' : ApproximationProperty X := fun M hM δ hδ => by
    obtain ⟨S, hS, c, hc, hb⟩ := hAP M hM δ hδ
    exact ⟨S, hS, fun x hx => (hb x hx).trans_lt hc⟩
  rw [kconvex_A, cotype_A, cotype_A]
  exact hF hAP'

/-! ## Reader B -/

theorem l2_B {s : ℕ} (f : Cube s → X) : ReaderB.l2 f = cubeL2 X f := by
  simp only [ReaderB.l2, ReaderB.cubeE, cubeL2, average, smul_eq_mul, pow_two]
  rw [Real.sqrt_eq_rpow]

theorem rad_B {s : ℕ} (f : Cube s → X) : ReaderB.radProj f = radProjection X f := by
  funext ε
  simp only [ReaderB.radProj, radProjection, rademacherSum, moment, average, ReaderB.sgn, sign_eq,
    neg_smul, Finset.sum_neg_distrib, smul_neg, neg_neg]

theorem kconvex_B : ReaderB.IsKConvex X ↔ KConvex X := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨max K 0, le_max_right _ _, fun n f => ?_⟩
    have := hK n f
    rw [l2_B, l2_B, rad_B] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cubeL2_nonneg f))
  · rintro ⟨K, -, hK⟩
    exact ⟨K, fun s f => by rw [l2_B, l2_B, rad_B]; exact hK s f⟩

theorem cube_B (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (x : Fin n → Y) :
    (ReaderB.cubeE (fun e => ‖∑ i, ReaderB.sgn (e i) • x i‖ ^ (2 : ℕ))) ^ (1 / (2 : ℝ)) =
      cubeL2 Y (rademacherSum Y x) := by
  simp only [ReaderB.cubeE, cubeL2, average, smul_eq_mul, rademacherSum, sign_eq, ReaderB.sgn, neg_smul,
    Finset.sum_neg_distrib, norm_neg]
  rw [Real.sqrt_eq_rpow]

theorem cotype_B (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ReaderB.HasFiniteCotype Y ↔ FiniteCotype Y := by
  constructor
  · rintro ⟨q, hq, C, hC⟩
    refine ⟨q, hq, max C 0, le_max_right _ _, fun n x => ?_⟩
    have := hC n x
    rw [cube_B] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cubeL2_nonneg _))
  · rintro ⟨q, hq, C, -, hC⟩
    exact ⟨q, hq, C, fun n x => by rw [cube_B]; exact hC n x⟩

theorem closure_B (hF : type_of% @mainTarget_proved.{u}) : type_of% @ReaderB.readingMain.{u} := by
  intro X _ _ _ _ hAP
  rw [kconvex_B, cotype_B, cotype_B]
  exact hF hAP

/-! ## Reader C -/

theorem l2_C {s : ℕ} (f : Cube s → X) : ReaderC.L2norm f = cubeL2 X f := rfl

theorem rad_C {s : ℕ} (f : Cube s → X) : ReaderC.radProj f = radProjection X f := by
  funext ε
  simp only [ReaderC.radProj, ReaderC.cubeAvg, radProjection, rademacherSum, moment, average, ReaderC.sgnB,
    sign_eq, neg_smul, Finset.sum_neg_distrib, smul_neg, neg_neg]

theorem kconvex_C : ReaderC.KConvex X ↔ KConvex X := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨max K 0, le_max_right _ _, fun n f => ?_⟩
    have := hK n f
    rw [l2_C, l2_C, rad_C] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cubeL2_nonneg f))
  · rintro ⟨K, -, hK⟩
    exact ⟨K, fun s f => by rw [l2_C, l2_C, rad_C]; exact hK s f⟩

theorem cube_C (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (x : Fin n → Y) :
    Real.sqrt (ReaderC.cubeAvg (s := n) (fun b => ‖∑ i, ReaderC.sgnB (b i) • x i‖ ^ 2)) =
      cubeL2 Y (rademacherSum Y x) := by
  simp only [ReaderC.cubeAvg, cubeL2, average, rademacherSum, sign_eq, ReaderC.sgnB, neg_smul,
    Finset.sum_neg_distrib, norm_neg]

theorem cotype_C (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : ℝ) (hq : 2 ≤ q) :
    ReaderC.HasFiniteCotype Y q ↔ HasCotype Y q := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨hq, max C 0, le_max_right _ _, fun n x => ?_⟩
    have := hC n x
    rw [cube_C] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cubeL2_nonneg _))
  · rintro ⟨-, C, -, hC⟩
    exact ⟨C, fun n x => by rw [cube_C]; exact hC n x⟩

theorem closure_C (hF : type_of% @mainTarget_proved.{u}) : type_of% @ReaderC.reading_O81_thm11.{u} := by
  intro X _ _ _ _ hAP
  rw [kconvex_C, hF hAP]
  constructor
  · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    exact ⟨q, r, hq.1, hr.1, (cotype_C X q hq.1).2 hq, (cotype_C _ r hr.1).2 hr⟩
  · rintro ⟨q, r, hq, hr, h1, h2⟩
    exact ⟨⟨q, (cotype_C X q hq).1 h1⟩, ⟨r, (cotype_C _ r hr).1 h2⟩⟩

end TargetO.Cotype

#print axioms TargetO.Cotype.closure_A
#print axioms TargetO.Cotype.closure_B
#print axioms TargetO.Cotype.closure_C
