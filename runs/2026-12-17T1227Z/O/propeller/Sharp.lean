import Readings.propeller
import Closure.Propeller
import ComparatorChallenges.GaussianPropeller

/-! # Target O, family O50 (Gaussian propeller): the sharpness sentence for readers A and B (run 2026-12-17T1227Z).

Run 2026-11-27T1428Z closed every reader's inequality and left the sharpness sentence open: the readers' sectors are
written with `Complex.arg` (reader A: `(-π/3, π/3]`, `(π/3, π]`, `(-π, -π/3]`; reader B: `arg + π` in
`(i·2π/3, (i+1)·2π/3]`), the frozen `propeller` with `√3` inequalities, and the two differ on the boundary rays.
Here: the three lines `x₁ = 0`, `x₁ = √3 x₀`, `x₁ = -√3 x₀` (each the kernel of a nonzero linear functional, so
Lebesgue-null, so Gaussian-null) carry every difference: off them, reader A's cell `i` is the frozen cell `i`, and
reader B's cell `i` is the frozen cell `τ i` (`τ = (0 2 1)` on the first three indices, identity elsewhere). Set
integrals over a.e.-equal sets agree, the functional is a sum over cells (invariant under `τ`), and the frozen
`all_partitions` gives the frozen value `9/(8π)`. The readers' cells form honest partitions (every `arg` lies in
`(-π, π]`). Closed: `sharp_A` (reader A's `readingPropellerSharp`, integrability included) and `sharp_B` (reader B's
`reading_propeller_sharp`). Reader C's sharpness reading is refuted (`RefuteC.lean`, same run). -/

open MeasureTheory Complex OAI.GaussianPropeller

namespace TargetO.PropellerSharp

theorem absArg_le_iff (z : ℂ) (hz : z ≠ 0) : |arg z| ≤ Real.pi / 3 ↔ |z.im| ≤ Real.sqrt 3 * z.re := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hmem : |arg z| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg _, abs_arg_le_pi z⟩
  have hp3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [← StrictAntiOn.le_iff_ge Real.strictAntiOn_cos hp3 hmem, Real.cos_abs, Real.cos_pi_div_three, cos_arg hz,
    le_div_iff₀ hr]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  constructor
  · intro h
    have ha : 0 ≤ z.re := by nlinarith
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.im + Real.sqrt 3 * z.re), sq_nonneg (z.im - Real.sqrt 3 * z.re), mul_nonneg hs.le ha]
  · intro h
    have ha : 0 ≤ z.re := by nlinarith [abs_nonneg z.im]
    have hb : z.im ^ 2 ≤ 3 * z.re ^ 2 := by
      have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
      nlinarith
    nlinarith [sq_nonneg (‖z‖ - 2 * z.re)]

theorem absArg_lt_iff (z : ℂ) (hz : z ≠ 0) : |arg z| < Real.pi / 3 ↔ |z.im| < Real.sqrt 3 * z.re := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hmem : |arg z| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg _, abs_arg_le_pi z⟩
  have hp3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [← StrictAntiOn.lt_iff_gt Real.strictAntiOn_cos hp3 hmem, Real.cos_abs, Real.cos_pi_div_three, cos_arg hz,
    lt_div_iff₀ hr]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  have hn0 : 0 ≤ ‖z‖ := norm_nonneg z
  constructor
  · intro h
    have ha : 0 < z.re := by nlinarith
    rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (z.im + Real.sqrt 3 * z.re), sq_nonneg (z.im - Real.sqrt 3 * z.re), mul_pos hs ha]
  · intro h
    have ha : 0 < z.re := by
      by_contra hc; push Not at hc; nlinarith [abs_nonneg z.im, mul_nonpos_of_nonneg_of_nonpos hs.le hc]
    have hb : z.im ^ 2 < 3 * z.re ^ 2 := by
      have h1 := (abs_lt.1 h)
      nlinarith [mul_pos hs ha]
    nlinarith [sq_nonneg (‖z‖ - 2 * z.re)]

/-! ## The three cells, pointwise off the three lines -/

theorem cell0_iff (z : ℂ) (hb : z.im ≠ 0) (hm : z.im ≠ -(Real.sqrt 3 * z.re)) :
    (-(Real.pi / 3) < arg z ∧ arg z ≤ Real.pi / 3) ↔ |z.im| ≤ Real.sqrt 3 * z.re := by
  have hz : z ≠ 0 := fun h => hb (by rw [h, zero_im])
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have ha : arg z < 0 := arg_neg_iff.2 hneg
    have habs : |arg z| = -arg z := abs_of_neg ha
    have him : |z.im| = -z.im := abs_of_neg hneg
    have := absArg_lt_iff z hz
    rw [habs, him] at this
    rw [him]
    constructor
    · rintro ⟨h1, -⟩; exact (this.1 (by linarith)).le
    · intro h
      have h' : -z.im < Real.sqrt 3 * z.re := lt_of_le_of_ne h (fun e => hm (by linarith))
      exact ⟨by linarith [this.2 h'], by linarith [Real.pi_pos]⟩
  · have ha : 0 ≤ arg z := arg_nonneg_iff.2 hpos.le
    have habs : |arg z| = arg z := abs_of_nonneg ha
    have := absArg_le_iff z hz
    rw [habs] at this
    constructor
    · rintro ⟨-, h2⟩; exact this.1 h2
    · intro h; exact ⟨by linarith [Real.pi_pos], this.2 h⟩

theorem cell1_iff (z : ℂ) (hb : z.im ≠ 0) (hp : z.im ≠ Real.sqrt 3 * z.re) :
    (Real.pi / 3 < arg z ∧ arg z ≤ Real.pi) ↔ (0 ≤ z.im ∧ Real.sqrt 3 * z.re ≤ z.im) := by
  have hz : z ≠ 0 := fun h => hb (by rw [h, zero_im])
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have ha : arg z < 0 := arg_neg_iff.2 hneg
    constructor
    · rintro ⟨h1, -⟩; linarith [Real.pi_pos]
    · rintro ⟨h1, -⟩; linarith
  · have ha : 0 ≤ arg z := arg_nonneg_iff.2 hpos.le
    have habs : |arg z| = arg z := abs_of_nonneg ha
    have him : |z.im| = z.im := abs_of_pos hpos
    have := absArg_le_iff z hz
    rw [habs, him] at this
    constructor
    · rintro ⟨h1, -⟩
      refine ⟨hpos.le, ?_⟩
      by_contra hc; push Not at hc
      linarith [this.2 hc.le]
    · rintro ⟨-, h2⟩
      have h2' : Real.sqrt 3 * z.re < z.im := lt_of_le_of_ne h2 (fun e => hp e.symm)
      refine ⟨?_, arg_le_pi z⟩
      by_contra hc; push Not at hc
      linarith [this.1 hc]

theorem cell2_iff (z : ℂ) (hb : z.im ≠ 0) :
    (-Real.pi < arg z ∧ arg z ≤ -(Real.pi / 3)) ↔ (z.im ≤ 0 ∧ Real.sqrt 3 * z.re ≤ -z.im) := by
  have hz : z ≠ 0 := fun h => hb (by rw [h, zero_im])
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have ha : arg z < 0 := arg_neg_iff.2 hneg
    have habs : |arg z| = -arg z := abs_of_neg ha
    have him : |z.im| = -z.im := abs_of_neg hneg
    have := absArg_lt_iff z hz
    rw [habs, him] at this
    constructor
    · rintro ⟨-, h2⟩
      refine ⟨hneg.le, ?_⟩
      by_contra hc; push Not at hc
      linarith [this.2 hc]
    · rintro ⟨-, h2⟩
      refine ⟨neg_pi_lt_arg z, ?_⟩
      by_contra hc; push Not at hc
      linarith [this.1 (by linarith)]
  · have ha : 0 ≤ arg z := arg_nonneg_iff.2 hpos.le
    constructor
    · rintro ⟨-, h2⟩; linarith [Real.pi_pos]
    · rintro ⟨h1, -⟩; linarith

/-! ## The null set -/

variable {d : ℕ}

/-- The line `x₁ = c x₀` in the plane of the first two coordinates (times the rest). -/
def lineSet (hd : 2 ≤ d) (c : ℝ) : Set (Space d) := {x | x ⟨1, by omega⟩ = c * x ⟨0, by omega⟩}

theorem lineSet_null (hd : 2 ≤ d) (c : ℝ) : (volume : Measure (Space d)) (lineSet hd c) = 0 := by
  let L : Space d →ₗ[ℝ] ℝ := (EuclideanSpace.proj (⟨1, by omega⟩ : Fin d) : Space d →L[ℝ] ℝ).toLinearMap -
    c • (EuclideanSpace.proj (⟨0, by omega⟩ : Fin d) : Space d →L[ℝ] ℝ).toLinearMap
  have hs : lineSet hd c = ((LinearMap.ker L : Submodule ℝ (Space d)) : Set (Space d)) := by
    ext x; simp [lineSet, L, sub_eq_zero]
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hmem : EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    simp [L, Fin.ext_iff] at hmem
  rw [hs]; exact Measure.addHaar_submodule volume _ hne

/-- Off the three lines. -/
theorem ae_off (hd : 2 ≤ d) : ∀ᵐ x ∂(gaussian d),
    x ∉ lineSet hd 0 ∧ x ∉ lineSet hd (Real.sqrt 3) ∧ x ∉ lineSet hd (-Real.sqrt 3) := by
  have hac : gaussian d ≪ (volume : Measure (Space d)) := by
    rw [TargetO.Propeller.frozen_gaussian d]; exact withDensity_absolutelyContinuous _ _
  have h : ∀ c, ∀ᵐ x ∂(gaussian d), x ∉ lineSet hd c := fun c =>
    measure_eq_zero_iff_ae_notMem.1 (hac (lineSet_null hd c))
  filter_upwards [h 0, h (Real.sqrt 3), h (-Real.sqrt 3)] with x h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- The planar point of `x`. -/
def pz (hd : 2 ≤ d) (x : Space d) : ℂ := ⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩⟩

theorem coord0 (hd : 2 ≤ d) (x : Space d) : coord 0 x = x ⟨0, by omega⟩ := by
  simp [coord, show 0 < d by omega]

theorem coord1 (hd : 2 ≤ d) (x : Space d) : coord 1 x = x ⟨1, by omega⟩ := by
  simp [coord, show 1 < d by omega]

/-- Off the three lines, membership in the frozen cell `j` is the `arg` condition of sector `j`. -/
theorem frozen_mem (hd : 2 ≤ d) {k : ℕ} (i : Fin k) (x : Space d)
    (hx : x ∉ lineSet hd 0 ∧ x ∉ lineSet hd (Real.sqrt 3) ∧ x ∉ lineSet hd (-Real.sqrt 3)) :
    x ∈ propeller d k i ↔
      ((i : ℕ) = 0 ∧ (-(Real.pi / 3) < arg (pz hd x) ∧ arg (pz hd x) ≤ Real.pi / 3)) ∨
      ((i : ℕ) = 1 ∧ (Real.pi / 3 < arg (pz hd x) ∧ arg (pz hd x) ≤ Real.pi)) ∨
      ((i : ℕ) = 2 ∧ (-Real.pi < arg (pz hd x) ∧ arg (pz hd x) ≤ -(Real.pi / 3))) := by
  obtain ⟨h0, h1, h2⟩ := hx
  simp only [lineSet, Set.mem_setOf_eq, zero_mul] at h0 h1 h2
  have hb : (pz hd x).im ≠ 0 := h0
  have hp : (pz hd x).im ≠ Real.sqrt 3 * (pz hd x).re := h1
  have hm : (pz hd x).im ≠ -(Real.sqrt 3 * (pz hd x).re) := by
    simp only [pz]; rw [← neg_mul]; exact h2
  rw [cell0_iff _ hb hm, cell1_iff _ hb hp, cell2_iff _ hb]
  simp only [pz, propeller, coord0 hd, coord1 hd]
  by_cases e0 : (i : ℕ) = 0
  · simp [e0]
  by_cases e1 : (i : ℕ) = 1
  · simp [e1]
  by_cases e2 : (i : ℕ) = 2
  · simp [e2]
  simp [e0, e1, e2]

/-! ## Reader A -/

theorem A_mem (hd : 2 ≤ d) {k : ℕ} (i : Fin k) (x : Space d) :
    x ∈ ReaderA.propeller d k hd i ↔
      ((i : ℕ) = 0 ∧ (-(Real.pi / 3) < arg (pz hd x) ∧ arg (pz hd x) ≤ Real.pi / 3)) ∨
      ((i : ℕ) = 1 ∧ (Real.pi / 3 < arg (pz hd x) ∧ arg (pz hd x) ≤ Real.pi)) ∨
      ((i : ℕ) = 2 ∧ (-Real.pi < arg (pz hd x) ∧ arg (pz hd x) ≤ -(Real.pi / 3))) := by
  simp only [ReaderA.propeller]
  by_cases e0 : (i : ℕ) = 0
  · simp [e0]; exact Iff.rfl
  by_cases e1 : (i : ℕ) = 1
  · simp [e1]; exact Iff.rfl
  by_cases e2 : (i : ℕ) = 2
  · simp [e2]; exact Iff.rfl
  simp [e0, e1, e2]

theorem A_ae (hd : 2 ≤ d) {k : ℕ} (i : Fin k) :
    ReaderA.propeller d k hd i =ᵐ[gaussian d] propeller d k i := by
  filter_upwards [ae_off hd] with x hx
  exact propext ((A_mem hd i x).trans (frozen_mem hd i x hx).symm)

/-- The sector index of a point (`0`, `1` or `2`). -/
noncomputable def idx (θ : ℝ) : ℕ :=
  if -(Real.pi / 3) < θ ∧ θ ≤ Real.pi / 3 then 0 else if Real.pi / 3 < θ then 1 else 2

theorem sector_iff (θ : ℝ) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) (j : ℕ) :
    ((j = 0 ∧ (-(Real.pi / 3) < θ ∧ θ ≤ Real.pi / 3)) ∨ (j = 1 ∧ (Real.pi / 3 < θ ∧ θ ≤ Real.pi)) ∨
      (j = 2 ∧ (-Real.pi < θ ∧ θ ≤ -(Real.pi / 3)))) ↔ j = idx θ := by
  unfold idx
  split_ifs with ha hb
  · constructor
    · rintro (⟨rfl, -⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> [rfl; linarith [ha.2, h.1]; linarith [ha.1, h.2]]
    · rintro rfl; exact Or.inl ⟨rfl, ha⟩
  · constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩) <;> [exact absurd h ha; rfl; linarith [h.2, Real.pi_pos]]
    · rintro rfl; exact Or.inr (Or.inl ⟨rfl, hb, h2⟩)
  · push Not at hb
    have : θ ≤ -(Real.pi / 3) := by
      by_contra hc; push Not at hc; exact ha ⟨hc, hb⟩
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, -⟩) <;> [exact absurd h ha; linarith [h.1]; rfl]
    · rintro rfl; exact Or.inr (Or.inr ⟨rfl, h1, this⟩)

theorem idx_lt (θ : ℝ) : idx θ < 3 := by unfold idx; split_ifs <;> omega

theorem A_partition (hd : 2 ≤ d) {k : ℕ} (hk : 3 ≤ k) : ReaderA.IsMeasurablePartition (ReaderA.propeller d k hd) := by
  have hmem : ∀ (i : Fin k) x, x ∈ ReaderA.propeller d k hd i ↔ (i : ℕ) = idx (arg (pz hd x)) := fun i x =>
    (A_mem hd i x).trans (sector_iff _ (neg_pi_lt_arg _) (arg_le_pi _) _)
  have hcont : Continuous (pz hd) := by
    have : pz hd = fun x : Space d => ((x ⟨0, by omega⟩ : ℝ) : ℂ) + ((x ⟨1, by omega⟩ : ℝ) : ℂ) * I := by
      funext x; exact mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  have hθ : Measurable fun x => arg (pz hd x) := measurable_arg.comp hcont.measurable
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · have : ReaderA.propeller d k hd i = (fun x => arg (pz hd x)) ⁻¹' {θ | (i : ℕ) = idx θ} := by
      ext x; exact hmem i x
    rw [this]
    have hidx : Measurable idx := by
      unfold idx
      exact Measurable.ite measurableSet_Ioc measurable_const
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
    have hs : {θ : ℝ | (i : ℕ) = idx θ} = idx ⁻¹' {(i : ℕ)} := by ext θ; simp [eq_comm]
    rw [hs]
    exact hθ (hidx (measurableSet_singleton _))
  · refine Set.disjoint_left.2 fun x hi hj => hij (Fin.ext ?_)
    rw [hmem] at hi hj; rw [hi, hj]
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    have hl : idx (arg (pz hd x)) < k := by have := idx_lt (arg (pz hd x)); omega
    exact ⟨⟨_, hl⟩, (hmem _ x).2 rfl⟩

/-- **Reader A's `readingPropellerSharp`, closed from the frozen `all_partitions`.** -/
theorem sharp_A (H : AllPartitions) : type_of% @ReaderA.readingPropellerSharp := by
  intro d k hd hk
  have hμ : gaussian d = ReaderA.gaussianMeasure d := TargetO.Propeller.frozen_gaussian d
  refine ⟨A_partition hd hk, fun i => ?_, ?_⟩
  · have : Integrable (fun x : Space d => x) (gaussian d) := by
      unfold gaussian; exact ProbabilityTheory.IsGaussian.integrable_id
    rw [hμ] at this
    exact this.integrableOn
  · have hv := (H.2 d k hd hk).2
    rw [TargetO.Propeller.value_eq _ _ hμ] at hv
    rw [← hv]
    unfold ReaderA.propellerFunctional ReaderA.centroid
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_congr_set (hμ ▸ A_ae hd i)]

/-! ## Reader B -/

/-- Reader B's sector index (cells by `arg + π` in `(i·2π/3, (i+1)·2π/3]`). -/
noncomputable def idxB (θ : ℝ) : ℕ := if θ ≤ -(Real.pi / 3) then 0 else if θ ≤ Real.pi / 3 then 1 else 2

theorem idxB_lt (θ : ℝ) : idxB θ < 3 := by unfold idxB; split_ifs <;> omega

theorem idx_of_idxB (θ : ℝ) :
    idx θ = if idxB θ = 0 then 2 else if idxB θ = 1 then 0 else 1 := by
  unfold idx idxB
  by_cases h1 : θ ≤ -(Real.pi / 3)
  · rw [if_neg (fun h => by linarith [h.1]), if_neg (by linarith [Real.pi_pos]), if_pos h1]; simp
  · have h1' : -(Real.pi / 3) < θ := lt_of_not_ge h1
    by_cases h2 : θ ≤ Real.pi / 3
    · rw [if_pos ⟨h1', h2⟩, if_neg h1, if_pos h2]; simp
    · rw [if_neg (fun h => h2 h.2), if_pos (lt_of_not_ge h2), if_neg h1, if_neg h2]; simp

/-- Reader B's cell condition, for reals. -/
theorem B_real (j : ℕ) (θ : ℝ) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    (j < 3 ∧ ((j : ℝ) * (2 * Real.pi / 3) < θ + Real.pi ∧ θ + Real.pi ≤ ((j : ℝ) + 1) * (2 * Real.pi / 3))) ↔
      j = idxB θ := by
  have hp := Real.pi_pos
  unfold idxB
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj
  · by_cases a : θ ≤ -(Real.pi / 3)
    · rw [if_pos a]; norm_num; constructor <;> linarith
    · rw [if_neg a]; constructor
      · rintro ⟨-, -, h⟩; norm_num at h; exfalso; exact a (by linarith)
      · intro h; split_ifs at h <;> omega
  · by_cases a : θ ≤ -(Real.pi / 3)
    · rw [if_pos a]; constructor
      · rintro ⟨-, h, -⟩; norm_num at h; linarith
      · omega
    · by_cases b : θ ≤ Real.pi / 3
      · rw [if_neg a, if_pos b]; norm_num; push Not at a; constructor <;> linarith
      · rw [if_neg a, if_neg b]; constructor
        · rintro ⟨-, -, h⟩; norm_num at h; exfalso; exact b (by linarith)
        · omega
  · by_cases a : θ ≤ -(Real.pi / 3)
    · rw [if_pos a]; constructor
      · rintro ⟨-, h, -⟩; norm_num at h; linarith
      · omega
    · by_cases b : θ ≤ Real.pi / 3
      · rw [if_neg a, if_pos b]; constructor
        · rintro ⟨-, h, -⟩; norm_num at h; linarith
        · omega
      · rw [if_neg a, if_neg b]; norm_num; push Not at b; constructor <;> linarith
  · constructor
    · rintro ⟨h, -⟩; omega
    · intro h; split_ifs at h <;> omega

theorem B_mem (n k : ℕ) (i : Fin k) (x : Space (n + 2)) :
    x ∈ ReaderB.propellerCell n k i ↔ (i : ℕ) = idxB (arg (pz (by omega) x)) := by
  have hθ1 := neg_pi_lt_arg (pz (d := n + 2) (by omega) x)
  have hθ2 := arg_le_pi (pz (d := n + 2) (by omega) x)
  exact B_real _ _ hθ1 hθ2

/-- `τ = (0 2 1)` on the first three indices: reader B's cell `i` is the frozen cell `τ i`. -/
def tau {k : ℕ} (hk : 3 ≤ k) : Equiv.Perm (Fin k) :=
  (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩).trans (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩)

theorem tau_val {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    ((tau hk i : Fin k) : ℕ) = if (i : ℕ) = 0 then 2 else if (i : ℕ) = 1 then 0 else if (i : ℕ) = 2 then 1 else (i : ℕ) := by
  simp only [tau, Equiv.trans_apply, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

theorem perm_iff (i m : ℕ) (hm : m < 3) :
    i = m ↔ (if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 1 else i) =
      (if m = 0 then 2 else if m = 1 then 0 else 1) := by
  by_cases hi : 3 ≤ i
  · rw [if_neg (by omega : ¬ i = 0), if_neg (by omega : ¬ i = 1), if_neg (by omega : ¬ i = 2)]
    constructor
    · intro h; omega
    · intro h; split_ifs at h <;> omega
  · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp

theorem B_ae (n k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    ReaderB.propellerCell n k i =ᵐ[gaussian (n + 2)] propeller (n + 2) k (tau hk i) := by
  filter_upwards [ae_off (d := n + 2) (by omega)] with x hx
  refine propext ((B_mem n k i x).trans ?_)
  rw [frozen_mem (by omega) _ x hx, sector_iff _ (neg_pi_lt_arg _) (arg_le_pi _), tau_val, idx_of_idxB]
  exact perm_iff _ _ (idxB_lt _)

theorem B_partition (n k : ℕ) (hk : 3 ≤ k) : ReaderB.IsMeasurablePartition k (ReaderB.propellerCell n k) := by
  have hd : 2 ≤ n + 2 := by omega
  have hmem := B_mem n k
  have hcont : Continuous (pz (d := n + 2) hd) := by
    have : pz (d := n + 2) hd = fun x : Space (n + 2) => ((x ⟨0, by omega⟩ : ℝ) : ℂ) + ((x ⟨1, by omega⟩ : ℝ) : ℂ) * I := by
      funext x; exact mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  have hθ : Measurable fun x => arg (pz (d := n + 2) hd x) := measurable_arg.comp hcont.measurable
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · have : ReaderB.propellerCell n k i = (fun x => arg (pz (d := n + 2) hd x)) ⁻¹' {θ | (i : ℕ) = idxB θ} := by
      ext x; exact hmem i x
    rw [this]
    have hidx : Measurable idxB := by
      unfold idxB
      exact Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    have hs : {θ : ℝ | (i : ℕ) = idxB θ} = idxB ⁻¹' {(i : ℕ)} := by ext θ; simp [eq_comm]
    rw [hs]
    exact hθ (hidx (measurableSet_singleton _))
  · refine Set.disjoint_left.2 fun x hi hj => hij (Fin.ext ?_)
    rw [hmem] at hi hj; rw [hi, hj]
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    have hl : idxB (arg (pz (d := n + 2) hd x)) < k := by have := idxB_lt (arg (pz (d := n + 2) hd x)); omega
    exact ⟨⟨_, hl⟩, (hmem _ x).2 rfl⟩

/-- **Reader B's `reading_propeller_sharp`, closed from the frozen `all_partitions`.** -/
theorem sharp_B (H : AllPartitions) : type_of% @ReaderB.reading_propeller_sharp := by
  intro n k hk
  have hμ : gaussian (n + 2) = ReaderB.gaussian (n + 2) := TargetO.Propeller.frozen_gaussian (n + 2)
  refine ⟨B_partition n k hk, ?_⟩
  have hv := (H.2 (n + 2) k (by omega) hk).2
  rw [TargetO.Propeller.value_eq _ _ hμ] at hv
  rw [← hv]
  unfold ReaderB.functional ReaderB.centroid
  rw [← Equiv.sum_comp (tau hk) (fun j => ‖∫ x in propeller (n + 2) k j, x ∂(ReaderB.gaussian (n + 2))‖ ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_set (hμ ▸ B_ae n k hk i)]

end TargetO.PropellerSharp

#print axioms TargetO.PropellerSharp.sharp_A
#print axioms TargetO.PropellerSharp.sharp_B
