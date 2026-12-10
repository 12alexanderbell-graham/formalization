import Mathlib
import Readings.borsuk
import ComparatorChallenges.BorsukNine

/-! # Target O, family O36 (Borsuk in dimension nine): helper lemmas for `Closure.Borsuk`
(run 2026-12-10T1028Z).

* `toE : Matrix (Fin 4) (Fin 4) ℝ → EuclideanSpace ℝ (Fin 4 × Fin 4)` (entries ↔ coordinates) carries every
  reader's `X` onto the frozen `projectorSet`; `fromE` is its inverse.
* Under Mathlib's scoped Frobenius instance (reader A) `toE` is an isometry; for readers B and C,
  `sqrt (trace ((A - B) * (A - B)))` is `dist (toE A) (toE B)` whenever `A - B` is symmetric (in particular on `X`).
* `phi : EuclideanSpace ℝ (Fin 4 × Fin 4) → EuclideanSpace ℝ (Fin 9)`: the six off-diagonal entries times `√2`
  and the traceless diagonal in the orthonormal basis `(1,-1,0,0)/√2, (1,1,-2,0)/√6, (1,1,1,-3)/√12`; it preserves
  distances on the trace-one symmetric hyperplane, hence on `projectorSet`.
-/

namespace TargetO.BorsukLemmas

open OAI.BorsukNine Metric

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Entries ↔ coordinates. -/
def toE (M : M4) : Matrix4 := WithLp.toLp 2 (fun ij => M ij.1 ij.2)

/-- Coordinates ↔ entries. -/
def fromE (x : Matrix4) : M4 := Matrix.of fun i j => x (i, j)

lemma fromE_toE (M : M4) : fromE (toE M) = M := rfl

lemma toE_fromE (x : Matrix4) : toE (fromE x) = x := rfl

lemma toE_sub (M N : M4) : toE (M - N) = toE M - toE N := rfl

lemma continuous_fromE : Continuous fromE :=
  continuous_pi fun i => continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous

lemma norm_toE (M : M4) : ‖toE M‖ = Real.sqrt (∑ i, ∑ j, M i j ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp [toE, Real.norm_eq_abs, sq_abs]

lemma trace_mul_self_of_symm (M : M4) (hM : ∀ i j, M i j = M j i) :
    Matrix.trace (M * M) = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM j i, sq]

/-! ## Frozen consequences -/

section frozen

variable (F : type_of% @main_theorem)
include F

lemma P_bounded : Bornology.IsBounded projectorSet := F.1.isBounded

lemma P_dist_le {x y : Matrix4} (hx : x ∈ projectorSet) (hy : y ∈ projectorSet) :
    dist x y ≤ Real.sqrt 2 := by
  rw [← F.2.2.1]; exact dist_le_diam_of_mem (P_bounded F) hx hy

lemma P_ediam : ediam projectorSet = ENNReal.ofReal (Real.sqrt 2) := by
  rw [← F.2.2.1, Metric.diam, ENNReal.ofReal_toReal]
  exact isBounded_iff_ediam_ne_top.1 (P_bounded F)

lemma P_symm_trace {x : Matrix4} (hx : x ∈ projectorSet) :
    (∀ i j : Fin 4, x (i, j) = x (j, i)) ∧ ∑ i : Fin 4, x (i, i) = 1 := F.2.1 hx

/-- The frozen "no ten small pieces", stated with extended diameters. -/
lemma no_cover (C : Fin 10 → Set Matrix4) (hsub : ∀ i, C i ⊆ projectorSet)
    (hcov : projectorSet ⊆ ⋃ i, C i) (hC : ∀ i, ediam (C i) < ENNReal.ofReal (Real.sqrt 2)) :
    False :=
  F.2.2.2 ⟨C, hsub, hcov, fun i => ENNReal.toReal_lt_of_lt_ofReal (hC i)⟩

end frozen

/-! ## Generic diameter facts -/

lemma ediam_lt_of_diam_lt {α : Type*} [PseudoMetricSpace α] {s : Set α} (hs : Bornology.IsBounded s)
    {r : ℝ} (hr : 0 < r) (h : diam s < r) : ediam s < ENNReal.ofReal r := by
  have : ediam s = ENNReal.ofReal (diam s) := by
    rw [Metric.diam, ENNReal.ofReal_toReal]; exact isBounded_iff_ediam_ne_top.1 hs
  rw [this]; exact (ENNReal.ofReal_lt_ofReal_iff hr).2 h

/-- A map preserving distances on `s` preserves extended diameters of subsets of `s`. -/
lemma ediam_image_of_dist_eq {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] (g : α → β)
    {s t : Set α} (h : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) = dist x y) (ht : t ⊆ s) :
    ediam (g '' t) = ediam t := by
  apply le_antisymm
  · refine ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist, h x (ht hx) y (ht hy), ← edist_dist]
    exact edist_le_ediam_of_mem hx hy
  · refine ediam_le fun x hx y hy => ?_
    rw [edist_dist, ← h x (ht hx) y (ht hy), ← edist_dist]
    exact edist_le_ediam_of_mem (Set.mem_image_of_mem g hx) (Set.mem_image_of_mem g hy)

/-- Reader C's `readingEDiam` of a distance function that agrees on `S` with a metric pulled back along `g`. -/
lemma readingEDiam_eq {α β : Type*} [PseudoMetricSpace β] (d : α → α → ℝ) (g : α → β) (S : Set α)
    (h : ∀ x ∈ S, ∀ y ∈ S, d x y = dist (g x) (g y)) :
    ReaderC.readingEDiam d S = ediam (g '' S) := by
  unfold ReaderC.readingEDiam
  apply le_antisymm
  · refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    rw [h x hx y hy, ← edist_dist]
    exact edist_le_ediam_of_mem (Set.mem_image_of_mem g hx) (Set.mem_image_of_mem g hy)
  · refine ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist, ← h x hx y hy]
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

lemma readingEDiam_mono {α : Type*} (d : α → α → ℝ) {S T : Set α} (h : S ⊆ T) :
    ReaderC.readingEDiam d S ≤ ReaderC.readingEDiam d T := by
  unfold ReaderC.readingEDiam
  exact iSup₂_le fun x hx => le_iSup₂_of_le (f := fun x (_ : x ∈ T) => ⨆ y ∈ T, ENNReal.ofReal (d x y))
    x (h hx) (iSup₂_le fun y hy => le_iSup₂_of_le (f := fun y (_ : y ∈ T) => ENNReal.ofReal (d x y))
      y (h hy) le_rfl)

lemma readingEDiam_dist {α : Type*} [PseudoMetricSpace α] (S : Set α) :
    ReaderC.readingEDiam dist S = ediam S := by
  rw [readingEDiam_eq dist id S (fun _ _ _ _ => rfl), Set.image_id]

/-! ## The readers' `X` -/

/-- Reader C's `X` (reader B's is the same set, `ReaderB.X_eq`). -/
lemma image_toE_C : toE '' ReaderC.readingX = projectorSet := by
  ext x
  constructor
  · rintro ⟨A, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 u, ?_, rfl⟩
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, hu]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Matrix.of fun i j => v i * v j, ⟨fun i => v i, ?_, rfl⟩, rfl⟩
    have := EuclideanSpace.real_norm_sq_eq v
    rw [hv] at this
    simpa using this.symm

lemma XB_eq : ReaderB.X = ReaderC.readingX := rfl

lemma image_toE_A : toE '' ReaderA.X = projectorSet := by
  ext x
  constructor
  · rintro ⟨A, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Matrix.vecMulVec v v, ⟨v, hv, rfl⟩, rfl⟩

lemma image_fromE {X : Set M4} (h : toE '' X = projectorSet) : fromE '' projectorSet = X := by
  rw [← h, Set.image_image]; simp [fromE_toE]

lemma mem_of_mem {X : Set M4} (h : toE '' X = projectorSet) {A : M4} (hA : A ∈ X) :
    toE A ∈ projectorSet := h ▸ Set.mem_image_of_mem toE hA

/-- On `X` (symmetric matrices) reader C's `readingFrob` is the Euclidean distance of `toE`. -/
lemma frob_eq_dist (F : type_of% @main_theorem) {A B : M4} (hA : toE A ∈ projectorSet)
    (hB : toE B ∈ projectorSet) :
    Real.sqrt (Matrix.trace ((A - B) * (A - B))) = dist (toE A) (toE B) := by
  rw [dist_eq_norm, ← toE_sub, norm_toE, trace_mul_self_of_symm]
  intro i j
  have h1 := (P_symm_trace F hA).1 i j
  have h2 := (P_symm_trace F hB).1 i j
  simp only [toE] at h1 h2
  simp [h1, h2]

/-! ## Reader A's Frobenius metric -/

section frob

open scoped Matrix.Norms.Frobenius

lemma frob_dist (A B : M4) : dist A B = dist (toE A) (toE B) := by
  rw [dist_eq_norm, dist_eq_norm, ← toE_sub, norm_toE, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

lemma isometry_toE : Isometry toE := Isometry.of_dist_eq fun A B => (frob_dist A B).symm

lemma isometry_fromE : Isometry fromE :=
  Isometry.of_dist_eq fun x y => by rw [frob_dist, toE_fromE, toE_fromE]

end frob

/-! ## The map to `ℝ⁹` -/

/-- Isometric coordinates of the trace-one symmetric hyperplane (up to translation). -/
noncomputable def phi (x : Matrix4) : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 ![Real.sqrt 2 * x (0, 1), Real.sqrt 2 * x (0, 2), Real.sqrt 2 * x (0, 3),
    Real.sqrt 2 * x (1, 2), Real.sqrt 2 * x (1, 3), Real.sqrt 2 * x (2, 3),
    Real.sqrt 2 / 2 * (x (0, 0) - x (1, 1)), Real.sqrt 6 / 6 * (x (0, 0) + x (1, 1) - 2 * x (2, 2)),
    Real.sqrt 3 / 6 * (x (0, 0) + x (1, 1) + x (2, 2) - 3 * x (3, 3))]

lemma phi_dist {x y : Matrix4} (hx : x ∈ traceOneSymmetric) (hy : y ∈ traceOneSymmetric) :
    dist (phi x) (phi y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  obtain ⟨hxs, hxt⟩ := hx
  obtain ⟨hys, hyt⟩ := hy
  simp only [Fin.sum_univ_four] at hxt hyt
  simp [phi, Fintype.sum_prod_type, Fin.sum_univ_succ, Real.dist_eq, sq_abs]
  rw [hxs 1 0, hxs 2 0, hxs 3 0, hxs 2 1, hxs 3 1, hxs 3 2,
    hys 1 0, hys 2 0, hys 3 0, hys 2 1, hys 3 1, hys 3 2]
  ring_nf
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [h2, h3, h6]
  set s := (x (0, 0) - y (0, 0)) + (x (1, 1) - y (1, 1)) + (x (2, 2) - y (2, 2)) + (x (3, 3) - y (3, 3))
  have hs : s = 0 := by simp only [s]; linarith
  linear_combination (-s / 4) * hs

/-! ## The nine-dimensional set `Y = phi '' projectorSet` -/

section nine

variable (F : type_of% @main_theorem)
include F

lemma phi_dist_P {x y : Matrix4} (hx : x ∈ projectorSet) (hy : y ∈ projectorSet) :
    dist (phi x) (phi y) = dist x y := phi_dist (F.2.1 hx) (F.2.1 hy)

lemma Y_ediam : ediam (phi '' projectorSet) = ENNReal.ofReal (Real.sqrt 2) := by
  rw [ediam_image_of_dist_eq phi (fun x hx y hy => phi_dist_P F hx hy) subset_rfl, P_ediam F]

lemma Y_bounded : Bornology.IsBounded (phi '' projectorSet) :=
  isBounded_iff_ediam_ne_top.2 (by rw [Y_ediam F]; exact ENNReal.ofReal_ne_top)

lemma Y_diam : diam (phi '' projectorSet) = Real.sqrt 2 := by
  rw [Metric.diam, Y_ediam F, ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]

/-- A cover of `Y` by ten pieces whose parts in `Y` have extended diameter `< √2` pulls back to a
forbidden cover of `projectorSet`. -/
lemma Y_no_cover (S : Fin 10 → Set (EuclideanSpace ℝ (Fin 9))) (hcov : phi '' projectorSet ⊆ ⋃ i, S i)
    (hS : ∀ i, ediam (S i ∩ phi '' projectorSet) < ENNReal.ofReal (Real.sqrt 2)) : False := by
  refine no_cover F (fun i => projectorSet ∩ phi ⁻¹' S i) (fun i => Set.inter_subset_left) ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov (Set.mem_image_of_mem phi hx))
    exact Set.mem_iUnion.2 ⟨i, hx, hi⟩
  · intro i
    rw [← ediam_image_of_dist_eq phi (fun x hx y hy => phi_dist_P F hx hy) Set.inter_subset_left]
    refine lt_of_le_of_lt (ediam_mono ?_) (hS i)
    rintro _ ⟨x, ⟨hx, hxS⟩, rfl⟩
    exact ⟨hxS, Set.mem_image_of_mem phi hx⟩

end nine

end TargetO.BorsukLemmas
