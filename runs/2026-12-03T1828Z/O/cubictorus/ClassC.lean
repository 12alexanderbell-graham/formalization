import Closure.CubicTorusClassCore

/-!
# O126: reader C's classification readings (target O, run 2026-12-03T1828Z)

Reader C models torus sets as `ℤ³`-periodic subsets of `Fin 3 → ℝ`, isometries as explicit signed
permutations plus translations (`ReaderC.IsTorusIsometry`), and "up to isometry and a null set" as
`torusVol (symmDiff (f ⁻¹' E) R) = 0` (`ReaderC.AmbientEquiv`).

* `lift_isom_form`: every lift-class Euclidean isometry `g` of the cover, read in reader C's
  coordinates, is a signed permutation plus a translation (its linear part and the inverse map the
  lattice to itself, so the rows `A⁻¹ eᵢ` are integer unit vectors `±e_{σ i}`; `σ` is injective by
  orthogonality). With `TorusIsometryLift` this covers every isometry of the frozen torus.
* `liftC_ball`, `liftC_tube`, `liftC_slab`: reader C's ball (centre 0), tube (axis 2, centre 0) and
  slab (axis 0, from 0) are exactly reader B's regions, the hub of `minimizer_B_iff`.
* Closed: `closure_C_reading_classification`, `closure_C_reading_both_types_endpoints`,
  `closure_C_reading_complements`.
* **Refuted**: `ReaderC.reading_no_further_equality` is false as reader C wrote it
  (`not_reading_no_further_equality`): `AmbientEquiv` compares sets on the fundamental domain only and
  does not ask the set to be periodic, so the non-periodic `slab ∩ [0,1)³` is ambient-equivalent to a
  listed slab at `V = 1/2` but is not a minimizer (minimizers are periodic by `VolSets`). This is a
  translation error of the reading (its right-hand side quantifies over arbitrary sets of `ℝ³`), not a
  property of the frozen statement, whose torus sets are periodic by construction. The forward
  direction is `closure_C_reading_classification`.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace CubicClosure
open OAI.CubicTorus

noncomputable section

/-! ### Reader C minimizers in lift form -/

theorem isMinC_iff_rmin {V : ℝ} (hV : V ∈ Ioo (0 : ℝ) 1) (E : Set (Fin 3 → ℝ)) :
    ReaderC.IsMinimizer V E ↔ RMin GoodC ReaderC.perimeter ReaderC.torusVol V E := by
  have hL := bridgeC.isLeast hV
  simp only [ReaderC.IsMinimizer, ReaderC.VolSets, RMin, GoodC, mem_setOf_eq]
  constructor
  · rintro ⟨⟨hm, hp, hlt, hv⟩, hper⟩
    refine ⟨⟨hm, hp⟩, hlt, hv, fun y hy hylt hyv => ?_⟩
    rw [hper, profile_eq_C]; exact hL.2 ⟨y, hy, hylt, hyv, rfl⟩
  · rintro ⟨⟨hm, hp⟩, hlt, hv, hle⟩
    refine ⟨⟨hm, hp, hlt, hv⟩, le_antisymm ?_ ?_⟩
    · obtain ⟨y, hy, hylt, hyv, hyp⟩ := hL.1
      rw [profile_eq_C, ← hyp]; exact hle y hy hylt hyv
    · rw [profile_eq_C]; exact hL.2 ⟨E, ⟨hm, hp⟩, hlt, hv, rfl⟩

theorem isMinC_iff_lift {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) {E : Set (Fin 3 → ℝ)}
    (hE : GoodC E) :
    ReaderC.IsMinimizer V E ↔
      (V ≤ 4 * Real.pi / 81 ∧ ∃ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g ∧
        liftC E =ᵐ[volume] g '' ReaderB.ballR V) ∨
      (4 * Real.pi / 81 ≤ V ∧ V ≤ 1 / Real.pi ∧ ∃ g : Cover ≃ᵢ Cover,
        ReaderA.IsTorusIsometryLift g ∧ liftC E =ᵐ[volume] g '' ReaderB.tubeR V) ∨
      (1 / Real.pi ≤ V ∧ ∃ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g ∧
        liftC E =ᵐ[volume] g '' ReaderB.slabR V) := by
  have hV : V ∈ Ioo (0 : ℝ) 1 := ⟨hV0, by linarith⟩
  rw [isMinC_iff_rmin hV, bridgeC.rmin_iff hV hE]
  have := minimizer_B_iff hV0 hV1 (quotientMap '' liftC E)
  rw [preimage_image_q (saturated_liftC hE.2)] at this
  exact this

theorem goodC_compl (E : Set (Fin 3 → ℝ)) : GoodC Eᶜ ↔ GoodC E := by
  unfold GoodC ReaderC.IsZ3Periodic
  rw [MeasurableSet.compl_iff]
  refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun n => ?_)
  simp only [mem_compl_iff, not_iff_not]

/-! ### Lift-class isometries are signed permutations plus translations -/

/-- The standard basis vector of the cover. -/
def eC (i : Fin 3) : Cover := EuclideanSpace.single i (1 : ℝ)

theorem eC_apply (i j : Fin 3) : eC i j = if j = i then 1 else 0 := by
  simp [eC, PiLp.single_apply, Pi.single_apply]

theorem eC_mem (i : Fin 3) : eC i ∈ ReaderA.lattice := by
  intro j
  by_cases h : j = i
  · exact ⟨1, by rw [eC_apply, if_pos h]; simp⟩
  · exact ⟨0, by rw [eC_apply, if_neg h]; simp⟩

/-- Integer vectors of length one are `±` a basis vector. -/
theorem int_unit (n : Fin 3 → ℤ) (h : ∑ j, ((n j : ℝ)) ^ 2 = 1) :
    ∃ k, ((n k : ℝ) = 1 ∨ (n k : ℝ) = -1) ∧ ∀ j, j ≠ k → (n j : ℝ) = 0 := by
  have hz : ∑ j, (n j) ^ 2 = 1 := by exact_mod_cast h
  obtain ⟨k, hk⟩ : ∃ k, n k ≠ 0 := by
    by_contra hall
    push_neg at hall
    simp [hall] at hz
  have hk1 : 1 ≤ n k ^ 2 := by
    have := Int.one_le_abs hk
    nlinarith [sq_abs (n k), abs_nonneg (n k)]
  have hj : ∀ j, j ≠ k → n j = 0 := by
    intro j hjk
    have hle : n j ^ 2 + n k ^ 2 ≤ ∑ i, n i ^ 2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (s := {j, k}) (f := fun i => n i ^ 2)
        (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
      rwa [Finset.sum_pair hjk] at this
    have : n j ^ 2 = 0 := by nlinarith [sq_nonneg (n j)]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have hsum : ∑ i, n i ^ 2 = n k ^ 2 :=
    Finset.sum_eq_single k (fun j _ hjk => by rw [hj j hjk]; ring) (by simp)
  have hk2 : (n k - 1) * (n k + 1) = 0 := by rw [hsum] at hz; ring_nf; linarith
  refine ⟨k, ?_, fun j hjk => by rw [hj j hjk]; simp⟩
  rcases mul_eq_zero.1 hk2 with h1 | h1
  · left; have : n k = 1 := by linarith
    rw [this]; simp
  · right; have : n k = -1 := by linarith
    rw [this]; simp

/-- **Every lift-class isometry is, in reader C's coordinates, a signed permutation plus a
translation.** -/
theorem lift_isom_form (g : Cover ≃ᵢ Cover) (hg : ReaderA.IsTorusIsometryLift g) :
    ReaderC.IsTorusIsometry (fun x => WithLp.ofLp (g (WithLp.toLp 2 x))) := by
  classical
  let g0 : Cover ≃ᵢ Cover := g.trans (IsometryEquiv.addRight (-g 0))
  have h0 : g0 0 = 0 := by simp [g0]
  let A := g0.toRealLinearIsometryEquivOfMapZero h0
  have hgA : ∀ x, g x = A x + g 0 := by intro x; simp [A, g0]
  have hgs : ∀ y, g.symm y = A.symm (y - g 0) := by
    intro y
    apply g.injective
    rw [g.apply_symm_apply, hgA, LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
  let u : Fin 3 → Cover := fun i => A.symm (eC i)
  have hu_lat : ∀ i, u i ∈ ReaderA.lattice := by
    intro i
    have := (hg (g 0) (eC i) (eC_mem i)).2
    rw [hgs, hgs] at this
    simpa [u] using this
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i => by simp [u, eC]
  have hu_inner : ∀ i i', inner ℝ (u i) (u i') = if i = i' then (1 : ℝ) else 0 := by
    intro i i'
    simp only [u]
    rw [LinearIsometryEquiv.inner_map_map]
    exact orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)) i i'
  have hunit : ∀ i, ∃ k, (u i k = 1 ∨ u i k = -1) ∧ ∀ j, j ≠ k → u i j = 0 := by
    intro i
    have hl : ∀ j, ∃ m : ℤ, u i j = m := hu_lat i
    choose m hm using hl
    have hs : ∑ j, ((m j : ℝ)) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq (u i)
      rw [hu_norm] at this
      simp only [Real.norm_eq_abs, sq_abs, hm] at this
      linarith
    obtain ⟨k, hk, hj⟩ := int_unit m hs
    exact ⟨k, by rw [hm]; exact hk, fun j hjk => by rw [hm]; exact hj j hjk⟩
  choose σf hσf using hunit
  have hform : ∀ i, u i = u i (σf i) • eC (σf i) := by
    intro i; ext j
    rw [PiLp.smul_apply, eC_apply, smul_eq_mul]
    by_cases hj : j = σf i
    · rw [if_pos hj, hj, mul_one]
    · rw [if_neg hj, mul_zero, (hσf i).2 j hj]
  have hinner_u : ∀ i (w : Cover), inner ℝ (u i) w = u i (σf i) * w (σf i) := by
    intro i w
    rw [show inner ℝ (u i) w = inner ℝ (u i (σf i) • eC (σf i)) w by rw [← hform i],
      real_inner_smul_left, eC, EuclideanSpace.inner_single_left]
    simp
  have hcoord : ∀ (v : Cover) i, (A v) i = u i (σf i) * v (σf i) := by
    intro v i
    have h1 : (A v) i = inner ℝ (eC i) (A v) := by
      rw [eC, EuclideanSpace.inner_single_left]; simp
    rw [h1, show eC i = A (u i) from (A.apply_symm_apply _).symm,
      LinearIsometryEquiv.inner_map_map, hinner_u]
  have hinj : Function.Injective σf := by
    intro i i' h
    by_contra hne
    have h1 := hu_inner i i'
    rw [if_neg hne, hinner_u] at h1
    rcases (hσf i).1 with a | a <;> rcases (hσf i').1 with b | b <;>
      rw [← h] at b <;> rw [a, b] at h1 <;> norm_num at h1
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, fun i => u i (σf i), fun i => (g 0) i, fun i => (hσf i).1, fun x => ?_⟩
  funext i
  simp only [σ, Equiv.ofBijective_apply]
  show (g (WithLp.toLp 2 x)) i = u i (σf i) * x (σf i) + (g 0) i
  rw [hgA, PiLp.add_apply, hcoord]

theorem isTorusIsometry_id : ReaderC.IsTorusIsometry (fun x => x) :=
  ⟨1, fun _ => 1, 0, fun _ => Or.inl rfl, fun x => by funext i; simp⟩

theorem ambient_refl (E : Set (Fin 3 → ℝ)) : ReaderC.AmbientEquiv E E :=
  ⟨fun x => x, isTorusIsometry_id, by simp [ReaderC.torusVol]⟩

/-- A lift-level congruence gives reader C's ambient equivalence. -/
theorem ambient_of_lift {g : Cover ≃ᵢ Cover} (hg : ReaderA.IsTorusIsometryLift g)
    {E R : Set (Fin 3 → ℝ)} {K : Set Cover} (hR : liftC R = K)
    (h : liftC E =ᵐ[volume] g '' K) : ReaderC.AmbientEquiv E R := by
  refine ⟨_, lift_isom_form g hg, ?_⟩
  have h1 : g.symm '' liftC E =ᵐ[volume] K := by
    have := isom_image_ae (g := g.symm) h
    rwa [image_image, show (fun x => g.symm (g x)) = id from funext g.symm_apply_apply,
      image_id] at this
  have h2 : g.symm '' liftC E = g ⁻¹' liftC E := by
    rw [isom_image_eq_preimage, IsometryEquiv.symm_symm]
  rw [h2] at h1
  have hnull : volume (symmDiff (g ⁻¹' liftC E) K) = 0 := measure_symmDiff_eq_zero_iff.mpr h1
  have hR' : R = WithLp.toLp 2 ⁻¹' K := by rw [← hR]; rfl
  have heq : symmDiff ((fun x => WithLp.ofLp (g (WithLp.toLp 2 x))) ⁻¹' E) R =
      WithLp.toLp 2 ⁻¹' symmDiff (g ⁻¹' liftC E) K := by
    rw [preimage_symmDiff, hR']; rfl
  unfold ReaderC.torusVol
  rw [heq]
  refine measure_mono_null inter_subset_left ?_
  exact (PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.preimage_null hnull

/-! ### Reader C's regions are reader B's -/

theorem goodC_of_lift {R : Set (Fin 3 → ℝ)} {K : Set Cover} (hR : liftC R = K) (hK : GoodB K) :
    GoodC R := by
  have hR' : R = WithLp.toLp 2 ⁻¹' K := by rw [← hR]; rfl
  subst hR'
  refine ⟨?_, fun x n => ?_⟩
  · exact (by fun_prop : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → Cover)).measurable hK.1
  · simp only [mem_preimage]
    have : WithLp.toLp 2 (x + fun i => (n i : ℝ)) = WithLp.toLp 2 x + latticeVector n := rfl
    rw [this]
    exact ((isPer_ind_iff K).1 hK.2 n _).symm

theorem liftC_ball (V : ℝ) (hV : 0 < V) :
    liftC (ReaderC.ballTorus 0 ((3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3))) = ReaderB.ballR V := by
  have hr0 : 0 ≤ (3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
  have key : ∀ (x : Cover) (z : Fin 3 → ℤ),
      ‖x - ReaderB.lat z‖ ^ 2 = ∑ i, (x i - (0 : Fin 3 → ℝ) i - z i) ^ 2 := by
    intro x z; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, lat_apply, Pi.zero_apply, sub_zero]
  ext x
  simp only [liftC, mem_preimage, ReaderC.ballTorus, ReaderB.ballR, mem_setOf_eq]
  constructor
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
    rw [← key] at hn
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr0 two_ne_zero).1 hn
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
    rw [← key]; exact pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero

theorem liftC_tube (V : ℝ) :
    liftC (ReaderC.tubeTorus 2 0 (Real.sqrt (V / Real.pi))) = ReaderB.tubeR V := by
  have he : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  ext x
  simp only [liftC, mem_preimage, ReaderC.tubeTorus, ReaderB.tubeR, mem_setOf_eq, he,
    Pi.zero_apply, sub_zero]
  rw [show (∃ n : Fin 3 → ℤ, ∑ i ∈ ({0, 1} : Finset (Fin 3)), (x i - (n i : ℝ)) ^ 2 <
      Real.sqrt (V / Real.pi) ^ 2) ↔ ∃ n : Fin 3 → ℤ, (x 0 - (n 0 : ℝ)) ^ 2 + (x 1 - (n 1 : ℝ)) ^ 2 <
      Real.sqrt (V / Real.pi) ^ 2 by
    simp only [Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)]]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n 0, n 1, hn⟩
  · rintro ⟨a, b, h⟩; exact ⟨![a, b, 0], by simpa using h⟩

theorem liftC_slab (V : ℝ) : liftC (ReaderC.slabTorus 0 0 V) = ReaderB.slabR V := by
  ext x
  simp only [liftC, mem_preimage, ReaderC.slabTorus, ReaderB.slabR, mem_setOf_eq, zero_add]
  constructor
  · rintro ⟨n, h1, h2⟩
    have hle : (n 0 : ℝ) ≤ x 0 := by linarith
    have hf : n 0 ≤ ⌊x 0⌋ := Int.le_floor.2 hle
    have hf' : ((n 0 : ℤ) : ℝ) ≤ (⌊x 0⌋ : ℝ) := by exact_mod_cast hf
    rw [Int.fract]
    linarith
  · intro h
    refine ⟨fun _ => ⌊x 0⌋, ?_, ?_⟩
    · have := Int.fract_nonneg (x 0); rwa [Int.fract] at this
    · rwa [Int.fract] at h

/-- Reader C's centred ball, axis-2 tube and axis-0 slab are minimizers on their ranges. -/
theorem isMinC_of_lift {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) {R : Set (Fin 3 → ℝ)}
    {K : Set Cover} (hR : liftC R = K) (hK : GoodB K)
    (hcase : (V ≤ 4 * Real.pi / 81 ∧ K = ReaderB.ballR V) ∨
      (4 * Real.pi / 81 ≤ V ∧ V ≤ 1 / Real.pi ∧ K = ReaderB.tubeR V) ∨
      (1 / Real.pi ≤ V ∧ K = ReaderB.slabR V)) :
    ReaderC.IsMinimizer V R := by
  rw [isMinC_iff_lift hV0 hV1 (goodC_of_lift hR hK), hR]
  have hid : ∀ S : Set Cover, S =ᵐ[volume] (IsometryEquiv.refl Cover) '' S := by
    intro S
    have : ((IsometryEquiv.refl Cover : Cover → Cover)) '' S = S := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [this]
  rcases hcase with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨a, _, lift_refl, hid _⟩
  · exact Or.inr (Or.inl ⟨a, b, _, lift_refl, hid _⟩)
  · exact Or.inr (Or.inr ⟨a, _, lift_refl, hid _⟩)

theorem pi_bounds : 4 * Real.pi / 81 ≤ 1 / Real.pi ∧ 1 / Real.pi ≤ 1 / 2 ∧
    0 < 4 * Real.pi / 81 := by
  have h1 := Real.pi_gt_three
  have h2 := Real.pi_lt_d2
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; nlinarith
  · rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith

/-! ### The closures -/

theorem closure_C_reading_classification : type_of% @ReaderC.reading_classification := by
  intro V hV0 hV1 E hE
  have hm : E ∈ ReaderC.VolSets V := hE.1
  simp only [ReaderC.VolSets, mem_setOf_eq] at hm
  have hG : GoodC E := ⟨hm.1, hm.2.1⟩
  rcases (isMinC_iff_lift hV0 hV1 hG).1 hE with ⟨a, g, hg, h⟩ | ⟨a, b, g, hg, h⟩ | ⟨a, g, hg, h⟩
  · exact ⟨ReaderC.ballTorus 0 ((3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3)),
      Or.inl ⟨hV0, a, 0, rfl⟩, ambient_of_lift hg (liftC_ball V hV0) h⟩
  · exact ⟨ReaderC.tubeTorus 2 0 (Real.sqrt (V / Real.pi)),
      Or.inr (Or.inl ⟨a, b, 2, 0, rfl⟩), ambient_of_lift hg (liftC_tube V) h⟩
  · exact ⟨ReaderC.slabTorus 0 0 V, Or.inr (Or.inr ⟨a, hV1, 0, 0, rfl⟩),
      ambient_of_lift hg (liftC_slab V) h⟩

theorem closure_C_reading_both_types_endpoints :
    type_of% @ReaderC.reading_both_types_endpoints := by
  obtain ⟨hA, hB, hpos⟩ := pi_bounds
  have hq : 0 < 1 / Real.pi := by positivity
  refine ⟨⟨_, isMinC_of_lift hpos (by linarith) (liftC_ball _ hpos) (goodB_ballR _)
      (Or.inl ⟨le_rfl, rfl⟩), 0, ambient_refl _⟩,
    ⟨_, isMinC_of_lift hpos (by linarith) (liftC_tube _) (goodB_tubeR _)
      (Or.inr (Or.inl ⟨le_rfl, hA, rfl⟩)), 2, 0, ambient_refl _⟩,
    ⟨_, isMinC_of_lift hq hB (liftC_tube _) (goodB_tubeR _)
      (Or.inr (Or.inl ⟨hA, le_rfl, rfl⟩)), 2, 0, ambient_refl _⟩,
    ⟨_, isMinC_of_lift hq hB (liftC_slab _) (goodB_slabR _)
      (Or.inr (Or.inr ⟨le_rfl, rfl⟩)), 0, 0, ambient_refl _⟩⟩

theorem closure_C_reading_complements : type_of% @ReaderC.reading_complements := by
  intro V hV0 hV1 E hE
  have hV : V ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hV0, hV1⟩
  have hc : ReaderC.IsMinimizer (1 - V) Eᶜ := by
    rw [isMinC_iff_rmin ⟨by linarith, by linarith⟩]
    rw [isMinC_iff_rmin ⟨by linarith, hV1⟩] at hE
    exact (bridgeC.rmin_compl compl goodC_compl
      (fun E hE => image_q_compl (L := liftC E) (saturated_liftC hE.2)) hV E).1 hE
  exact closure_C_reading_classification (1 - V) (by linarith) (by linarith) Eᶜ hc

/-- **Reader C's "no further equality cases" iff is false as written.** Its right-hand side accepts
any set that matches a listed region on the fundamental domain, periodic or not; the
non-periodic `slabTorus 0 0 (1/2) ∩ [0,1)³` is such a set at `V = 1/2`, and no minimizer is
non-periodic. -/
theorem not_reading_no_further_equality :
    ¬ (type_of% @ReaderC.reading_no_further_equality) := by
  intro h
  have hpi := pi_bounds
  let R := ReaderC.slabTorus 0 0 (1 / 2)
  let E := R ∩ ReaderC.fund
  have hlisted : ReaderC.ListedFor (1 / 2) R :=
    Or.inr (Or.inr ⟨hpi.2.1, le_rfl, 0, 0, rfl⟩)
  have hamb : ReaderC.AmbientEquiv E R := by
    refine ⟨fun x => x, isTorusIsometry_id, ?_⟩
    have : symmDiff ((fun x => x) ⁻¹' E) R ∩ ReaderC.fund = ∅ := by
      ext x
      simp only [preimage_id', E, mem_inter_iff, mem_symmDiff, mem_empty_iff_false, iff_false]
      tauto
    unfold ReaderC.torusVol
    rw [this, measure_empty]
  have hmin := (h (1 / 2) (by norm_num) le_rfl E).2 ⟨R, hlisted, hamb⟩
  have hm : E ∈ ReaderC.VolSets (1 / 2) := hmin.1
  simp only [ReaderC.VolSets, mem_setOf_eq] at hm
  have hper := hm.2.1 0 (fun _ => 1)
  have h0 : (0 : Fin 3 → ℝ) ∈ E := by
    refine ⟨⟨0, by simp, by norm_num⟩, ?_⟩
    simp [ReaderC.fund]
  have h1 : ((0 : Fin 3 → ℝ) + fun _ => ((1 : ℤ) : ℝ)) ∉ E := by
    rintro ⟨-, hf⟩
    simp [ReaderC.fund] at hf
  exact h1 (hper.1 h0)


/-! ### The corrected "no further equality cases": periodic measurable sets -/

/-- Reader C's isometry formula as a map. -/
def cf (σ : Equiv.Perm (Fin 3)) (ε t : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ε i * x (σ i) + t i

/-- A signed permutation plus translation as an isometry of the cover. -/
def cIso (σ : Equiv.Perm (Fin 3)) (ε t : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Cover ≃ᵢ Cover where
  toFun y := WithLp.toLp 2 (cf σ ε t (WithLp.ofLp y))
  invFun y := WithLp.toLp 2 (fun j => ε (σ.symm j) * (y (σ.symm j) - t (σ.symm j)))
  left_inv y := by
    ext j
    simp only [cf, PiLp.toLp_apply, Equiv.apply_symm_apply]
    rcases hε (σ.symm j) with h | h <;> rw [h] <;> ring
  right_inv y := by
    ext i
    simp only [cf, PiLp.toLp_apply, Equiv.symm_apply_apply]
    rcases hε i with h | h <;> rw [h] <;> ring
  isometry_toFun := by
    refine Isometry.of_dist_eq fun y y' => ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [PiLp.toLp_apply, cf, Real.dist_eq, sq_abs]
    rw [← Equiv.sum_comp σ (fun j => (y j - y' j) ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hε i with h | h <;> rw [h] <;> ring

theorem cIso_apply (σ : Equiv.Perm (Fin 3)) (ε t : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (y : Cover) (i : Fin 3) : cIso σ ε t hε y i = ε i * y (σ i) + t i := rfl

theorem cIso_symm_apply (σ : Equiv.Perm (Fin 3)) (ε t : Fin 3 → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (y : Cover) (j : Fin 3) :
    (cIso σ ε t hε).symm y j = ε (σ.symm j) * (y (σ.symm j) - t (σ.symm j)) := rfl

theorem lift_cIso (σ : Equiv.Perm (Fin 3)) (ε t : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ReaderA.IsTorusIsometryLift (cIso σ ε t hε) := by
  intro y n hn
  have hint : ∀ (k : Fin 3) (c : ℝ), (c = 1 ∨ c = -1) → ∃ m : ℤ, c * n k = m := by
    intro k c hc
    obtain ⟨m, hm⟩ := hn k
    rcases hc with rfl | rfl
    · exact ⟨m, by rw [hm]; ring⟩
    · exact ⟨-m, by rw [hm]; push_cast; ring⟩
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨m, hm⟩ := hint (σ i) (ε i) (hε i)
    refine ⟨m, ?_⟩
    rw [PiLp.sub_apply, cIso_apply, cIso_apply, PiLp.add_apply, ← hm]; ring
  · obtain ⟨m, hm⟩ := hint (σ.symm j) (ε (σ.symm j)) (hε _)
    refine ⟨m, ?_⟩
    rw [PiLp.sub_apply, cIso_symm_apply, cIso_symm_apply, PiLp.add_apply, ← hm]; ring

theorem liftC_preimage_cf (σ : Equiv.Perm (Fin 3)) (ε t : Fin 3 → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (S : Set (Fin 3 → ℝ)) :
    liftC (cf σ ε t ⁻¹' S) = cIso σ ε t hε ⁻¹' liftC S := rfl

theorem ball_eq (c : Fin 3 → ℝ) (r : ℝ) :
    ReaderC.ballTorus c r = cf 1 (fun _ => 1) (fun i => -c i) ⁻¹' ReaderC.ballTorus 0 r := by
  ext x
  simp only [mem_preimage, ReaderC.ballTorus, mem_setOf_eq, cf, Equiv.Perm.coe_one, id_eq,
    one_mul, Pi.zero_apply, sub_zero, ← sub_eq_add_neg]

theorem sum_erase_swap (a b : Fin 3) (G : Fin 3 → ℝ) :
    ∑ j ∈ Finset.univ.erase a, G j = ∑ i ∈ Finset.univ.erase b, G (Equiv.swap a b i) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Equiv.sum_comp (Equiv.swap a b) G, Equiv.swap_apply_right]

theorem tube_eq (a : Fin 3) (c : Fin 3 → ℝ) (ρ : ℝ) :
    ReaderC.tubeTorus a c ρ = cf (Equiv.swap a 2) (fun _ => 1)
      (fun i => -c (Equiv.swap a 2 i)) ⁻¹' ReaderC.tubeTorus 2 0 ρ := by
  ext x
  simp only [mem_preimage, ReaderC.tubeTorus, mem_setOf_eq, cf, one_mul, Pi.zero_apply, sub_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨fun i => n (Equiv.swap a 2 i), ?_⟩
    convert hn using 1
    rw [sum_erase_swap a 2]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rintro ⟨n, hn⟩
    refine ⟨fun j => n (Equiv.swap a 2 j), ?_⟩
    convert hn using 1
    rw [sum_erase_swap a 2]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [Equiv.swap_apply_self]; ring

theorem slab_eq (a : Fin 3) (s w : ℝ) :
    ReaderC.slabTorus a s w = cf (Equiv.swap a 0) (fun _ => 1) (fun _ => -s) ⁻¹'
      ReaderC.slabTorus 0 0 w := by
  ext x
  simp only [mem_preimage, ReaderC.slabTorus, mem_setOf_eq, cf, one_mul, Equiv.swap_apply_right,
    zero_add]
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨fun _ => n a, by beta_reduce; linarith, by beta_reduce; linarith⟩
  · rintro ⟨n, h1, h2⟩
    exact ⟨fun _ => n 0, by beta_reduce; linarith, by beta_reduce; linarith⟩

/-- Every listed region of reader C is the lift-class preimage of one of reader B's regions. -/
theorem listed_decomp {V : ℝ} (hV0 : 0 < V) {R : Set (Fin 3 → ℝ)} (h : ReaderC.ListedFor V R) :
    ∃ G : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift G ∧ ∃ K : Set Cover,
      liftC R = G ⁻¹' K ∧ GoodB K ∧
      ((V ≤ 4 * Real.pi / 81 ∧ K = ReaderB.ballR V) ∨
        (4 * Real.pi / 81 ≤ V ∧ V ≤ 1 / Real.pi ∧ K = ReaderB.tubeR V) ∨
        (1 / Real.pi ≤ V ∧ K = ReaderB.slabR V)) := by
  have h1 : ∀ _ : Fin 3, (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := fun _ => Or.inl rfl
  rcases h with ⟨-, hb, c, rfl⟩ | ⟨ha, hb, a, c, rfl⟩ | ⟨ha, -, a, s, rfl⟩
  · refine ⟨_, lift_cIso 1 (fun _ => 1) (fun i => -c i) h1, ReaderB.ballR V, ?_, goodB_ballR V,
      Or.inl ⟨hb, rfl⟩⟩
    rw [ball_eq, liftC_preimage_cf _ _ _ h1, liftC_ball V hV0]
  · refine ⟨_, lift_cIso (Equiv.swap a 2) (fun _ => 1) (fun i => -c (Equiv.swap a 2 i)) h1,
      ReaderB.tubeR V, ?_, goodB_tubeR V, Or.inr (Or.inl ⟨ha, hb, rfl⟩)⟩
    rw [tube_eq, liftC_preimage_cf _ _ _ h1, liftC_tube V]
  · refine ⟨_, lift_cIso (Equiv.swap a 0) (fun _ => 1) (fun _ => -s) h1,
      ReaderB.slabR V, ?_, goodB_slabR V, Or.inr (Or.inr ⟨ha, rfl⟩)⟩
    rw [slab_eq, liftC_preimage_cf _ _ _ h1, liftC_slab V]

theorem saturated_symmDiff {L₁ L₂ : Set Cover} (h₁ : Saturated L₁) (h₂ : Saturated L₂) :
    Saturated (symmDiff L₁ L₂) := by
  intro x y h hx
  rw [mem_symmDiff] at hx ⊢
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨h₁ x y h a, fun hy => b (h₂ y x h.symm hy)⟩
  · exact Or.inr ⟨h₂ x y h a, fun hy => b (h₁ y x h.symm hy)⟩

theorem preimage_isom_eq (G : Cover ≃ᵢ Cover) (S : Set Cover) : G ⁻¹' S = G.symm '' S := by
  rw [isom_image_eq_preimage, IsometryEquiv.symm_symm]

/-- The corrected reading: reader C's iff, for sets that are torus sets (periodic and measurable). -/
def NoFurtherPeriodic : Prop :=
  ∀ V : ℝ, 0 < V → V ≤ 1 / 2 → ∀ E : Set (Fin 3 → ℝ), MeasurableSet E → ReaderC.IsZ3Periodic E →
    (ReaderC.IsMinimizer V E ↔ ∃ R, ReaderC.ListedFor V R ∧ ReaderC.AmbientEquiv E R)

theorem noFurtherPeriodic : NoFurtherPeriodic := by
  intro V hV0 hV1 E hm hp
  have hG : GoodC E := ⟨hm, hp⟩
  constructor
  · intro hE; exact closure_C_reading_classification V hV0 hV1 E hE
  · rintro ⟨R, hR, f, ⟨σ, ε, t, hε, hf⟩, hnull⟩
    obtain ⟨GR, hGR, K, hRK, hK, hcase⟩ := listed_decomp hV0 hR
    have hfG : f = cf σ ε t := funext hf
    subst hfG
    have hsatE : Saturated (cIso σ ε t hε ⁻¹' liftC E) := by
      rw [preimage_isom_eq]
      exact saturated_isom_image (lift_symm' (lift_cIso σ ε t hε)) (saturated_liftC hp)
    have hsatR : Saturated (GR ⁻¹' K) := by
      rw [preimage_isom_eq]
      exact saturated_isom_image (lift_symm' hGR) (saturated_of_goodB hK)
    have hD : liftC (symmDiff (cf σ ε t ⁻¹' E) R) =
        symmDiff (cIso σ ε t hε ⁻¹' liftC E) (GR ⁻¹' K) := by
      rw [← hRK]; rfl
    have hnull' : volume (symmDiff (cf σ ε t ⁻¹' E) R ∩ ReaderC.fund) = 0 := hnull
    have hcube : volume (symmDiff (cIso σ ε t hε ⁻¹' liftC E) (GR ⁻¹' K) ∩ fundamentalCube) = 0 := by
      rw [← hD, cube_eq_preimage]
      exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.preimage_null hnull'
    have hae : cIso σ ε t hε ⁻¹' liftC E =ᵐ[volume] GR ⁻¹' K :=
      measure_symmDiff_eq_zero_iff.mp (null_of_cube_null (saturated_symmDiff hsatE hsatR) hcube)
    have himg := isom_image_ae (g := cIso σ ε t hε) hae
    rw [image_preimage_eq _ (cIso σ ε t hε).surjective, preimage_isom_eq, image_image] at himg
    have hlift := lift_trans (lift_symm' hGR) (lift_cIso σ ε t hε)
    have himg' : liftC E =ᵐ[volume] (GR.symm.trans (cIso σ ε t hε)) '' K := himg
    rw [isMinC_iff_lift hV0 hV1 hG]
    rcases hcase with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨a, _, hlift, himg'⟩
    · exact Or.inr (Or.inl ⟨a, b, _, hlift, himg'⟩)
    · exact Or.inr (Or.inr ⟨a, _, hlift, himg'⟩)

end

end CubicClosure

#print axioms CubicClosure.lift_isom_form
#print axioms CubicClosure.closure_C_reading_classification
#print axioms CubicClosure.closure_C_reading_both_types_endpoints
#print axioms CubicClosure.closure_C_reading_complements
#print axioms CubicClosure.not_reading_no_further_equality
#print axioms CubicClosure.noFurtherPeriodic
