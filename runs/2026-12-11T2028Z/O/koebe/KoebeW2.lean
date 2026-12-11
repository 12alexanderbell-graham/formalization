import Closure.KoebeIface

/-!
# O100 closure round, writer W2: round disks, Möbius maps and circle domains

The frozen round closed disk (an image of the closed unit disk under the action of `GL (Fin 2) ℂ`)
is exactly one of the three explicit forms `DiskForm`; the readers' disks are the same forms; the
readers' explicit Möbius maps are the frozen action; the circle domains agree.
-/

namespace KoebeClosure.W2

open OAI.CircleDomainRigidity
open scoped OnePoint

/-- The closed unit disk of the sphere. -/
abbrev D0 : Set Sphere := ((↑) : ℂ → Sphere) '' Metric.closedBall (0 : ℂ) 1

lemma image_smul_eq (M : Mobius) (S : Set Sphere) :
    (fun p : Sphere ↦ M • p) '' S = {x | M⁻¹ • x ∈ S} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨M⁻¹ • x, hx, smul_inv_smul M x⟩

lemma coe_mem_image (S : Set ℂ) (z : ℂ) :
    ((z : Sphere)) ∈ ((↑) : ℂ → Sphere) '' S ↔ z ∈ S :=
  OnePoint.coe_injective.mem_set_image

lemma det_eq (N : Mobius) : N 0 0 * N 1 1 - N 0 1 * N 1 0 ≠ 0 := by
  have := N.det_ne_zero
  rwa [Matrix.det_fin_two] at this

lemma infty_mem_iff (N : Mobius) : N • (∞ : Sphere) ∈ D0 ↔ ‖N 0 0‖ ≤ ‖N 1 0‖ := by
  rw [OnePoint.smul_infty_eq_ite]
  split_ifs with h
  · have h0 : N 0 0 ≠ 0 := by
      intro h0; apply det_eq N; rw [h, h0]; ring
    simp only [OnePoint.infty_notMem_image_coe, false_iff, h, norm_zero, not_le]
    exact norm_pos_iff.2 h0
  · rw [coe_mem_image, Metric.mem_closedBall, dist_zero_right, norm_div,
      div_le_one (norm_pos_iff.2 h)]

lemma coe_mem_iff (N : Mobius) (z : ℂ) :
    N • (z : Sphere) ∈ D0 ↔ ‖N 0 0 * z + N 0 1‖ ≤ ‖N 1 0 * z + N 1 1‖ := by
  rw [OnePoint.smul_some_eq_ite]
  split_ifs with h
  · simp only [OnePoint.infty_notMem_image_coe, false_iff, h, norm_zero, not_le]
    refine norm_pos_iff.2 fun h1 ↦ det_eq N ?_
    linear_combination (-N 1 0) * h1 + N 0 0 * h
  · rw [coe_mem_image, Metric.mem_closedBall, dist_zero_right, norm_div,
      div_le_one (norm_pos_iff.2 h)]


lemma expand_identity (a b c d z : ℂ) :
    ‖a * z + b‖ ^ 2 - ‖c * z + d‖ ^ 2 = (‖a‖ ^ 2 - ‖c‖ ^ 2) * ‖z‖ ^ 2 +
      2 * (starRingEnd ℂ (starRingEnd ℂ a * b - starRingEnd ℂ c * d) * z).re +
        (‖b‖ ^ 2 - ‖d‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, map_sub, map_mul, Complex.conj_conj]
  ring

lemma sq_identity (α : ℝ) (β z : ℂ) :
    ‖(α : ℂ) * z + β‖ ^ 2 = α ^ 2 * ‖z‖ ^ 2 + 2 * α * (starRingEnd ℂ β * z).re + ‖β‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma det_identity (a b c d : ℂ) :
    ‖starRingEnd ℂ a * b - starRingEnd ℂ c * d‖ ^ 2 - (‖a‖ ^ 2 - ‖c‖ ^ 2) * (‖b‖ ^ 2 - ‖d‖ ^ 2)
      = ‖a * d - b * c‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring


lemma norm_affine (α : ℝ) (hα : α ≠ 0) (β z : ℂ) :
    ‖(α : ℂ) * z + β‖ = |α| * dist z (-β / α) := by
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
  rw [dist_eq_norm, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  congr 1
  field_simp
  ring

lemma coe_mem_insert (S : Set ℂ) (z : ℂ) :
    ((z : Sphere)) ∈ insert ∞ (((↑) : ℂ → Sphere) '' S) ↔ z ∈ S := by
  rw [Set.mem_insert_iff, coe_mem_image]
  simp [OnePoint.coe_ne_infty]

lemma infty_mem_insert (S : Set ℂ) : (∞ : Sphere) ∈ insert ∞ (((↑) : ℂ → Sphere) '' S) :=
  Set.mem_insert _ _

/-- A set of the sphere cut out by a real quadratic form of negative discriminant. -/
lemma diskForm_of_quad (α : ℝ) (β : ℂ) (γ R : ℝ) (hR : 0 < R)
    (hdisc : ‖β‖ ^ 2 - α * γ = R ^ 2) (D : Set Sphere) (hinf : ∞ ∈ D ↔ α ≤ 0)
    (hz : ∀ z : ℂ, (z : Sphere) ∈ D ↔ α * ‖z‖ ^ 2 + 2 * (starRingEnd ℂ β * z).re + γ ≤ 0) :
    DiskForm D := by
  have hKI : ∀ z : ℂ, α * (α * ‖z‖ ^ 2 + 2 * (starRingEnd ℂ β * z).re + γ) =
      ‖(α : ℂ) * z + β‖ ^ 2 - R ^ 2 := by
    intro z
    have h1 := sq_identity α β z
    linear_combination -h1 - hdisc
  rcases lt_trichotomy α 0 with hα | hα | hα
  · -- exterior of a disk
    refine Or.inr (Or.inl ⟨-β / α, R / |α|, div_pos hR (abs_pos.2 hα.ne), ?_⟩)
    ext x
    induction x using OnePoint.rec with
    | infty => simp only [hinf, hα.le, infty_mem_insert]
    | coe z =>
      rw [hz, coe_mem_insert, Set.mem_ofPred_eq, div_le_iff₀' (abs_pos.2 hα.ne),
        ← norm_affine α hα.ne, ← sq_le_sq₀ hR.le (norm_nonneg _)]
      constructor
      · intro h; nlinarith [hKI z]
      · intro h; nlinarith [hKI z]
  · -- half-plane
    subst hα
    have hβ : β ≠ 0 := by
      rintro rfl; simp at hdisc; nlinarith [hdisc]
    refine Or.inr (Or.inr ⟨-β, γ / 2, neg_ne_zero.2 hβ, ?_⟩)
    ext x
    induction x using OnePoint.rec with
    | infty => simp only [hinf, le_refl, infty_mem_insert]
    | coe z =>
      rw [hz, coe_mem_insert, Set.mem_ofPred_eq, map_neg, neg_mul, Complex.neg_re]
      constructor
      · intro h; linarith
      · intro h; linarith
  · -- closed disk
    refine Or.inl ⟨-β / α, R / |α|, div_pos hR (abs_pos.2 hα.ne'), ?_⟩
    ext x
    induction x using OnePoint.rec with
    | infty =>
      simp only [hinf, OnePoint.infty_notMem_image_coe, iff_false, not_le]
      exact hα
    | coe z =>
      rw [hz, coe_mem_image, Metric.mem_closedBall, le_div_iff₀' (abs_pos.2 hα.ne'),
        ← norm_affine α hα.ne', ← sq_le_sq₀ (norm_nonneg _) hR.le]
      constructor
      · intro h; nlinarith [hKI z]
      · intro h; nlinarith [hKI z]

lemma diskForm_preimage (N : Mobius) : DiskForm {x : Sphere | N • x ∈ D0} := by
  refine diskForm_of_quad (‖N 0 0‖ ^ 2 - ‖N 1 0‖ ^ 2)
    (starRingEnd ℂ (N 0 0) * N 0 1 - starRingEnd ℂ (N 1 0) * N 1 1)
    (‖N 0 1‖ ^ 2 - ‖N 1 1‖ ^ 2) ‖N 0 0 * N 1 1 - N 0 1 * N 1 0‖ (norm_pos_iff.2 (det_eq N))
    (det_identity _ _ _ _) _ ?_ ?_
  · rw [Set.mem_ofPred_eq, infty_mem_iff, sub_nonpos, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  · intro z
    rw [Set.mem_ofPred_eq, coe_mem_iff, ← expand_identity, sub_nonpos,
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

lemma eq_preimage (N : Mobius) (S : Set Sphere)
    (hinf : ∞ ∈ S ↔ ‖N 0 0‖ ≤ ‖N 1 0‖)
    (hz : ∀ z : ℂ, (z : Sphere) ∈ S ↔ ‖N 0 0 * z + N 0 1‖ ≤ ‖N 1 0 * z + N 1 1‖) :
    S = {x : Sphere | N • x ∈ D0} := by
  ext x
  induction x using OnePoint.rec with
  | infty => rw [hinf, Set.mem_ofPred_eq, infty_mem_iff]
  | coe z => rw [hz, Set.mem_ofPred_eq, coe_mem_iff]

lemma halfplane_identity (l : ℝ) (u z : ℂ) :
    ‖z + (l : ℂ) * u + u‖ ^ 2 - ‖z + (l : ℂ) * u‖ ^ 2 =
      2 * (starRingEnd ℂ u * z).re + (2 * l + 1) * ‖u‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma exists_preimage_of_diskForm {D : Set Sphere} (h : DiskForm D) :
    ∃ N : Mobius, D = {x : Sphere | N • x ∈ D0} := by
  rcases h with ⟨c, r, hr, rfl⟩ | ⟨c, r, hr, rfl⟩ | ⟨u, s, hu, rfl⟩
  · have hdet : Matrix.det !![(1 : ℂ), -c; 0, (r : ℂ)] ≠ 0 := by
      simp [Matrix.det_fin_two, hr.ne']
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, eq_preimage _ _ ?_ ?_⟩
    · simp
    · intro z
      simp [dist_eq_norm, sub_eq_add_neg, abs_of_pos hr]
  · have hdet : Matrix.det !![(0 : ℂ), (r : ℂ); 1, -c] ≠ 0 := by
      simp [Matrix.det_fin_two, hr.ne']
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, eq_preimage _ _ ?_ ?_⟩
    · simp
    · intro z
      rw [coe_mem_insert]
      simp [dist_eq_norm, sub_eq_add_neg, abs_of_pos hr]
  · set l : ℝ := -(s / ‖u‖ ^ 2 + 1 / 2) with hl
    have hdet : Matrix.det !![(1 : ℂ), (l : ℂ) * u; 1, (l : ℂ) * u + u] ≠ 0 := by
      simp [Matrix.det_fin_two, hu]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, eq_preimage _ _ ?_ ?_⟩
    · simp
    · intro z
      have hu2 : 0 < ‖u‖ ^ 2 := by positivity
      have key : (2 * l + 1) * ‖u‖ ^ 2 = -2 * s := by
        rw [hl]; field_simp; ring
      have hid := halfplane_identity l u z
      rw [coe_mem_insert, Set.mem_ofPred_eq]
      simp only [Fin.isValue, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul,
        Matrix.cons_val_one]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← add_assoc]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith

lemma readerB_innerDisk (c : ℂ) (r : ℝ) :
    ReaderB.innerDisk c r = ((↑) : ℂ → Sphere) '' Metric.closedBall c r := by
  ext x
  constructor
  · rintro ⟨z, rfl, h⟩
    exact ⟨z, h, rfl⟩
  · rintro ⟨z, h, rfl⟩
    exact ⟨z, rfl, h⟩

lemma readerB_outerDisk (c : ℂ) (r : ℝ) :
    ReaderB.outerDisk c r = insert ∞ (((↑) : ℂ → Sphere) '' {z | r ≤ dist z c}) := by
  ext x
  constructor
  · rintro (rfl | ⟨z, rfl, h⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨z, h, rfl⟩
  · rintro (rfl | ⟨z, h, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨z, rfl, h⟩

lemma readerB_halfPlane (a : ℂ) (b : ℝ) :
    ReaderB.halfPlane a b =
      insert ∞ (((↑) : ℂ → Sphere) '' {z | b ≤ (starRingEnd ℂ a * z).re}) := by
  ext x
  constructor
  · rintro (rfl | ⟨z, rfl, h⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨z, h, rfl⟩
  · rintro (rfl | ⟨z, h, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨z, rfl, h⟩

lemma readerC_compl_ball (c : ℂ) (r : ℝ) :
    (ReaderC.ofC (Metric.ball c r))ᶜ = insert ∞ (((↑) : ℂ → Sphere) '' {z | r ≤ dist z c}) := by
  have h : (Metric.ball c r)ᶜ = {z | r ≤ dist z c} := by
    ext z
    simp [Metric.mem_ball, not_lt]
  rw [ReaderC.ofC, OnePoint.compl_image_coe, h, Set.union_singleton]

/-- The matrix of an explicit Möbius map. -/
noncomputable def ofCoeffs (a b c d : ℂ) (h : a * d - b * c ≠ 0) : Mobius :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by simpa [Matrix.det_fin_two] using h)

lemma ofCoeffs_smul_infty (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    ofCoeffs a b c d h • (∞ : Sphere) = if c = 0 then ∞ else ((a / c : ℂ) : Sphere) := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [ofCoeffs]

lemma ofCoeffs_smul_coe (a b c d : ℂ) (h : a * d - b * c ≠ 0) (z : ℂ) :
    ofCoeffs a b c d h • (z : Sphere) =
      if c * z + d = 0 then ∞ else (((a * z + b) / (c * z + d) : ℂ) : Sphere) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [ofCoeffs]

lemma eq_ofCoeffs (g : Mobius) : g = ofCoeffs (g 0 0) (g 0 1) (g 1 0) (g 1 1) (det_eq g) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofCoeffs]

end KoebeClosure.W2

namespace KoebeClosure

open OAI.CircleDomainRigidity
open scoped OnePoint

theorem isRoundClosedDisk_iff (D : Set Sphere) : IsRoundClosedDisk D ↔ DiskForm D := by
  constructor
  · rintro ⟨M, rfl⟩
    rw [W2.image_smul_eq]
    exact W2.diskForm_preimage _
  · intro h
    obtain ⟨N, hN⟩ := W2.exists_preimage_of_diskForm h
    exact ⟨N⁻¹, by rw [W2.image_smul_eq, inv_inv]; exact hN⟩

theorem readerA_disk_iff (D : Set Sphere) : ReaderA.IsClosedRoundDisk D ↔ DiskForm D := by
  unfold ReaderA.IsClosedRoundDisk DiskForm
  simp_rw [mul_comm _ (starRingEnd ℂ _)]

theorem readerB_disk_iff (D : Set Sphere) : ReaderB.IsClosedRoundDisk D ↔ DiskForm D := by
  unfold ReaderB.IsClosedRoundDisk DiskForm
  simp only [W2.readerB_innerDisk, W2.readerB_outerDisk, W2.readerB_halfPlane]
  constructor
  · rintro (h | h | ⟨a, ha, b, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a, b, ha, rfl⟩)
  · rintro (h | h | ⟨a, b, ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a, ha, b, rfl⟩)

theorem readerC_disk_iff (D : Set Sphere) : ReaderC.IsClosedRoundDisk D ↔ DiskForm D := by
  unfold ReaderC.IsClosedRoundDisk DiskForm
  simp only [W2.readerC_compl_ball]
  rfl

theorem readerA_isMobius_iff (M : Sphere → Sphere) :
    ReaderA.IsMobius M ↔ ∃ g : Mobius, ∀ p, M p = g • p := by
  constructor
  · rintro ⟨a, b, c, d, h, rfl⟩
    refine ⟨W2.ofCoeffs a b c d h, fun p ↦ ?_⟩
    induction p using OnePoint.rec with
    | infty => rw [W2.ofCoeffs_smul_infty]; rfl
    | coe z => rw [W2.ofCoeffs_smul_coe]; rfl
  · rintro ⟨g, hg⟩
    refine ⟨g 0 0, g 0 1, g 1 0, g 1 1, W2.det_eq g, funext fun p ↦ ?_⟩
    rw [hg, W2.eq_ofCoeffs g]
    induction p using OnePoint.rec with
    | infty => rw [W2.ofCoeffs_smul_infty]; rfl
    | coe z => rw [W2.ofCoeffs_smul_coe]; rfl

theorem readerC_isMobius_iff (M : Sphere → Sphere) :
    ReaderC.IsMobius M ↔ ∃ g : Mobius, ∀ p, M p = g • p := by
  constructor
  · rintro ⟨a, b, c, d, h, rfl⟩
    refine ⟨W2.ofCoeffs a b c d h, fun p ↦ ?_⟩
    induction p using OnePoint.rec with
    | infty => rw [W2.ofCoeffs_smul_infty]; rfl
    | coe z => rw [W2.ofCoeffs_smul_coe]; rfl
  · rintro ⟨g, hg⟩
    refine ⟨g 0 0, g 0 1, g 1 0, g 1 1, W2.det_eq g, funext fun p ↦ ?_⟩
    rw [hg, W2.eq_ofCoeffs g]
    induction p using OnePoint.rec with
    | infty => rw [W2.ofCoeffs_smul_infty]; rfl
    | coe z => rw [W2.ofCoeffs_smul_coe]; rfl

theorem readerA_circle_iff (U : Set Sphere) : IsCircleDomain U ↔ ReaderA.IsCircleDomain U := by
  constructor
  · rintro ⟨ho, hc, h⟩
    refine ⟨⟨ho, hc⟩, ?_⟩
    rintro K ⟨x, hx, rfl⟩
    rcases h x hx with h1 | h1
    · exact Or.inr h1
    · exact Or.inl ((readerA_disk_iff _).2 ((isRoundClosedDisk_iff _).1 h1))
  · rintro ⟨⟨ho, hc⟩, h⟩
    refine ⟨ho, hc, fun p hp ↦ ?_⟩
    rcases h _ ⟨p, hp, rfl⟩ with h1 | h1
    · exact Or.inr ((isRoundClosedDisk_iff _).2 ((readerA_disk_iff _).1 h1))
    · exact Or.inl h1

theorem readerB_circle_iff (U : Set Sphere) : IsCircleDomain U ↔ ReaderB.IsCircleDomain U := by
  constructor
  · rintro ⟨ho, hc, h⟩
    refine ⟨⟨ho, hc⟩, fun x hx ↦ ?_⟩
    rcases h x hx with ⟨q, hq⟩ | h1
    · left
      have hxq : x ∈ connectedComponentIn Uᶜ x := mem_connectedComponentIn hx
      rw [hq, Set.mem_singleton_iff] at hxq
      rw [hq, hxq]
    · exact Or.inr ((readerB_disk_iff _).2 ((isRoundClosedDisk_iff _).1 h1))
  · rintro ⟨⟨ho, hc⟩, h⟩
    refine ⟨ho, hc, fun p hp ↦ ?_⟩
    rcases h p hp with h1 | h1
    · exact Or.inl ⟨p, h1⟩
    · exact Or.inr ((isRoundClosedDisk_iff _).2 ((readerB_disk_iff _).1 h1))

theorem readerC_circle_iff (U : Set Sphere) : IsCircleDomain U ↔ ReaderC.IsCircleDomain U := by
  constructor
  · rintro ⟨ho, hc, h⟩
    refine ⟨⟨hc.nonempty, hc, ho⟩, ?_⟩
    rintro K ⟨x, hx, rfl⟩
    rcases h x hx with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((readerC_disk_iff _).2 ((isRoundClosedDisk_iff _).1 h1))
  · rintro ⟨⟨_, hc, ho⟩, h⟩
    refine ⟨ho, hc, fun p hp ↦ ?_⟩
    rcases h _ ⟨p, hp, rfl⟩ with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((isRoundClosedDisk_iff _).2 ((readerC_disk_iff _).1 h1))

end KoebeClosure

