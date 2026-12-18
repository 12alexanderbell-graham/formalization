import Mathlib
import Readings.Ramsey

/-! # Target O, family O21: readers A's and C's "at most five points on a circle are Ramsey", in ℝ^m, from reader
B's planar form (run 2026-12-18T1027Z)

Reader B's planar reading is closed against the frozen `at_most_five_circle_points_ramsey`
(`runs/2026-11-27T0628Z/O/ramsey/closure/ClosureCircle.lean`, `TargetO.Ramsey.B_circle`). Readers A and C state
the consequence for a circle in ℝ^m; run 2026-11-27T0628Z left them open ("they need a congruence of the circle
into the plane"). This module proves B's planar reading ⇒ A's and ⇒ C's: the circle is carried isometrically into
ℝ² (A: an orthonormal basis of the plane's 2-dimensional direction; C: the given orthonormal pair u, v and the
angle), and Ramsey-ness pulls back along a map that preserves distances on the set (`body_transfer`, general
tool). `CircleACFrozen.lean` composes these with `B_circle`. -/

namespace TargetO.RamseyCircleAC

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The common body of the readers' Ramsey property (after `A.Finite ∧ A.Nonempty`). -/
def Body {d : ℕ} (A : Set (E d)) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ ∀ c : E D → Fin r, ∃ f : E d → E D,
    (∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y) ∧ ∃ k : Fin r, ∀ x ∈ A, c (f x) = k

/-- general tool: Ramsey-ness (the body) pulls back along a map that preserves distances on the set. -/
theorem body_transfer {m n : ℕ} {A : Set (E m)} (φ : E m → E n)
    (hφ : ∀ x ∈ A, ∀ y ∈ A, dist (φ x) (φ y) = dist x y) (h : Body (φ '' A)) : Body A := by
  intro r hr
  obtain ⟨D, hD, hc⟩ := h r hr
  refine ⟨D, hD, fun c => ?_⟩
  obtain ⟨f, hf, k, hk⟩ := hc c
  refine ⟨f ∘ φ, fun x hx y hy => ?_, k, fun x hx => hk _ ⟨x, hx, rfl⟩⟩
  simp only [Function.comp]
  rw [hf _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩, hφ x hx y hy]

theorem injOn_of_dist {m n : ℕ} {A : Set (E m)} {φ : E m → E n}
    (hφ : ∀ x ∈ A, ∀ y ∈ A, dist (φ x) (φ y) = dist x y) : Set.InjOn φ A := by
  intro x hx y hy hxy
  have := hφ x hx y hy
  rw [hxy, dist_self] at this
  exact dist_eq_zero.mp this.symm

/-- general tool: in a real inner product space, `‖a p + b q‖² = a² + b²` for an orthonormal pair. -/
theorem norm_sq_pair {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p q : F}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : inner ℝ p q = 0) (a b : ℝ) :
    ‖a • p + b • q‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hpq, hp, hq]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_eq_of_sq_eq {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] {x : F} {y : G}
    (h : ‖x‖ ^ 2 = ‖y‖ ^ 2) : ‖x‖ = ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg y), h]

/-- Reader B's planar reading implies reader A's (circle in an affine plane of ℝ^m, a `Finset` of ≤ 5 points). -/
theorem A_of_B : (type_of% @ReaderB.readingCircleFive) → (type_of% @ReaderA.reading_circle_five_ramsey) := by
  intro hB m A hne hcard hcirc
  obtain ⟨Pl, hdim, c, hc, ρ, hρ, hsub⟩ := hcirc
  let V := Pl.direction
  let b : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  have hmem : ∀ x ∈ (A : Set (E m)), x - c ∈ V := fun x hx => by
    rw [← vsub_eq_sub]; exact Pl.vsub_mem_direction (hsub hx).1 hc
  classical
  let φ : E m → E 2 := fun x => if hx : x - c ∈ V then b.repr ⟨x - c, hx⟩ else 0
  have hφx : ∀ x (hx : x ∈ (A : Set (E m))), φ x = b.repr ⟨x - c, hmem x hx⟩ := fun x hx => by
    simp only [φ, dif_pos (hmem x hx)]
  have hφ : ∀ x ∈ (A : Set (E m)), ∀ y ∈ (A : Set (E m)), dist (φ x) (φ y) = dist x y := by
    intro x hx y hy
    rw [hφx x hx, hφx y hy, dist_eq_norm, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
    have : ((⟨x - c, hmem x hx⟩ - ⟨y - c, hmem y hy⟩ : V) : E m) = x - y := by
      simp only [Submodule.coe_sub]; abel
    rw [← this]; rfl
  have hsph : φ '' (A : Set (E m)) ⊆ Metric.sphere 0 ρ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right, hφx x hx, LinearIsometryEquiv.norm_map]
    have h2 := (hsub hx).2
    rw [dist_eq_norm] at h2
    exact h2
  have hinj := injOn_of_dist hφ
  have hfin : (φ '' (A : Set (E m))).Finite := (A.finite_toSet).image φ
  have hnc : (φ '' (A : Set (E m))).ncard ≤ 5 := by
    rw [hinj.ncard_image, Set.ncard_coe_finset]; exact hcard
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨-, -, hbody⟩ := hB (φ '' (A : Set (E m))) ⟨φ x0, x0, Finset.mem_coe.mpr hx0, rfl⟩ hfin hnc 0 ρ hsph
  exact ⟨A.finite_toSet, ⟨x0, Finset.mem_coe.mpr hx0⟩, body_transfer φ hφ hbody⟩

/-- Reader B's planar reading implies reader C's (circle given by a centre, an orthonormal pair and angles). -/
theorem C_of_B : (type_of% @ReaderB.readingCircleFive) →
    (type_of% @ReaderC.readingC_five_points_on_circle_ramsey) := by
  intro hB d A hne hcard hcirc
  obtain ⟨c, u, v, R, hR, hu, hv, huv, hA⟩ := hcirc
  classical
  let e0 : E 2 := EuclideanSpace.single 0 1
  let e1 : E 2 := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he01 : inner ℝ e0 e1 = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  let θ : E d → ℝ := fun x => if h : ∃ t : ℝ, x = c + R • (Real.cos t • u + Real.sin t • v) then h.choose else 0
  have hθ : ∀ x ∈ A, x = c + R • (Real.cos (θ x) • u + Real.sin (θ x) • v) := fun x hx => by
    have h := hA x hx
    simp only [θ, dif_pos h]; exact h.choose_spec
  let φ : E d → E 2 := fun x => (R * Real.cos (θ x)) • e0 + (R * Real.sin (θ x)) • e1
  have hφ : ∀ x ∈ A, ∀ y ∈ A, dist (φ x) (φ y) = dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    apply norm_eq_of_sq_eq
    have h1 : φ x - φ y = (R * Real.cos (θ x) - R * Real.cos (θ y)) • e0 +
        (R * Real.sin (θ x) - R * Real.sin (θ y)) • e1 := by
      simp only [φ, sub_smul]; abel
    have h2 : x - y = (R * Real.cos (θ x) - R * Real.cos (θ y)) • u +
        (R * Real.sin (θ x) - R * Real.sin (θ y)) • v := by
      conv_lhs => rw [hθ x hx, hθ y hy]
      simp only [smul_add, smul_smul, sub_smul]; abel
    rw [h1, h2, norm_sq_pair he0 he1 he01, norm_sq_pair hu hv huv]
  have hsph : φ '' A ⊆ Metric.sphere 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have : ‖φ x‖ ^ 2 = R ^ 2 := by
      simp only [φ]
      rw [norm_sq_pair he0 he1 he01]
      have := Real.cos_sq_add_sin_sq (θ x)
      nlinarith [this]
    rw [← Real.sqrt_sq (norm_nonneg (φ x)), this, Real.sqrt_sq hR.le]
  have hinj := injOn_of_dist hφ
  have hAfin : A.Finite := Set.finite_of_encard_le_coe hcard
  have hfin : (φ '' A).Finite := hAfin.image φ
  have hnc : (φ '' A).ncard ≤ 5 := by
    have h5 : ((φ '' A).ncard : ℕ∞) ≤ 5 := by
      rw [hfin.cast_ncard_eq, hinj.encard_image]; exact hcard
    exact_mod_cast h5
  obtain ⟨x, hx⟩ := hne
  obtain ⟨-, -, hbody⟩ := hB (φ '' A) ⟨φ x, x, hx, rfl⟩ hfin hnc 0 R hsph
  exact ⟨hAfin, ⟨x, hx⟩, body_transfer φ hφ hbody⟩

end TargetO.RamseyCircleAC

#print axioms TargetO.RamseyCircleAC.A_of_B
#print axioms TargetO.RamseyCircleAC.C_of_B
