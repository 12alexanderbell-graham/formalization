import Mathlib
import Readings.RamseyQuad
import ComparatorChallenges.EuclideanRamseyQuadratic
import Closure.QuadAlg

/-! # Target O, family O21: the quadratic-independence sufficient condition (introduction lines 109-111), every
reader, from the frozen `spherical_quadraticIndependent_ramsey_all` (run 2026-12-18T1227Z)

Readers A, B, C (e32e2b91, run 2026-12-18T1027Z) state: a finite nonempty spherical set in ℝ^d, any d, whose
evaluation functionals on the real polynomials of total degree ≤ 2 are ℝ-linearly independent, is Ramsey. The
frozen theorem asks for an injective enumeration with full affine span, a centre, and independence over the
coordinate field of the vectors of products of augmented coordinates. Bridges (`runs/2026-12-18T1027Z/O/ramseyquad/PLAN.md`):
1. the set is carried isometrically into ℝ^k, k the dimension of the span of `a i - x0`, by an orthonormal basis
   of that span (`b i`); there it has full affine span (`span_b`), it is spherical (centre: the projection of the
   old centre, `sphere_b`), and distances are kept (`dist_b`);
2. the coordinates of `a i` are fixed affine combinations of those of `b i`, so a relation among the frozen
   product vectors of `b` annihilates every degree ≤ 2 polynomial at the points `a i` (`QuadAlg.vanish_quad`),
   and ℝ-independence of the evaluations forces it to be trivial; a relation over the coordinate field is a
   real relation (`indep_b`);
3. the frozen `Ramsey b` pulls back to the readers' Ramsey body on `A` (`body_of_ramsey`). -/

namespace TargetO.RamseyQuad

open MvPolynomial OAI.EuclideanRamsey TargetO.QuadAlg

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The common body of the readers' Ramsey property. -/
def Body {d : ℕ} (A : Set (E d)) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ ∀ c : E D → Fin r, ∃ f : E d → E D,
    (∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y) ∧ ∃ k : Fin r, ∀ x ∈ A, c (f x) = k

/-- The readers' evaluation functional (all three readers' definitions unfold to this). -/
noncomputable def ev {d : ℕ} (x : E d) : restrictTotalDegree (Fin d) ℝ 2 →ₗ[ℝ] ℝ :=
  (aeval (R := ℝ) (fun i : Fin d => x i)).toLinearMap ∘ₗ (restrictTotalDegree (Fin d) ℝ 2).subtype

/-- The frozen Ramsey property of an enumeration pulls back to the readers' body on its range, along any
configuration with the same distances. -/
theorem body_of_ramsey {s d k : ℕ} (a : Fin s → E d) (ha : Function.Injective a) (b : Fin s → E k)
    (hb : ∀ i j, dist (b i) (b j) = dist (a i) (a j)) (h : Ramsey b) : Body (Set.range a) := by
  classical
  intro r hr2
  obtain ⟨D, hD, hc⟩ := h r hr2
  refine ⟨D, hD, fun c => ?_⟩
  obtain ⟨bb, hbb, k0, hk⟩ := hc c
  let f : E d → E D := fun x => if hx : ∃ i, a i = x then bb hx.choose else 0
  have hfa : ∀ i, f (a i) = bb i := by
    intro i
    have hx : ∃ j, a j = a i := ⟨i, rfl⟩
    simp only [f, dif_pos hx]
    rw [ha hx.choose_spec]
  refine ⟨f, ?_, k0, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hfa, hfa, hbb i j, hb i j]
  · rintro _ ⟨i, rfl⟩
    rw [hfa]; exact hk i

theorem norm_eq_of_sq_eq' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq hy, h]

section geometry

variable {s d : ℕ} (a : Fin s → E d) (x0 : E d)

/-- The span of the differences `a i - x0`. -/
noncomputable abbrev W : Submodule ℝ (E d) := Submodule.span ℝ (Set.range fun i => a i - x0)

noncomputable abbrev ob : OrthonormalBasis (Fin (Module.finrank ℝ (W a x0))) ℝ (W a x0) :=
  stdOrthonormalBasis ℝ (W a x0)

/-- The differences as elements of the span. -/
def u (i : Fin s) : W a x0 := ⟨a i - x0, Submodule.subset_span ⟨i, rfl⟩⟩

/-- The configuration carried into ℝ^k by the orthonormal basis. -/
noncomputable def bpt (i : Fin s) : E (Module.finrank ℝ (W a x0)) := (ob a x0).repr (u a x0 i)

theorem dist_b (i j : Fin s) : dist (bpt a x0 i) (bpt a x0 j) = dist (a i) (a j) := by
  rw [dist_eq_norm, dist_eq_norm, bpt, bpt, ← map_sub, LinearIsometryEquiv.norm_map]
  have : ((u a x0 i - u a x0 j : W a x0) : E d) = a i - a j := by
    simp only [u, Submodule.coe_sub]; abel
  rw [← this]; rfl

theorem span_u : Submodule.span ℝ (Set.range (u a x0)) = ⊤ := by
  have : Set.range (u a x0) = Subtype.val ⁻¹' (Set.range fun i => a i - x0) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  rw [this]; exact Submodule.span_span_coe_preimage

theorem span_b (i0 : Fin s) (hi0 : a i0 = x0) : affineSpan ℝ (Set.range (bpt a x0)) = ⊤ := by
  have h0 : bpt a x0 i0 = 0 := by
    have : u a x0 i0 = 0 := Subtype.ext (by simp [u, hi0])
    simp [bpt, this]
  have hmem : bpt a x0 i0 ∈ Set.range (bpt a x0) := ⟨i0, rfl⟩
  have hvs : vectorSpan ℝ (Set.range (bpt a x0)) = ⊤ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hmem, h0]
    simp only [vsub_eq_sub, sub_zero, Set.image_id']
    have hr : Set.range (bpt a x0) = (ob a x0).repr.toLinearEquiv.toLinearMap '' Set.range (u a x0) := by
      rw [← Set.range_comp]; rfl
    rw [hr, ← Submodule.map_span, span_u, Submodule.map_top, LinearEquiv.range]
  have hne := (affineSpan_nonempty ℝ).mpr (⟨_, hmem⟩ : (Set.range (bpt a x0)).Nonempty)
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne, direction_affineSpan]
  exact hvs

theorem sphere_b (z : E d) (ρ : ℝ) (hz : ∀ i, dist (a i) z = ρ) :
    ∃ c r, ∀ i, dist (bpt a x0 i) c = r := by
  set p : E d := (W a x0).starProjection (z - x0) with hp
  have hpW : p ∈ W a x0 := (W a x0).starProjection_apply_mem _
  refine ⟨(ob a x0).repr ⟨p, hpW⟩, Real.sqrt (ρ ^ 2 - ‖z - x0 - p‖ ^ 2), fun i => ?_⟩
  have hv : a i - x0 - p ∈ W a x0 := Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) hpW
  have horth : inner ℝ (a i - x0 - p) (z - x0 - p) = 0 := by
    rw [real_inner_comm, hp]
    exact Submodule.starProjection_inner_eq_zero (z - x0) _ hv
  have hsplit : a i - z = (a i - x0 - p) - (z - x0 - p) := by abel
  have hsq : ‖a i - x0 - p‖ ^ 2 = ρ ^ 2 - ‖z - x0 - p‖ ^ 2 := by
    have h1 := norm_sub_sq_real (a i - x0 - p) (z - x0 - p)
    rw [← hsplit, horth, ← dist_eq_norm, hz i] at h1
    linarith
  have hd : dist (bpt a x0 i) ((ob a x0).repr ⟨p, hpW⟩) = ‖a i - x0 - p‖ := by
    rw [dist_eq_norm, bpt, ← map_sub, LinearIsometryEquiv.norm_map]
    rfl
  rw [hd, ← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem coords (i : Fin s) (j : Fin d) :
    a i j = x0 j * 1 + ∑ m, ((ob a x0 m : W a x0) : E d) j * bpt a x0 i m := by
  have hsum := (ob a x0).sum_repr (u a x0 i)
  have h := congrArg (fun w : W a x0 => ((w : E d) j)) hsum
  simp only [Submodule.coe_sum, Submodule.coe_smul, u] at h
  rw [WithLp.ofLp_sum] at h
  simp only [Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h
  rw [mul_one, bpt]
  have : ∑ m, ((ob a x0 m : W a x0) : E d) j * ((ob a x0).repr (u a x0 i)) m =
      ∑ m, ((ob a x0).repr (u a x0 i)) m * ((ob a x0 m : W a x0) : E d) j :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [this]; simp only [u] at h ⊢; linarith

theorem indep_b (hind : LinearIndependent ℝ (fun i => ev (a i))) :
    LinearIndependent (Coeff (bpt a x0))
      (fun i (q : Option (Fin (Module.finrank ℝ (W a x0))) × Option (Fin (Module.finrank ℝ (W a x0)))) =>
        augmented (bpt a x0) i q.1 * augmented (bpt a x0) i q.2) := by
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro g hg i
  let c : Fin s → ℝ := fun i => ((g i : Coeff (bpt a x0)) : ℝ)
  let z : Fin s → Option (Fin (Module.finrank ℝ (W a x0))) → ℝ := fun i γ => ((augmented (bpt a x0) i γ : Coeff (bpt a x0)) : ℝ)
  have hz : ∀ i, z i none = 1 := by intro i; simp [z, augmented]
  have hzs : ∀ i m, z i (some m) = bpt a x0 i m := by intro i m; rfl
  have hc : ∀ γ δ, ∑ i, c i * (z i γ * z i δ) = 0 := by
    intro γ δ
    have h1 := congrFun hg (γ, δ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    have h2 := congrArg (fun t : Coeff (bpt a x0) => (t : ℝ)) h1
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at h2
    simpa [c, z, mul_assoc] using h2
  have hx : ∀ j, ∃ M : Option (Fin (Module.finrank ℝ (W a x0))) → ℝ, ∀ i, (fun j => a i j) j = ∑ γ, M γ * z i γ := by
    intro j
    refine ⟨fun γ => match γ with | none => x0 j | some m => ((ob a x0 m : W a x0) : E d) j, fun i => ?_⟩
    rw [Fintype.sum_option, hz]
    simp only [hzs]
    exact coords a x0 i j
  have hrel : ∑ i, c i • ev (a i) = 0 := by
    refine LinearMap.ext fun p => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, ev,
      LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
    exact vanish_quad z hz c hc (fun i j => a i j) hx p.1 p.2
  have hci := hind c hrel i
  exact Subtype.ext (by simpa [c] using hci)

end geometry

/-- Every reader's claim, in the common form: from the frozen theorem. -/
theorem core (hfroz : type_of% @spherical_quadraticIndependent_ramsey_all) {d : ℕ} (A : Finset (E d))
    (hne : A.Nonempty) (hsph : ∃ z : E d, ∃ ρ : ℝ, ∀ x ∈ A, dist x z = ρ)
    (hind : LinearIndependent ℝ (fun x : A => ev (x : E d))) : Body (A : Set (E d)) := by
  classical
  obtain ⟨x0, hx0⟩ := hne
  let e := A.equivFin
  let a : Fin A.card → E d := fun i => (e.symm i).1
  have ha : Function.Injective a := fun i j h => e.symm.injective (Subtype.ext h)
  have hra : Set.range a = A := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp [a]⟩
  let i0 := e ⟨x0, hx0⟩
  have hi0 : a i0 = x0 := by simp [a, i0]
  have hinda : LinearIndependent ℝ (fun i => ev (a i)) := hind.comp e.symm e.symm.injective
  obtain ⟨z, ρ, hz⟩ := hsph
  have hbinj : Function.Injective (bpt a x0) := by
    intro i j h
    have := dist_b a x0 i j
    rw [h, dist_self] at this
    exact ha (dist_eq_zero.mp this.symm)
  have hRb := hfroz (bpt a x0) hbinj (span_b a x0 i0 hi0) (sphere_b a x0 z ρ (fun i => hz _ (e.symm i).2))
    (indep_b a x0 hinda)
  have := body_of_ramsey a ha (bpt a x0) (dist_b a x0) hRb
  rwa [hra] at this

theorem A_quad : (type_of% @spherical_quadraticIndependent_ramsey_all) → (type_of% @ReaderQA.reading_quadratic) :=
  fun h _ A hne hsph hind => ⟨hne, core h A hne hsph hind⟩

theorem B_quad : (type_of% @spherical_quadraticIndependent_ramsey_all) → (type_of% @ReaderQB.reading_quadratic) :=
  fun h _ A hne hsph hind => core h A hne hsph hind

theorem C_quad : (type_of% @spherical_quadraticIndependent_ramsey_all) → (type_of% @ReaderQC.reading_quadratic) :=
  fun h _ A hne hsph hind => core h A hne hsph hind

end TargetO.RamseyQuad

#print axioms TargetO.RamseyQuad.A_quad
#print axioms TargetO.RamseyQuad.B_quad
#print axioms TargetO.RamseyQuad.C_quad
