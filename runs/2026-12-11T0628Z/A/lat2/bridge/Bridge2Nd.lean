import Closure.Bridge2Defs

open QL QL.Common QL.P02 QL.Euclid Matrix

namespace Bridge2

section V2
variable {n : ℕ}

lemma v2_toSpace_apply (v : Fin n → ℚ) (i : Fin n) :
    (toSpace v : EuclideanSpace ℝ (Fin n)) i = (v i : ℝ) := rfl

lemma v2_ev_toSpace (v : Fin n → ℚ) : ev (toSpace v : EuclideanSpace ℝ (Fin n)) = rv v := rfl

/-- The columns of `B` as points of the Euclidean space. -/
noncomputable def v2col (B : RatMatrix n n) (j : Fin n) : EuclideanSpace ℝ (Fin n) := toSpace (B.col j)

lemma v2_latticeOf (B : RatMatrix n n) : latticeOf B = Submodule.span ℤ (Set.range (v2col B)) := rfl

lemma v2_linInd (B : RatMatrix n n) (hB : HasIndependentColumns B) : LinearIndependent ℤ (v2col B) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hq := (Fintype.linearIndependent_iff.mp hB) (fun j => (g j : ℚ)) ?_ i
  · exact_mod_cast hq
  funext k
  have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x k) hg
  simp [v2col, v2_toSpace_apply] at this
  simp
  exact_mod_cast this

lemma v2_mem_iff (B : RatMatrix n n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ latticeOf B ↔ ∃ z : Fin n → ℤ, ∀ i, ev x i = ∑ j, (B i j : ℝ) * (z j : ℝ) := by
  rw [v2_latticeOf, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, fun i => ?_⟩
    simp [ev, v2col, v2_toSpace_apply, mul_comm]
  · rintro ⟨z, h⟩
    refine ⟨z, ?_⟩
    ext i
    have := h i
    simp [ev] at this
    simp [v2col, v2_toSpace_apply, this, mul_comm]

lemma v2_coord (B : RatMatrix n n) (hB : HasIndependentColumns B) (b : Module.Basis (Fin n) ℤ (latticeOf B))
    (j l : Fin n) :
    ((b j : latticeOf B) : EuclideanSpace ℝ (Fin n)) l =
      (B.map (Rat.cast : ℚ → ℝ) * ((Module.Basis.span (v2_linInd B hB)).toMatrix b).map (Int.cast : ℤ → ℝ)) l j := by
  set c : Module.Basis (Fin n) ℤ (latticeOf B) := Module.Basis.span (v2_linInd B hB) with hc
  have hcj : ∀ i, ((c i : latticeOf B) : EuclideanSpace ℝ (Fin n)) = v2col B i := fun i =>
    congrArg Subtype.val (Module.Basis.span_apply (v2_linInd B hB) i)
  have := c.sum_toMatrix_smul_self b j
  rw [← this]
  simp only [Submodule.coe_sum, SetLike.val_smul, hcj]
  simp [Matrix.mul_apply, v2col, v2_toSpace_apply, mul_comm]
  rfl

lemma v2_gram_det (B : RatMatrix n n) (hB : HasIndependentColumns B) (k : ℕ)
    (b : Module.Basis (Fin k) ℤ (latticeOf B)) :
    (gram ℝ fun i => ((b i : latticeOf B) : EuclideanSpace ℝ (Fin n))).det = (B.det : ℝ) ^ 2 := by
  set c : Module.Basis (Fin n) ℤ (latticeOf B) := Module.Basis.span (v2_linInd B hB) with hc
  have hk : k = n := by simpa using Fintype.card_congr (b.indexEquiv c)
  subst hk
  set P := c.toMatrix b with hP
  set M : Matrix (Fin k) (Fin k) ℝ := B.map (Rat.cast : ℚ → ℝ) * P.map (Int.cast : ℤ → ℝ) with hM
  have hg : (gram ℝ fun i => ((b i : latticeOf B) : EuclideanSpace ℝ (Fin k))) = Mᵀ * M := by
    ext i j
    simp only [gram, Matrix.of_apply, PiLp.inner_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [v2_coord B hB b i x, v2_coord B hB b j x]
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  have hu : IsUnit P.det := by
    have h1 := c.toMatrix_mul_toMatrix_flip b
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at h2
    exact ⟨⟨P.det, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
  have hPd : ((P.det : ℝ)) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
  have hB' : (B.map (Rat.cast : ℚ → ℝ)).det = (B.det : ℝ) := by
    have := (Rat.castHom ℝ).map_det B
    simpa using this.symm
  have hP' : (P.map (Int.cast : ℤ → ℝ)).det = (P.det : ℝ) := by
    have := (Int.castRingHom ℝ).map_det P
    simpa using this.symm
  rw [hg, Matrix.det_mul, Matrix.det_transpose, hM, Matrix.det_mul, hB', hP']
  linear_combination (B.det : ℝ) ^ 2 * hPd

lemma v2_free (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    Module.Free ℤ (latticeOf B) ∧ Module.Finite ℤ (latticeOf B) :=
  ⟨Module.Free.of_basis (Module.Basis.span (v2_linInd B hB) : Module.Basis (Fin n) ℤ (latticeOf B)),
    Module.Finite.of_basis (Module.Basis.span (v2_linInd B hB) : Module.Basis (Fin n) ℤ (latticeOf B))⟩

lemma v2_covolume (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    covolume (latticeOf B) = |(B.det : ℝ)| := by
  rw [covolume, dif_pos (v2_free B hB)]
  rw [v2_gram_det B hB, Real.sqrt_sq_eq_abs]

lemma v2_rank (B : RatMatrix n n) (hB : HasIndependentColumns B) : latticeRank (latticeOf B) = n := by
  unfold latticeRank
  exact (Module.finrank_eq_card_basis
    (Module.Basis.span (v2_linInd B hB) : Module.Basis (Fin n) ℤ (latticeOf B))).trans (Fintype.card_fin n)

lemma v2_nd (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    normalizedDet (latticeOf B) = |(B.det : ℝ)| ^ ((n : ℝ)⁻¹) := by
  rw [normalizedDet, v2_covolume B hB, v2_rank B hB]

lemma v2_mem_lattB (B : RatMatrix n n) (y : Fin n → ℝ) :
    y ∈ ReaderLat2B.latt B ↔ ∃ z : Fin n → ℤ, ∀ i, y i = ∑ j, (B i j : ℝ) * (z j : ℝ) := by
  rw [ReaderLat2B.latt, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, fun i => ?_⟩
    simp [mul_comm]
  · rintro ⟨z, h⟩
    refine ⟨z, ?_⟩
    funext i
    simp [h i, mul_comm]

lemma v2_mem_A (B : RatMatrix n n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ latticeOf B ↔ ev x ∈ ReaderLat2A.latOf B := by
  rw [v2_mem_iff]; rfl

lemma v2_mem_B (B : RatMatrix n n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ latticeOf B ↔ ev x ∈ (ReaderLat2B.latt B : Set (Fin n → ℝ)) := by
  rw [v2_mem_iff, SetLike.mem_coe, v2_mem_lattB]

lemma v2_rv_ne (v : Fin n → ℚ) : rv v ≠ 0 ↔ v ≠ 0 := by
  constructor
  · rintro h rfl; exact h (funext fun i => by simp [rv])
  · intro h h'
    exact h (funext fun i => by simpa [rv] using congrFun h' i)

lemma v2_norm (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ = Real.sqrt (∑ i, ev x i ^ 2) := by
  simp [ev, EuclideanSpace.norm_eq]

lemma v2_inner (x y : EuclideanSpace ℝ (Fin n)) : inner ℝ x y = ∑ i, ev x i * ev y i := by
  simp [ev, PiLp.inner_apply, mul_comm]

lemma v2_mem_dual (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (S : Set (Fin n → ℝ))
    (hS : ∀ x, x ∈ Λ ↔ ev x ∈ S) (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ dual Λ ↔ ev w ∈ Submodule.span ℝ S ∧ ∀ y ∈ S, ∃ z : ℤ, ∑ i, ev w i * y i = z := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have he : ∀ x, e x = ev x := fun _ => rfl
  have hSe : S = e '' (Λ : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, (hS _).2 ?_, e.apply_symm_apply y⟩
      rw [← he, e.apply_symm_apply]; exact hy
    · rintro ⟨x, hx, rfl⟩
      rw [he]; exact (hS x).1 hx
  have hspan : ev w ∈ Submodule.span ℝ S ↔ w ∈ Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) := by
    have himg := Submodule.span_image (s := (Λ : Set (EuclideanSpace ℝ (Fin n)))) e.toLinearMap
    simp only [LinearEquiv.coe_coe] at himg
    rw [hSe, himg]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have : x = w := e.injective (by simpa [he] using hxe)
      exact this ▸ hx
    · intro hw
      exact ⟨w, hw, rfl⟩
  rw [dual, Submodule.mem_inf, Submodule.restrictScalars_mem, LinearMap.BilinForm.mem_dualSubmodule, hspan]
  refine and_congr Iff.rfl ⟨fun h y hy => ?_, fun h y hy => ?_⟩
  · rw [hSe] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' : inner ℝ w x ∈ (1 : Submodule ℤ ℝ) := h x hx
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp hx'
    simp only [algebraMap_int_eq, eq_intCast] at hz
    refine ⟨z, ?_⟩
    rw [he, ← v2_inner]
    exact hz.symm
  · obtain ⟨z, hz⟩ := h (ev y) ((hS y).1 hy)
    change inner ℝ w y ∈ (1 : Submodule ℤ ℝ)
    refine Submodule.mem_one.mpr ⟨z, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, v2_inner]
    exact hz.symm

lemma v2_nd_A (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    normalizedDet (latticeOf B) = ReaderLat2A.ndOf B := by
  rw [v2_nd B hB, ReaderLat2A.ndOf, one_div]

lemma v2_nd_B (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    normalizedDet (latticeOf B) = ReaderLat2B.nd B := by
  have hB' : (B.map (Rat.cast : ℚ → ℝ)).det = (B.det : ℝ) := by
    have := (Rat.castHom ℝ).map_det B
    simpa using this.symm
  rw [v2_nd B hB, ReaderLat2B.nd, hB', one_div]

lemma v2_eucl (v : Fin n → ℚ) : ‖(toSpace v : EuclideanSpace ℝ (Fin n))‖ = ReaderLat2A.eucl (rv v) := by
  rw [v2_norm, v2_ev_toSpace]; rfl

lemma v2_vnorm (v : Fin n → ℚ) : ‖(toSpace v : EuclideanSpace ℝ (Fin n))‖ = ReaderLat2B.vnorm (rv v) := by
  rw [v2_norm, v2_ev_toSpace, ReaderLat2B.vnorm, ReaderLat2B.vdot]
  simp only [sq]

end V2

theorem nd_A {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    normalizedDet (latticeOf B) = ReaderLat2A.ndOf B := v2_nd_A B hB

theorem nd_B {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    normalizedDet (latticeOf B) = ReaderLat2B.nd B := v2_nd_B B hB

theorem hsvp_A {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) (g : ℝ) (v : RatVector n) :
    (HSVP n g).IsSolution B v ↔
      rv v ∈ ReaderLat2A.latOf B ∧ rv v ≠ 0 ∧ ReaderLat2A.eucl (rv v) ≤ g * ReaderLat2A.ndOf B := by
  show toSpace v ∈ latticeOf B ∧ v ≠ 0 ∧ ‖toSpace v‖ ≤ g * normalizedDet (latticeOf B) ↔ _
  rw [v2_mem_A, v2_ev_toSpace, v2_rv_ne, v2_eucl, v2_nd_A B hB]

theorem hsvp_B {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) (g : ℝ) (v : RatVector n) :
    (HSVP n g).IsSolution B v ↔
      rv v ∈ ReaderLat2B.latt B ∧ rv v ≠ 0 ∧ ReaderLat2B.vnorm (rv v) ≤ g * ReaderLat2B.nd B := by
  show toSpace v ∈ latticeOf B ∧ v ≠ 0 ∧ ‖toSpace v‖ ≤ g * normalizedDet (latticeOf B) ↔ _
  rw [v2_mem_B, v2_ev_toSpace, SetLike.mem_coe, v2_rv_ne, v2_vnorm, v2_nd_B B hB]

theorem hsvpDual_A {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) (g : ℝ)
    (v : RatVector n) :
    (HermiteSVPOrDual n g).IsSolution B (v, true) ↔
      rv v ∈ ReaderLat2A.dualSet (ReaderLat2A.latOf B) ∧ rv v ≠ 0 ∧
        ReaderLat2A.eucl (rv v) ≤ g / ReaderLat2A.ndOf B := by
  show toSpace v ∈ dual (latticeOf B) ∧ v ≠ 0 ∧ ‖toSpace v‖ ≤ g / normalizedDet (latticeOf B) ↔ _
  rw [v2_mem_dual (latticeOf B) (ReaderLat2A.latOf B) (v2_mem_A B), v2_ev_toSpace, v2_rv_ne, v2_eucl,
    v2_nd_A B hB]
  rfl

theorem hsvpDual_B {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) (g : ℝ)
    (v : RatVector n) :
    (HermiteSVPOrDual n g).IsSolution B (v, true) ↔
      rv v ∈ ReaderLat2B.dualIn (ReaderLat2B.latt B) ∧ rv v ≠ 0 ∧ ReaderLat2B.vnorm (rv v) ≤ g / ReaderLat2B.nd B := by
  show toSpace v ∈ dual (latticeOf B) ∧ v ≠ 0 ∧ ‖toSpace v‖ ≤ g / normalizedDet (latticeOf B) ↔ _
  rw [v2_mem_dual (latticeOf B) _ (v2_mem_B B), v2_ev_toSpace, v2_rv_ne, v2_vnorm, v2_nd_B B hB]
  rfl

end Bridge2

#print axioms Bridge2.nd_A
#print axioms Bridge2.nd_B
#print axioms Bridge2.hsvp_A
#print axioms Bridge2.hsvp_B
#print axioms Bridge2.hsvpDual_A
#print axioms Bridge2.hsvpDual_B
