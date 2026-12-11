import Closure.Bridge2Defs

/-! # A5 paper 2 bridges, writer V1: lattices, minima, filtrations, SVP, SIVP, CVP, GapSVP

Run 2026-12-11T0628Z. Statements copied verbatim from `Bridge2Iface.lean`. The transport toolkit: `ev` is the
linear isometric equivalence `WithLp.linearEquiv` between `EuclideanSpace ℝ (Fin n)` and `Fin n → ℝ` (with the
readers' Euclidean norms); linear independence of square rational families is that of their real casts
(determinants). -/

open QL QL.Common QL.P02 QL.Euclid Matrix

namespace Bridge2

/-! ## Transport toolkit -/

/-- `ev` as a real linear equivalence. -/
noncomputable def v1_evL (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin n → ℝ)

lemma v1_evL_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : v1_evL n x = ev x := rfl

lemma v1_coe_evL {n : ℕ} : ⇑(v1_evL n) = ev := rfl

lemma v1_ev_injective {n : ℕ} : Function.Injective (ev : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
  (v1_evL n).injective

lemma v1_ev_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ev (x - y) = ev x - ev y :=
  (v1_evL n).map_sub x y

lemma v1_ev_toSpace {n : ℕ} (v : Fin n → ℚ) : ev (toSpace v) = rv v := by
  funext i
  rfl

lemma v1_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ = ReaderLat2A.eucl (ev x) := by
  rw [EuclideanSpace.norm_eq]
  simp [ReaderLat2A.eucl, ev, Real.norm_eq_abs, sq_abs]

lemma v1_vnorm {n : ℕ} (y : Fin n → ℝ) : ReaderLat2B.vnorm y = ReaderLat2A.eucl y := by
  simp [ReaderLat2B.vnorm, ReaderLat2B.vdot, ReaderLat2A.eucl, sq]

lemma v1_rv_eq_zero {n : ℕ} (v : Fin n → ℚ) : rv v = 0 ↔ v = 0 := by
  simp [funext_iff, rv]

/-- Linear independence of `n` rational vectors in `ℚ^n` over `ℚ` is that of their real casts over `ℝ`. -/
lemma v1_linIndep {n : ℕ} (v : Fin n → Fin n → ℚ) : LinearIndependent ℚ v ↔ LinearIndependent ℝ (rvs v) := by
  have h1 : LinearIndependent ℚ v ↔ IsUnit (Matrix.of v) :=
    Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of v)
  have h2 : LinearIndependent ℝ (rvs v) ↔ IsUnit ((Matrix.of v).map (Rat.cast : ℚ → ℝ)) :=
    Matrix.linearIndependent_rows_iff_isUnit (A := (Matrix.of v).map (Rat.cast : ℚ → ℝ))
  rw [h1, h2, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← Rat.cast_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, Rat.cast_ne_zero]

/-- The image of a frozen lattice is reader B's lattice. -/
lemma v1_lat_eq {n : ℕ} (B : RatMatrix n n) :
    ev '' (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) = (ReaderLat2B.latt B : Set (Fin n → ℝ)) := by
  have h : ev '' (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) =
      ((latticeOf B).map ((v1_evL n).toLinearMap.restrictScalars ℤ) : Set (Fin n → ℝ)) := by
    rw [Submodule.map_coe]; rfl
  rw [h, latticeOf, Submodule.map_span, ← Set.range_comp]
  unfold ReaderLat2B.latt
  congr 3

/-- Reader A's lattice is reader B's. -/
lemma v1_latOf_eq {n : ℕ} (B : RatMatrix n n) :
    ReaderLat2A.latOf B = (ReaderLat2B.latt B : Set (Fin n → ℝ)) := by
  ext x
  simp only [ReaderLat2A.latOf, ReaderLat2B.latt, SetLike.mem_coe, Set.mem_setOf_eq,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    funext i
    simp [hz i, Finset.sum_apply, mul_comm]
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun i => by simp [Finset.sum_apply, mul_comm]⟩

lemma v1_mem_iff {n : ℕ} (B : RatMatrix n n) (x : EuclideanSpace ℝ (Fin n)) :
    ev x ∈ ReaderLat2A.latOf B ↔ x ∈ latticeOf B := by
  rw [v1_latOf_eq, ← v1_lat_eq]
  exact v1_ev_injective.mem_set_image

lemma v1_rv_mem_iff {n : ℕ} (B : RatMatrix n n) (v : Fin n → ℚ) :
    rv v ∈ ReaderLat2A.latOf B ↔ toSpace v ∈ latticeOf B := by
  rw [← v1_ev_toSpace]
  exact v1_mem_iff B _

lemma v1_rv_mem_iffB {n : ℕ} (B : RatMatrix n n) (v : Fin n → ℚ) :
    rv v ∈ ReaderLat2B.latt B ↔ toSpace v ∈ latticeOf B := by
  rw [← v1_rv_mem_iff, v1_latOf_eq]
  rfl

/-- Spans transport along `ev`. -/
lemma v1_span_image {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule.span ℝ (ev '' s) = (Submodule.span ℝ s).map (v1_evL n).toLinearMap := by
  rw [Submodule.map_span]
  rfl

lemma v1_mem_span_iff {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ev x ∈ Submodule.span ℝ (ev '' s) ↔ x ∈ Submodule.span ℝ s := by
  rw [v1_span_image]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [v1_ev_injective hxy] at hy
  · intro hx
    exact Submodule.mem_map_of_mem hx

/-! ## Minima -/

/-- The dimension function of the minima, transported. -/
lemma v1_dim {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (l : ℝ) :
    Module.finrank ℝ (Submodule.span ℝ {y | y ∈ ev '' (L : Set (EuclideanSpace ℝ (Fin n))) ∧
      ReaderLat2A.eucl y ≤ l}) =
    Module.finrank ℝ (Submodule.span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l}) := by
  have h : {y | y ∈ ev '' (L : Set (EuclideanSpace ℝ (Fin n))) ∧ ReaderLat2A.eucl y ≤ l} =
      ev '' {x | x ∈ L ∧ ‖x‖ ≤ l} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, by rwa [v1_norm]⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rwa [← v1_norm]⟩
  rw [h, v1_span_image]
  exact LinearEquiv.finrank_map_eq _ _

lemma v1_dim_neg {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (l : ℝ) (hl : l < 0) :
    Module.finrank ℝ (Submodule.span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l}) = 0 := by
  have h : {x | x ∈ L ∧ ‖x‖ ≤ l} = (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    exact lt_of_lt_of_le hl (norm_nonneg x)
  rw [h, Submodule.span_empty, finrank_bot]

/-- Adding `0 ≤ l` to the set does not change its infimum. -/
lemma v1_sInf_eq (D : ℝ → ℕ) (hD : ∀ l < 0, D l = 0) (j : ℕ) :
    sInf {l : ℝ | j ≤ D l} = sInf {l : ℝ | 0 ≤ l ∧ j ≤ D l} := by
  rcases j with _ | j
  · have h1 : {l : ℝ | 0 ≤ D l} = Set.univ := by ext l; simp
    have h2 : {l : ℝ | 0 ≤ l ∧ 0 ≤ D l} = Set.Ici 0 := by ext l; simp
    rw [h1, h2, csInf_Ici, Real.sInf_of_not_bddBelow not_bddBelow_univ]
  · congr 1
    ext l
    constructor
    · intro h
      refine ⟨le_of_not_gt fun hl => ?_, h⟩
      rw [Set.mem_setOf_eq, hD l hl] at h
      omega
    · exact fun h => h.2

/-- Reader B's minima are reader A's. -/
lemma v1_succMin_eq {n : ℕ} (B : RatMatrix n n) (j : ℕ) :
    ReaderLat2B.succMin (ReaderLat2B.latt B) j = ReaderLat2A.minimum (ReaderLat2A.latOf B) j := by
  have hS : ∀ r : ℝ, Module.finrank ℝ (Submodule.span ℝ {x | x ∈ ReaderLat2B.latt B ∧ ReaderLat2B.vnorm x ≤ r}) =
      Module.finrank ℝ (Submodule.span ℝ {x | x ∈ ReaderLat2A.latOf B ∧ ReaderLat2A.eucl x ≤ r}) := by
    intro r
    have h : {x | x ∈ ReaderLat2B.latt B ∧ ReaderLat2B.vnorm x ≤ r} =
        {x | x ∈ ReaderLat2A.latOf B ∧ ReaderLat2A.eucl x ≤ r} := by
      ext x
      simp only [Set.mem_setOf_eq, v1_vnorm, v1_latOf_eq, SetLike.mem_coe]
    rw [h]
  simp only [ReaderLat2B.succMin, ReaderLat2A.minimum, hS]

theorem v1_min {n : ℕ} (B : RatMatrix n n) (j : ℕ) :
    successiveMinimum (latticeOf B) j = ReaderLat2A.minimum (ReaderLat2A.latOf B) j := by
  rw [successiveMinimum, ReaderLat2A.minimum, v1_latOf_eq, ← v1_lat_eq]
  simp only [v1_dim]
  exact v1_sInf_eq _ (fun l hl => v1_dim_neg _ l hl) j

/-! ## Short vectors, distances -/

lemma v1_short_image {n : ℕ} (v : Fin n → RatVector n) (r : ℝ) :
    ev '' ((fun i => toSpace (v i)) '' {i | ‖toSpace (v i)‖ ≤ r}) =
      rvs v '' {i | ReaderLat2A.eucl (rvs v i) ≤ r} := by
  rw [Set.image_image]
  simp only [v1_norm, v1_ev_toSpace]
  rfl

lemma v1_setB {n : ℕ} (w : Fin n → Fin n → ℝ) (P : Fin n → Prop) :
    {y | ∃ i, w i = y ∧ P i} = w '' {i | P i} := by
  ext y
  constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h2, h1⟩

lemma v1_infDist {n : ℕ} (B : RatMatrix n n) (t : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist t (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) =
      ReaderLat2A.distTo (ReaderLat2A.latOf B) (ev t) := by
  rw [ReaderLat2A.distTo, v1_latOf_eq, ← v1_lat_eq, Set.image_image, sInf_image', Metric.infDist_eq_iInf]
  congr 1
  funext y
  rw [dist_comm, dist_eq_norm, v1_norm, v1_ev_sub]

/-! ## 1. The lattice of a basis, and its successive minima -/

theorem lat_A {n : ℕ} (B : RatMatrix n n) :
    ev '' (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) = ReaderLat2A.latOf B := by
  rw [v1_lat_eq, v1_latOf_eq]

theorem lat_B {n : ℕ} (B : RatMatrix n n) : subB (latticeOf B) = ReaderLat2B.latt B := by
  unfold subB
  rw [v1_lat_eq]
  exact Submodule.span_eq _

theorem min_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (j : ℕ) :
    successiveMinimum (latticeOf B) j = ReaderLat2A.minimum (ReaderLat2A.latOf B) j :=
  v1_min B j

theorem min_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (j : ℕ) :
    successiveMinimum (latticeOf B) j = ReaderLat2B.succMin (ReaderLat2B.latt B) j := by
  rw [v1_min, v1_succMin_eq]

/-! ## 2. Approximating the filtration by minima (Definition 1.2), SVP, SIVP, CVP -/

theorem filt_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : Fin n → RatVector n) :
    (MinimaFiltration n γ).IsSolution B v ↔ ReaderLat2A.ApproxFiltration (ReaderLat2A.latOf B) (rvs v) γ := by
  show (AreIndependentLatticeVectors B v ∧
    ∀ x ∈ latticeOf B, x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (γ * ‖x‖)) ↔ _
  simp only [AreIndependentLatticeVectors, Euclid.spanOfShort, ReaderLat2A.ApproxFiltration]
  constructor
  · rintro ⟨⟨hmem, hli⟩, hspan⟩
    refine ⟨(v1_linIndep v).1 hli, fun i => (v1_rv_mem_iff B (v i)).2 (hmem i), ?_⟩
    intro y hy
    have hy' : y ∈ ev '' (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) := by rwa [lat_A]
    obtain ⟨x, hx, rfl⟩ := hy'
    have h := (v1_mem_span_iff _ x).2 (hspan x hx)
    rwa [v1_short_image, v1_norm] at h
  · rintro ⟨hli, hmem, hspan⟩
    refine ⟨⟨fun i => (v1_rv_mem_iff B (v i)).1 (hmem i), (v1_linIndep v).2 hli⟩, ?_⟩
    intro x hx
    have h := hspan (ev x) ((v1_mem_iff B x).2 hx)
    rw [← v1_norm, ← v1_short_image] at h
    exact (v1_mem_span_iff _ x).1 h

/-- Reader B's filtration condition is reader A's. -/
lemma v1_filt_AB {n : ℕ} (B : RatMatrix n n) (γ : ℝ) (w : Fin n → Fin n → ℝ) :
    ReaderLat2B.ApproxFilt (ReaderLat2B.latt B) w γ ↔ ReaderLat2A.ApproxFiltration (ReaderLat2A.latOf B) w γ := by
  simp only [ReaderLat2B.ApproxFilt, ReaderLat2A.ApproxFiltration, v1_vnorm, v1_setB, v1_latOf_eq,
    SetLike.mem_coe]

theorem filt_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : Fin n → RatVector n) :
    (MinimaFiltration n γ).IsSolution B v ↔ ReaderLat2B.ApproxFilt (ReaderLat2B.latt B) (rvs v) γ := by
  rw [v1_filt_AB]
  exact filt_A B hB γ v

theorem svp_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : RatVector n) :
    (SVP n γ).IsSolution B v ↔ ReaderLat2A.SVPsol (ReaderLat2A.latOf B) γ (rv v) := by
  show (toSpace v ∈ latticeOf B ∧ v ≠ 0 ∧ ‖toSpace v‖ ≤ γ * successiveMinimum (latticeOf B) 1) ↔ _
  rw [ReaderLat2A.SVPsol, v1_rv_mem_iff, Ne, Ne, v1_rv_eq_zero, v1_norm, v1_ev_toSpace, v1_min]

theorem sivp_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : Fin n → RatVector n) :
    (SIVP n γ).IsSolution B v ↔ ReaderLat2A.SIVPsol (ReaderLat2A.latOf B) γ (rvs v) := by
  show IsSIVP γ (latticeOf B) v ↔ _
  simp only [IsSIVP, ReaderLat2A.SIVPsol, v1_min, v1_norm, v1_ev_toSpace]
  have hm : ∀ i, toSpace (v i) ∈ latticeOf B ↔ rvs v i ∈ ReaderLat2A.latOf B :=
    fun i => (v1_rv_mem_iff B (v i)).symm
  simp only [hm, v1_linIndep]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h1, h3⟩
  · rintro ⟨h2, h1, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem sivp_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : Fin n → RatVector n) :
    (SIVP n γ).IsSolution B v ↔ ReaderLat2B.SolvesSIVP (ReaderLat2B.latt B) (rvs v) γ := by
  rw [sivp_A B hB γ v, ReaderLat2A.SIVPsol, ReaderLat2B.SolvesSIVP, v1_succMin_eq]
  simp only [v1_vnorm, v1_latOf_eq, SetLike.mem_coe, forall_and]

theorem cvp_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (t v : RatVector n) :
    (CVP n γ).IsSolution (B, t) v ↔ ReaderLat2A.CVPsol (ReaderLat2A.latOf B) γ (rv t) (rv v) := by
  show (toSpace v ∈ latticeOf B ∧ ‖toSpace v - toSpace t‖ ≤
    γ * Metric.infDist (toSpace t) (latticeOf B : Set (EuclideanSpace ℝ (Fin n)))) ↔ _
  rw [ReaderLat2A.CVPsol, v1_rv_mem_iff, v1_infDist, v1_norm, v1_ev_sub, v1_ev_toSpace, v1_ev_toSpace]

theorem cvp_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (t v : RatVector n) :
    (CVP n γ).IsSolution (B, t) v ↔ (rv v ∈ ReaderLat2B.latt B ∧
      ReaderLat2B.vnorm (rv v - rv t) ≤ γ * ⨅ x : ReaderLat2B.latt B, ReaderLat2B.vnorm (x.1 - rv t)) := by
  rw [cvp_A B hB γ t v, ReaderLat2A.CVPsol, ReaderLat2A.distTo, v1_latOf_eq, sInf_image']
  simp only [v1_vnorm, SetLike.mem_coe]
  rfl

/-! ## 5. GapSVP -/

theorem gap_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (d : ℚ) (hd : 0 < d) (ans : Bool) :
    (GapSVP n γ).IsSolution (B, d) ans ↔ ReaderLat2A.GapSVPcorrect (ReaderLat2A.latOf B) γ d ans := by
  show ((HasIndependentColumns B ∧ 0 < d ∧ successiveMinimum (latticeOf B) 1 ≤ d) → ans = true) ∧
    ((HasIndependentColumns B ∧ 0 < d ∧ γ * d < successiveMinimum (latticeOf B) 1) → ans = false) ↔ _
  simp only [ReaderLat2A.GapSVPcorrect, v1_min, hB, hd, true_and]

end Bridge2

#print axioms Bridge2.lat_A
#print axioms Bridge2.lat_B
#print axioms Bridge2.min_A
#print axioms Bridge2.min_B
#print axioms Bridge2.filt_A
#print axioms Bridge2.filt_B
#print axioms Bridge2.svp_A
#print axioms Bridge2.sivp_A
#print axioms Bridge2.sivp_B
#print axioms Bridge2.cvp_A
#print axioms Bridge2.cvp_B
#print axioms Bridge2.gap_A
