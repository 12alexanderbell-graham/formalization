import Closure.Bridge3Defs

/-! # A5 paper 3 bridges, writer W3: successive minima, SIVP, the q-ary lattice `Λ^⊥(A)` -/

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Bridge3

/-! ## Helpers -/

open Module Submodule in
/-- `n ≤ dim span S` iff `S` holds `n` linearly independent vectors (in `ℝ^n`). -/
theorem W3_rank_iff {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    n ≤ finrank ℝ (span ℝ S) ↔
      ∃ w : Fin n → EuclideanSpace ℝ (Fin n), LinearIndependent ℝ w ∧ ∀ i, w i ∈ S := by
  constructor
  · intro h
    obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℝ S
    have : Finite b := hli.finite
    letI : Fintype b := Fintype.ofFinite b
    have hcard : finrank ℝ (span ℝ S) = Fintype.card b := by
      rw [← hspan, ← finrank_span_eq_card hli, Subtype.range_coe]
    rw [hcard] at h
    let e : Fin n ↪ b := (Fin.castLEEmb h).trans (Fintype.equivFin b).symm.toEmbedding
    exact ⟨fun i => (e i : EuclideanSpace ℝ (Fin n)), hli.comp e e.injective, fun i => hbS (e i).2⟩
  · rintro ⟨w, hw, hS⟩
    have h1 : finrank ℝ (span ℝ (Set.range w)) = n := by
      rw [finrank_span_eq_card hw, Fintype.card_fin]
    have h2 := Submodule.finrank_mono (R := ℝ) (span_mono (R := ℝ) (Set.range_subset_iff.2 hS))
    rw [h1] at h2
    exact h2

theorem W3_norm {n : ℕ} (v : Fin n → ℝ) : ‖WithLp.toLp 2 v‖ = ReaderLat3A.eNorm v := by
  rw [EuclideanSpace.norm_eq, ReaderLat3A.eNorm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

theorem W3_succ_set {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    {l : ℝ | n ≤ Module.finrank ℝ (Submodule.span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l})} =
      {r : ℝ | ∃ v : Fin n → (Fin n → ℝ), LinearIndependent ℝ v ∧
        ∀ i, v i ∈ {v | WithLp.toLp 2 v ∈ L} ∧ ReaderLat3A.eNorm (v i) ≤ r} := by
  ext l
  simp only [Set.mem_setOf_eq]
  rw [W3_rank_iff]
  constructor
  · rintro ⟨w, hw, hS⟩
    refine ⟨fun i => WithLp.ofLp (w i), ?_, fun i => ?_⟩
    · exact hw.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (LinearEquiv.ker _)
    · rw [← W3_norm, WithLp.toLp_ofLp]; exact hS i
  · rintro ⟨v, hv, hS⟩
    refine ⟨fun i => WithLp.toLp 2 (v i),
      hv.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _),
      fun i => ⟨(hS i).1, ?_⟩⟩
    rw [W3_norm]; exact (hS i).2

theorem W3_toSpace {ι : Type} (x : ι → ℚ) : toSpace x = WithLp.toLp 2 (fun i => (x i : ℝ)) := rfl

theorem W3_intPoint {ι : Type} (x : ι → ℤ) : Euclid.integerPoint x = WithLp.toLp 2 (fun i => (x i : ℝ)) := rfl

theorem W3_li_cast {n : ℕ} (z : Fin n → Fin n → ℚ) :
    LinearIndependent ℚ z ↔ LinearIndependent ℝ (fun i j => (z i j : ℝ)) := by
  have h1 : LinearIndependent ℚ z ↔ IsUnit (Matrix.of z) :=
    Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of z)
  have h2 : LinearIndependent ℝ (fun i j => (z i j : ℝ)) ↔ IsUnit ((Rat.castHom ℝ).mapMatrix (Matrix.of z)) :=
    Matrix.linearIndependent_rows_iff_isUnit (A := (Rat.castHom ℝ).mapMatrix (Matrix.of z))
  rw [h1, h2, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
    ← RingHom.map_det, Rat.coe_castHom, Rat.cast_ne_zero]

theorem W3_lat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ latticeOf B ↔ v ∈ ReaderLat3A.latticeOf B := by
  have key : ∀ c : Fin n → ℤ, ∑ j, c j • toSpace (B.col j) =
      WithLp.toLp 2 (ReaderLat3A.realMat B *ᵥ fun j => (c j : ℝ)) := by
    intro c
    apply WithLp.ofLp_injective 2
    funext i
    simp [W3_toSpace, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, ReaderLat3A.realMat,
      zsmul_eq_mul, mul_comm]
  simp only [latticeOf, spannedLattice, Submodule.mem_span_range_iff_exists_fun, key]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, (WithLp.toLp_injective 2 hc).symm⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

theorem W3_ker_mem {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (v : Fin N → ℝ) :
    WithLp.toLp 2 v ∈ kernelLattice A ↔
      ∃ z : Fin N → ℤ, v = (fun i => (z i : ℝ)) ∧ ∀ r, ∑ j, A r j * (z j : ZMod q) = 0 := by
  have key : ∀ z : Fin N → ℤ, z ∈ relations A.col ↔ ∀ r, ∑ j, A r j * (z j : ZMod q) = 0 := by
    intro z
    simp only [relations, LinearMap.mem_ker, latticePoint, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.zero_apply]
    refine forall_congr' fun r => ?_
    simp [Matrix.col, zsmul_eq_mul, mul_comm]
  simp only [kernelLattice, Euclid.relationLattice, Submodule.mem_map, key, W3_intPoint]
  constructor
  · rintro ⟨z, hz, hv⟩; exact ⟨z, (WithLp.toLp_injective 2 hv).symm, hz⟩
  · rintro ⟨z, rfl, hz⟩; exact ⟨z, hz, rfl⟩

/-- Generic SIVP bridge, for any description `Lset` of the lattice `L`. -/
theorem W3_sivp {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (Lset : Set (Fin n → ℝ))
    (hL : ∀ v, WithLp.toLp 2 v ∈ L ↔ v ∈ Lset) (γ : ℝ) (z : Fin n → RatVector n) :
    IsSIVP γ L z ↔ ReaderLat3A.IsSIVPSolution Lset γ (fun i j => (z i j : ℝ)) := by
  have hset : Lset = {v | WithLp.toLp 2 v ∈ L} := by ext v; exact (hL v).symm
  have hlam : Euclid.successiveMinimum L n = ReaderLat3A.lambdaLast Lset := by
    rw [hset, Euclid.successiveMinimum, ReaderLat3A.lambdaLast, W3_succ_set]
  rw [IsSIVP, ReaderLat3A.IsSIVPSolution, hlam, W3_li_cast]
  simp only [W3_toSpace, hL, W3_norm]
  constructor
  · rintro ⟨⟨hA, hli⟩, hN⟩; exact ⟨hli, fun i => ⟨hA i, hN i⟩⟩
  · rintro ⟨hli, h⟩; exact ⟨⟨fun i => (h i).1, hli⟩, fun i => (h i).2⟩

/-! ## The statements -/

/-- The frozen successive minimum `λ_n` (span of short vectors of dimension `n`) is reader A's `λ_n` (`n` independent
short vectors), for every subgroup of `ℝ^n`. -/
theorem succMin_A {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Euclid.successiveMinimum L n = ReaderLat3A.lambdaLast {v | WithLp.toLp 2 v ∈ L} := by
  rw [Euclid.successiveMinimum, ReaderLat3A.lambdaLast, W3_succ_set]

theorem succMin_B {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Euclid.successiveMinimum L n = ReaderLat3B.lambdaN {v | WithLp.toLp 2 v ∈ L} :=
  succMin_A L

theorem sivp_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (γ : ℝ) (z : Fin n → RatVector n) :
    IsSIVP γ (latticeOf B) z ↔
      ReaderLat3A.IsSIVPSolution (ReaderLat3A.latticeOf B) γ (fun i j => (z i j : ℝ)) :=
  W3_sivp _ _ (W3_lat B) γ z

theorem sivp_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (γ : ℝ) (z : Fin n → RatVector n) :
    IsSIVP γ (latticeOf B) z ↔ ReaderLat3B.IsSIVPSol (ReaderLat3B.latticeSet B) γ (fun i j => (z i j : ℝ)) :=
  W3_sivp _ _ (W3_lat B) γ z

theorem kernel_A {k N q : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin N) (ZMod q)) (v : Fin N → ℝ) :
    WithLp.toLp 2 v ∈ kernelLattice A ↔ v ∈ ReaderLat3A.qaryPerp (colsOf A) := by
  rw [W3_ker_mem]
  simp only [ReaderLat3A.qaryPerp, Set.mem_setOf_eq]
  refine exists_congr fun z => and_congr_right fun _ => forall_congr' fun r => ?_
  have : ((∑ i, (((colsOf A i r : Fin q) : ℕ) : ℤ) * z i : ℤ) : ZMod q) = ∑ j, A r j * (z j : ZMod q) := by
    push_cast
    simp [colsOf]
  rw [← this, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

theorem kernel_B {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (v : Fin N → ℝ) :
    WithLp.toLp 2 v ∈ kernelLattice A ↔ v ∈ ReaderLat3B.qaryLattice A := by
  rw [W3_ker_mem]
  simp only [ReaderLat3B.qaryLattice, Set.mem_setOf_eq]
  refine exists_congr fun z => and_congr funext_iff ?_
  rw [funext_iff]
  simp [Matrix.mulVec, dotProduct]

/-- Theorem C: an integer solution of SIVP for `Λ^⊥(A)`, frozen (rational vectors) and as reader A states it. -/
theorem sivpKernel_A {k N q : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin N) (ZMod q)) (γ : ℝ) (z : Fin N → Fin N → ℤ) :
    IsSIVP γ (kernelLattice A) (fun i j => (z i j : ℚ)) ↔
      ReaderLat3A.IsSIVPSolution (ReaderLat3A.qaryPerp (colsOf A)) γ (fun i l => (z i l : ℝ)) := by
  have h := W3_sivp (kernelLattice A) _ (kernel_A A) γ (fun i j => (z i j : ℚ))
  simpa only [Rat.cast_intCast] using h

theorem sivpKernel_B {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (γ : ℝ) (z : Fin N → Fin N → ℤ) :
    IsSIVP γ (kernelLattice A) (fun i j => (z i j : ℚ)) ↔
      ReaderLat3B.IsSIVPSol (ReaderLat3B.qaryLattice A) γ (fun i j => ((z i j : ℤ) : ℝ)) := by
  have h := W3_sivp (kernelLattice A) _ (kernel_B A) γ (fun i j => (z i j : ℚ))
  simp only [Rat.cast_intCast] at h
  exact h

/-- The frozen solutions for `Λ^⊥(A)` are integer vectors, so the readers lose nothing by taking `z ∈ (ℤ^N)^N`. -/
theorem kernel_integral {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (γ : ℝ) (z : Fin N → RatVector N)
    (h : IsSIVP γ (kernelLattice A) z) : ∀ i j, (z i j).den = 1 := by
  intro i j
  have hm := h.1.1 i
  rw [W3_toSpace, W3_ker_mem] at hm
  obtain ⟨w, hw, -⟩ := hm
  have h2 : ((z i j : ℚ) : ℝ) = ((w j : ℚ) : ℝ) := by rw [Rat.cast_intCast]; exact congrFun hw j
  rw [Rat.cast_injective h2, Rat.den_intCast]

end Bridge3

#print axioms Bridge3.succMin_A
#print axioms Bridge3.succMin_B
#print axioms Bridge3.sivp_A
#print axioms Bridge3.sivp_B
#print axioms Bridge3.kernel_A
#print axioms Bridge3.kernel_B
#print axioms Bridge3.sivpKernel_A
#print axioms Bridge3.sivpKernel_B
#print axioms Bridge3.kernel_integral
