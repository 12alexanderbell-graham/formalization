import Readings.hypercone
import ComparatorChallenges.HyperbolicCones

/-!
# Closure of family `hyperbolic` (O123, scope 095) against `ComparatorChallenges/HyperbolicCones.lean`

The frozen theorem `OAI.Paper256.main_result` has six conjuncts about the explicit
`polynomial : MvPolynomial Coord ℝ`, `Coord = (SymIndex ⊕ SymIndex) ⊕ Fin 3`:
`finrank Ambient = 23`, homogeneous of degree 20, `totalDegree = 20`, `p(e) = 1`, every complex root
of `t ↦ p(te - x)` is real, and for every `N > 0` and every linear `L : Ambient → Sym N` the frozen
`cone` (all complex roots real and `≥ 0`) is not `{L ⪰ 0}`. Nothing about the degree-16 quotient
`q = p / det X` (Corollary 1.2) or the abstract's degree-16 polynomial.

## Bridges proved here
* `matrixValue_map`: the frozen formula `det((det X) Z - phi_y(adj X))` commutes with ring homs.
* `phiA_eq`, `phiB_eq`, `phiC_eq`: the readers' `Φ_y` equal the frozen `phi y` on symmetric input
  (readers A, C read the upper-right block from the left column, reader B reads the lower-left
  block from the top row, the frozen `phi` reads each from its own side: equal since `adj X` is
  symmetric, `Matrix.adjugate_transpose`).
* `pPoly_eq`: reader A's `pPoly = rename eA polynomial` (`eA = Equiv.sumAssoc`, the readers'
  `SymIdx ⊕ SymIdx ⊕ Fin 3` versus the frozen `(SymIndex ⊕ SymIndex) ⊕ Fin 3`).
  `pfun_eq`, `repP_unique`: reader B's `RepP P ↔ P = rename eA polynomial`.
  `pFun_eq`: reader C's `pFun v` is the frozen polynomial at the coordinates of `v`.
* `ofCoord`, `coordL`, `vsCoord`, `TA`, `TC`: linear coordinate identifications of the frozen
  `Ambient` with `Idx → ℝ` (readers A, B) and with reader C's `VS` (its own `SymM` submodule).
* `lineP_cone_iff`: under the frozen real-rootedness, the frozen `cone` (complex roots, `im = 0 ∧
  re ≥ 0`) equals "every real root `≥ 0`" (reader A), "every element of `roots` `≥ 0`" (reader B,
  `lineP_ne_zero`: the restricted polynomial is never `0`), and reader C's `HypCone` (`U` unique by
  `Polynomial.funext`).
* `not_psd_rep`: transfer of the last frozen conjunct along any linear model of `Ambient`
  (reader `L` with symmetric values ↦ frozen `L' : Ambient →ₗ Sym N`); `sumMap` turns reader A's
  `∑ xᵢ Aᵢ` into such an `L`.
* `splits_of_real_roots`: all complex roots real ⟹ `Polynomial.Splits` (reader B's hyperbolicity).
* `eval_smul_of_isHomogeneous`: homogeneous polynomial ⟹ `p(c x) = cⁿ p(x)` (reader C's notion).
* `isHomogeneous_of_mul_left`, `detX_homogeneous`, `quotient_props`, `quotient_hyperbolic`:
  if `p = det X · q` then `q` is homogeneous of degree 16, `q(e) = 1`, and `q` is hyperbolic
  (its restricted polynomials divide those of `p`). No frozen fact beyond Theorem 1.1 is used.

## Missing facts for Corollary 1.2 (no frozen statement), stated as named propositions
* `DetXDivides`: `∃ q, pPoly = detX * q` (det X divides p in the polynomial ring). Needs the Schur
  formula for `det Φ_y(S)` and Jacobi's complementary-minor identity for `adj X` (absent from Mathlib).
* `SameCone`: for such `q`, `Λ₊(q, e) = Λ₊(p, e)` (needs `x ∈ Λ₊(q,e) ⟹ X ⪰ 0`, the paper's argument).
The readings are proved modulo exactly these (`*_of` theorems). Note: reader B's `RepQ`-quantified
readings (`cor12_hyperbolic`, `cor12_value_at_e`, ...) are proved unconditionally where possible, but
they are vacuous unless `DetXDivides` holds (`repQ_iff`: `RepQ Q ↔ pPoly = detX * Q`).

## Links (reader theorem → status)
Reader A
* `reading_thm_1_1_homogeneous` → closed (`closure_A_homogeneous`; conjunct 2 + `pPoly_eq`).
* `reading_thm_1_1_hyperbolic` → closed (conjuncts 2, 4, 5).
* `reading_thm_1_1_value` → closed (conjunct 4).
* `reading_thm_1_1_not_spectrahedral`, `..._not_spectrahedral'` → closed (conjuncts 5, 6).
* `reading_cor_1_2` → open (c): proved modulo `DetXDivides` and `SameCone` (`closure_A_cor_1_2_of`).
  No frozen statement; the scope document (degree 20 only) does not mention the corollary: undisclosed.
* `reading_abstract` (degree 16, `Fin 23`) → open (c): follows from `reading_cor_1_2` by transport
  along `ReaderA.Idx ≃ Fin 23` (routine, not done in the time box); hence also modulo
  `DetXDivides`, `SameCone`. No frozen statement (frozen degree is 20): undisclosed.
Reader B
* `reading_dim_Amb` → closed directly (`decide`; the frozen `finrank Ambient = 23` is the same count).
* `reading_b_eq_quadratic` → closed directly (algebra; the Choi–Lam form is not in the frozen file
  and need not be: it does not enter `p`).
* `reading_p_is_polynomial`, `reading_thm11_homogeneous`, `reading_thm11_hyperbolic`,
  `reading_thm11_value_at_e`, `reading_thm11_not_spectrahedral` → closed.
* `reading_cor12_value_at_e` → closed (unconditional, via conjunct 4; vacuous without `DetXDivides`).
* `reading_cor12_hyperbolic` → closed (unconditional, via conjuncts 2, 4, 5 and
  `isHomogeneous_of_mul_left`; vacuous without `DetXDivides`).
* `reading_cor12_exists_homogeneous` → open (c), modulo `DetXDivides` (`..._of`).
* `reading_cor12_same_cone`, `reading_cor12_not_spectrahedral` → open (c), modulo `SameCone`.
* `reading_abstract` → open (c): as reader A's abstract (transport + `DetXDivides` + `SameCone`).
  No frozen statement: undisclosed.
Reader C
* `reading_thm1_1_homogeneous_deg20`, `reading_thm1_1_polynomial` (also in 23 coordinates,
  `closure_C_polynomial_in_23`), `reading_thm1_1_hyperbolic`, `reading_thm1_1_p_at_e`,
  `reading_thm1_1_not_spectrahedral`, `reading_thm1_1_not_spectrahedral_cone` → closed.
* `reading_cor1_2` → open (c): needs `DetXDivides`, `SameCone`, and the transport of the polynomial
  statements to reader C's function-level notions (as done for Theorem 1.1, not repeated in the
  time box). No frozen statement: undisclosed.
* `reading_abstract` → open (c): from `reading_cor1_2` with `closure_C_polynomial_in_23`-style
  coordinates. No frozen statement: undisclosed.

No gap (b) was found: every reading of Theorem 1.1 follows from the frozen theorem; no reader
definition is weaker or degenerate there (reader B's `RepP` is inhabited: `repP_rename`).
-/

namespace HyperbolicClosure

open OAI.Paper256
open scoped Matrix

section Naturality
variable {R S : Type*} [CommRing R] [CommRing S]

theorem qMatrix_map_apply (f : R →+* S) (y : Fin 3 → R) (i j : Fin 3) :
    f (qMatrix y i j) = qMatrix (fun k => f (y k)) i j := by
  unfold qMatrix; split_ifs <;> simp

theorem phi_map_apply (f : R →+* S) (y : Fin 3 → R) (M : Mat 4 R) (i j : Fin 4) :
    f (phi y M i j) = phi (fun k => f (y k)) (f.mapMatrix M) i j := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [phi, Matrix.trace, Matrix.mul_apply, map_sum, qMatrix_map_apply]

theorem matrixValue_map (f : R →+* S) (X Z : Mat 4 R) (y : Fin 3 → R) :
    f (matrixValue X Z y) =
      matrixValue (f.mapMatrix X) (f.mapMatrix Z) (fun k => f (y k)) := by
  unfold matrixValue
  rw [RingHom.map_det]
  congr 1
  have hadj : (Matrix.adjugate X).map f = (X.map f).adjugate := by
    simpa only [RingHom.mapMatrix_apply] using RingHom.map_adjugate f X
  ext i j
  simp [phi_map_apply, RingHom.map_det, hadj]

end Naturality

section Symm
variable {R : Type*}

theorem symmetricCoordinates_transpose (v : SymIndex → R) :
    (symmetricCoordinates v)ᵀ = symmetricCoordinates v := by
  ext i j
  simp only [Matrix.transpose_apply, symmetricCoordinates]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · have : i = j := le_antisymm h2 h1
    subst this; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_total i j) (by tauto)

theorem symmetricCoordinates_apply_le (v : SymIndex → R) (ij : SymIndex) :
    symmetricCoordinates v ij.1.1 ij.1.2 = v ij := by
  simp [symmetricCoordinates, ij.2]

theorem symmetricCoordinates_of_symm (M : Mat 4 R) (hM : Mᵀ = M) :
    symmetricCoordinates (fun ij => M ij.1.1 ij.1.2) = M := by
  ext i j
  simp only [symmetricCoordinates]
  split_ifs with h
  · rfl
  · exact congrFun (congrFun hM i) j

end Symm

section FinSum
private abbrev fse := finSumFinEquiv (m := 1) (n := 3)
theorem fse_l0 : fse (Sum.inl 0) = 0 := rfl
theorem fse_r0 : fse (Sum.inr 0) = 1 := rfl
theorem fse_r1 : fse (Sum.inr 1) = 2 := rfl
theorem fse_r2 : fse (Sum.inr 2) = 3 := rfl
theorem fse_s0 : fse.symm 0 = Sum.inl 0 := rfl
theorem fse_s1 : fse.symm 1 = Sum.inr 0 := rfl
theorem fse_s2 : fse.symm 2 = Sum.inr 1 := rfl
theorem fse_s3 : fse.symm 3 = Sum.inr 2 := rfl
theorem fc1 {α : Sort*} (a : α) (f : Fin 3 → α) : Fin.cases (motive := fun _ => α) a f (1 : Fin 4) = f 0 := rfl
theorem fc2 {α : Sort*} (a : α) (f : Fin 3 → α) : Fin.cases (motive := fun _ => α) a f (2 : Fin 4) = f 1 := rfl
theorem fc3 {α : Sort*} (a : α) (f : Fin 3 → α) : Fin.cases (motive := fun _ => α) a f (3 : Fin 4) = f 2 := rfl
theorem fc0 {α : Sort*} (a : α) (f : Fin 3 → α) : Fin.cases (motive := fun _ => α) a f (0 : Fin 4) = a := rfl
end FinSum

set_option maxHeartbeats 1000000 in
/-- Reader A's `Φ_y` agrees with the frozen `phi y` on symmetric input. -/
theorem phiA_eq {R : Type*} [CommRing R] (y : Fin 3 → R) (M : Mat 4 R) (hM : Mᵀ = M) :
    ReaderA.Phi y M = phi y M := by
  have hs : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hM i) j
  have h10 := hs 0 1; have h20 := hs 0 2; have h30 := hs 0 3
  have h21 := hs 1 2; have h31 := hs 1 3; have h32 := hs 2 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ReaderA.Phi, phi, ReaderA.Qmat, qMatrix, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      fse_l0, fse_r0, fse_r1, fse_r2, fse_s0, fse_s1, fse_s2, fse_s3, fc0, fc1, fc2, fc3,
      h10, h20, h30, h21, h31, h32] <;> ring


set_option maxHeartbeats 1000000 in
/-- Reader B's `Φ_y` agrees with the frozen `phi y` on symmetric input. -/
theorem phiB_eq (y : Fin 3 → ℝ) (M : Mat 4 ℝ) (hM : Mᵀ = M) :
    ReaderB.Phi y M = phi y M := by
  have hs : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hM i) j
  have h10 := hs 0 1; have h20 := hs 0 2; have h30 := hs 0 3
  have h21 := hs 1 2; have h31 := hs 1 3; have h32 := hs 2 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ReaderB.Phi, phi, ReaderB.Qm, qMatrix, Matrix.trace, Matrix.mul_apply,
      Matrix.vecMul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, fc0, fc1, fc2, fc3, h10, h20, h30, h21, h31, h32] <;> ring

set_option maxHeartbeats 1000000 in
/-- Reader C's `Φ_y` agrees with the frozen `phi y` on symmetric input. -/
theorem phiC_eq (y : Fin 3 → ℝ) (M : Mat 4 ℝ) (hM : Mᵀ = M) :
    ReaderC.Phi y M = phi y M := by
  have hs : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hM i) j
  have h10 := hs 0 1; have h20 := hs 0 2; have h30 := hs 0 3
  have h21 := hs 1 2; have h31 := hs 1 3; have h32 := hs 2 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ReaderC.Phi, phi, ReaderC.Qm, qMatrix, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three, fc0, fc1, fc2, fc3, h10, h20, h30, h21, h31, h32] <;> ring

/-! ### The frozen ambient space and its coordinates -/

theorem mem_selfAdjoint_iff {N : ℕ} (A : Mat N ℝ) : A ∈ selfAdjoint (Mat N ℝ) ↔ Aᵀ = A := by
  rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem sym_transpose {N : ℕ} (A : Sym N) : (A : Mat N ℝ)ᵀ = A :=
  (mem_selfAdjoint_iff _).1 A.2

/-- The symmetric matrix with given upper-triangular coordinates, as an element of `Sym 4`. -/
def symPt (v : SymIndex → ℝ) : Sym 4 :=
  ⟨symmetricCoordinates v, (mem_selfAdjoint_iff _).2 (symmetricCoordinates_transpose v)⟩

/-- The point of the frozen ambient space with given coordinates. -/
def ofCoord (c : Coord → ℝ) : Ambient :=
  ((symPt fun ij => c (Sum.inl (Sum.inl ij)), symPt fun ij => c (Sum.inl (Sum.inr ij))),
    fun k => c (Sum.inr k))

theorem coordinates_ofCoord (c : Coord → ℝ) : coordinates (ofCoord c) = c := by
  funext i
  rcases i with (ij | ij) | k
  · exact symmetricCoordinates_apply_le (fun ij => c (Sum.inl (Sum.inl ij))) ij
  · exact symmetricCoordinates_apply_le (fun ij => c (Sum.inl (Sum.inr ij))) ij
  · rfl

theorem ofCoord_coordinates (x : Ambient) : ofCoord (coordinates x) = x := by
  obtain ⟨⟨X, Z⟩, y⟩ := x
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · exact Subtype.ext (symmetricCoordinates_of_symm _ (sym_transpose X))
  · exact Subtype.ext (symmetricCoordinates_of_symm _ (sym_transpose Z))

/-- `coordinates` is linear. -/
def coordL : Ambient →ₗ[ℝ] (Coord → ℝ) where
  toFun := coordinates
  map_add' x y := by
    funext i; rcases i with (ij | ij) | k <;> rfl
  map_smul' c x := by
    funext i; rcases i with (ij | ij) | k <;> rfl

theorem coordL_apply (x : Ambient) : coordL x = coordinates x := rfl

theorem mapMatrix_symmetricCoordinates {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : SymIndex → R) :
    f.mapMatrix (symmetricCoordinates v) = symmetricCoordinates fun ij => f (v ij) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, symmetricCoordinates]
  split_ifs <;> rfl

theorem eval_polynomial (c : Coord → ℝ) :
    MvPolynomial.eval c polynomial =
      matrixValue (symmetricCoordinates fun ij => c (Sum.inl (Sum.inl ij)))
        (symmetricCoordinates fun ij => c (Sum.inl (Sum.inr ij))) (fun k => c (Sum.inr k)) := by
  unfold polynomial
  rw [matrixValue_map, mapMatrix_symmetricCoordinates, mapMatrix_symmetricCoordinates]
  simp

theorem eval_polynomial_coordinates (x : Ambient) :
    MvPolynomial.eval (coordinates x) polynomial = matrixValue x.1.1 x.1.2 x.2 := by
  rw [eval_polynomial]
  obtain ⟨⟨X, Z⟩, y⟩ := x
  simp only [coordinates, Sum.elim_inl, Sum.elim_inr]
  rw [symmetricCoordinates_of_symm _ (sym_transpose X),
    symmetricCoordinates_of_symm _ (sym_transpose Z)]

/-! ### Restrictions to lines, and the frozen cone -/

/-- `linePolynomial` as a function of the coordinates. -/
noncomputable def lineP (c : Coord → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (coordinates basePoint i) * Polynomial.X - Polynomial.C (c i))
    polynomial

theorem linePolynomial_eq (x : Ambient) : linePolynomial x = lineP (coordinates x) := rfl

theorem lineP_real (c : Coord → ℝ) (z : ℂ) (hz : Polynomial.aeval z (lineP c) = 0) :
    z.im = 0 :=
  main_result.2.2.2.2.1 (ofCoord c) z (by rw [linePolynomial_eq, coordinates_ofCoord]; exact hz)

theorem lineP_ne_zero (c : Coord → ℝ) : lineP c ≠ 0 := by
  intro h
  have := lineP_real c Complex.I (by rw [h, map_zero])
  simp at this

theorem lineP_cone_iff (c : Coord → ℝ) :
    (∀ t : ℂ, Polynomial.aeval t (lineP c) = 0 → t.im = 0 ∧ 0 ≤ t.re) ↔
      ∀ t : ℝ, (lineP c).eval t = 0 → 0 ≤ t := by
  constructor
  · intro h t ht
    have := (h (algebraMap ℝ ℂ t)
      (by rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ht, map_zero])).2
    simpa using this
  · intro h t ht
    have him := lineP_real c t ht
    refine ⟨him, h t.re ?_⟩
    have ht' : t = algebraMap ℝ ℂ t.re := Complex.ext (by simp) (by simp [him])
    rw [ht', Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at ht
    exact (algebraMap ℝ ℂ).injective (by rw [ht, map_zero])

theorem mem_cone_iff (x : Ambient) :
    x ∈ cone ↔ ∀ t : ℝ, (lineP (coordinates x)).eval t = 0 → 0 ≤ t :=
  lineP_cone_iff (coordinates x)

theorem lineP_eval (c : Coord → ℝ) (t : ℝ) :
    (lineP c).eval t =
      MvPolynomial.eval (fun i => t * coordinates basePoint i - c i) polynomial := by
  unfold lineP
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext; simp
  rw [h]
  simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
  congr 1
  funext i
  simp only [Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- The non-spectrahedrality transfer: a linear model `T` of the frozen ambient space carrying
the frozen cone to `K` gives `K ≠ {L ⪰ 0}` for every symmetric-valued linear `L`. -/
theorem not_psd_rep {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Ambient →ₗ[ℝ] V)
    (K : Set V) (hK : ∀ x : Ambient, T x ∈ K ↔ x ∈ cone)
    (N : ℕ) (hN : 1 ≤ N) (L : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : ∀ v, (L v).IsSymm) :
    K ≠ {v | (L v).PosSemidef} := by
  intro hEq
  let L' : Ambient →ₗ[ℝ] Sym N :=
    { toFun := fun x => ⟨L (T x), (mem_selfAdjoint_iff _).2 (hL _)⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp [selfAdjoint.val_smul]) }
  apply main_result.2.2.2.2.2 N hN L'
  ext x
  rw [← hK x, hEq]
  rfl

/-- `x ↦ ∑ xᵢ Aᵢ` as a linear map. -/
def sumMap {σ : Type*} [Fintype σ] {N : ℕ} (A : σ → Matrix (Fin N) (Fin N) ℝ) :
    (σ → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ where
  toFun x := ∑ i, x i • A i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem sumMap_symm {σ : Type*} [Fintype σ] {N : ℕ} (A : σ → Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ i, (A i).IsSymm) (x : σ → ℝ) : (sumMap A x).IsSymm := by
  show (∑ i, x i • A i)ᵀ = ∑ i, x i • A i
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_smul, (hA i).eq]

/-! ### Reader A -/

/-- The reassociation of the 23 coordinates. -/
abbrev eA : Coord ≃ ReaderA.Idx := Equiv.sumAssoc SymIndex SymIndex (Fin 3)

theorem pPoly_eq : ReaderA.pPoly = MvPolynomial.rename eA polynomial := by
  have hX : (ReaderA.Xvar)ᵀ = ReaderA.Xvar :=
    symmetricCoordinates_transpose (R := MvPolynomial ReaderA.Idx ℝ)
      (fun ij => MvPolynomial.X (Sum.inl ij))
  have h1 : ReaderA.pPoly = matrixValue ReaderA.Xvar ReaderA.Zvar ReaderA.yvar := by
    unfold ReaderA.pPoly matrixValue
    rw [phiA_eq _ _ (by rw [Matrix.adjugate_transpose, hX])]
  rw [h1]
  have h2 := matrixValue_map (MvPolynomial.rename (R := ℝ) eA).toRingHom
    (symmetricCoordinates fun ij => MvPolynomial.X (Sum.inl (Sum.inl ij)))
    (symmetricCoordinates fun ij => MvPolynomial.X (Sum.inl (Sum.inr ij)))
    (fun i => MvPolynomial.X (Sum.inr i))
  rw [mapMatrix_symmetricCoordinates, mapMatrix_symmetricCoordinates] at h2
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at h2
  exact h2.symm

theorem ePt_comp (i : Coord) : ReaderA.ePt (eA i) = coordinates basePoint i := by
  rcases i with (ij | ij) | k <;> simp [ReaderA.ePt, ReaderA.toPoint, coordinates, basePoint]

theorem restrictA (v : ReaderA.Idx → ℝ) :
    ReaderA.restrictLine ReaderA.pPoly ReaderA.ePt v = lineP (v ∘ eA) := by
  rw [ReaderA.restrictLine, pPoly_eq, MvPolynomial.aeval_rename, MvPolynomial.aeval_def,
    Polynomial.algebraMap_eq]
  unfold lineP
  congr 1
  funext i
  simp [ePt_comp]

theorem closure_A_homogeneous : type_of% @ReaderA.reading_thm_1_1_homogeneous := by
  rw [pPoly_eq]; exact main_result.2.1.rename_isHomogeneous

theorem closure_A_value : type_of% @ReaderA.reading_thm_1_1_value := by
  rw [pPoly_eq, MvPolynomial.eval_rename]
  have h : ReaderA.ePt ∘ eA = coordinates basePoint := funext ePt_comp
  rw [h]; exact main_result.2.2.2.1

theorem closure_A_hyperbolic : type_of% @ReaderA.reading_thm_1_1_hyperbolic :=
  ⟨20, by norm_num, closure_A_homogeneous, by rw [closure_A_value]; exact one_ne_zero,
    fun x z hz => lineP_real _ z (by rwa [restrictA] at hz)⟩

/-- Reader A's coordinates of a frozen point. -/
def TA : Ambient →ₗ[ℝ] (ReaderA.Idx → ℝ) := LinearMap.funLeft ℝ ℝ eA.symm ∘ₗ coordL

theorem TA_comp (x : Ambient) : TA x ∘ eA = coordinates x := by
  funext i; simp [TA, LinearMap.funLeft_apply, coordL_apply]

theorem mem_Kcone_iff (x : Ambient) : TA x ∈ ReaderA.Kcone ↔ x ∈ cone := by
  rw [mem_cone_iff]
  show (∀ t : ℝ, _ = 0 → 0 ≤ t) ↔ _
  rw [restrictA, TA_comp]

theorem closure_A_not_spectrahedral : type_of% @ReaderA.reading_thm_1_1_not_spectrahedral :=
  fun N hN L hL => not_psd_rep TA ReaderA.Kcone mem_Kcone_iff N hN L hL

theorem closure_A_not_spectrahedral' : type_of% @ReaderA.reading_thm_1_1_not_spectrahedral' := by
  rintro ⟨N, hN, A, hA, hK⟩
  exact closure_A_not_spectrahedral N hN (sumMap A) (sumMap_symm A hA) hK

/-! ### Reader B -/

theorem closure_B_dim : type_of% @ReaderB.reading_dim_Amb := by decide

theorem closure_B_b_eq_quadratic : type_of% @ReaderB.reading_b_eq_quadratic := by
  intro z y
  simp only [ReaderB.bform, ReaderB.Qm, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_filter, Fin.sum_univ_three]
  simp
  ring

theorem eAmb_eq : ReaderB.eAmb = ReaderA.ePt := by
  funext i
  rcases i with ij | ij | k
  · simp only [ReaderB.eAmb, ReaderA.ePt, ReaderA.toPoint, Matrix.one_apply]
    all_goals (split_ifs <;> simp_all [Subtype.ext_iff])
  · simp only [ReaderB.eAmb, ReaderA.ePt, ReaderA.toPoint, Matrix.one_apply]
    all_goals (split_ifs <;> simp_all [Subtype.ext_iff])
  · rfl

theorem pfun_eq (v : ReaderB.Amb → ℝ) :
    ReaderB.pfun v = MvPolynomial.eval v (MvPolynomial.rename eA polynomial) := by
  rw [MvPolynomial.eval_rename, eval_polynomial]
  have hX : (ReaderB.Xof v)ᵀ = ReaderB.Xof v :=
    symmetricCoordinates_transpose (fun q => v (Sum.inl q))
  unfold ReaderB.pfun
  rw [phiB_eq _ _ (by rw [Matrix.adjugate_transpose, hX])]
  rfl

theorem repP_rename : ReaderB.RepP (MvPolynomial.rename eA polynomial) :=
  fun v => (pfun_eq v).symm

theorem repP_unique (P : MvPolynomial ReaderB.Amb ℝ) (hP : ReaderB.RepP P) :
    P = MvPolynomial.rename eA polynomial :=
  MvPolynomial.funext fun v => by rw [hP v, pfun_eq]

theorem closure_B_p_is_polynomial : type_of% @ReaderB.reading_p_is_polynomial :=
  ⟨_, repP_rename⟩

theorem closure_B_homogeneous : type_of% @ReaderB.reading_thm11_homogeneous :=
  ⟨_, repP_rename, main_result.2.1.rename_isHomogeneous⟩

theorem closure_B_value_at_e : type_of% @ReaderB.reading_thm11_value_at_e := by
  rw [pfun_eq, eAmb_eq, ← pPoly_eq]; exact closure_A_value

/-- All complex roots real implies `Splits` over `ℝ`. -/
theorem splits_of_real_roots (f : Polynomial ℝ)
    (h : ∀ z : ℂ, Polynomial.aeval z f = 0 → z.im = 0) : f.Splits := by
  refine Polynomial.Splits.of_splits_map_of_injective (algebraMap ℝ ℂ).injective
    (IsAlgClosed.splits _) fun a ha => ?_
  have ha' : Polynomial.aeval a f = 0 := by
    rw [Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def] at ha
    exact ha.2
  exact ⟨a.re, Complex.ext (by simp) (by simp [h a ha'])⟩

theorem rootPoly_eq (x : ReaderB.Amb → ℝ) :
    ReaderB.rootPoly (MvPolynomial.rename eA polynomial) ReaderB.eAmb x = lineP (x ∘ eA) := by
  rw [eAmb_eq, ← pPoly_eq]; exact restrictA x

theorem closure_B_hyperbolic : type_of% @ReaderB.reading_thm11_hyperbolic := by
  intro P hP
  rw [repP_unique P hP]
  refine ⟨by norm_num, main_result.2.1.rename_isHomogeneous, ?_, fun x => ?_⟩
  · rw [eAmb_eq, ← pPoly_eq, closure_A_value]; exact one_ne_zero
  · rw [rootPoly_eq]; exact splits_of_real_roots _ (lineP_real _)

theorem mem_closedCone_iff (x : Ambient) :
    TA x ∈ ReaderB.closedCone (MvPolynomial.rename eA polynomial) ReaderB.eAmb ↔ x ∈ cone := by
  rw [mem_cone_iff, ← TA_comp]
  show (∀ t ∈ (ReaderB.rootPoly _ _ (TA x)).roots, 0 ≤ t) ↔ _
  rw [rootPoly_eq]
  simp only [Polynomial.mem_roots (lineP_ne_zero _), Polynomial.IsRoot.def]

theorem closure_B_not_spectrahedral : type_of% @ReaderB.reading_thm11_not_spectrahedral := by
  intro P hP N hN L hL
  rw [repP_unique P hP]
  exact not_psd_rep TA _ mem_closedCone_iff N hN L hL

/-! ### Reader C -/

theorem symM_iff (A : Mat 4 ℝ) : A ∈ ReaderC.SymM 4 ↔ Aᵀ = A := Iff.rfl

/-- Frozen point → reader C's point. -/
def TC : Ambient →ₗ[ℝ] ReaderC.VS where
  toFun x := (⟨x.1.1, sym_transpose x.1.1⟩, ⟨x.1.2, sym_transpose x.1.2⟩, x.2)
  map_add' x y := rfl
  map_smul' c x := rfl

/-- Reader C's point → frozen point. -/
def SC (v : ReaderC.VS) : Ambient :=
  ((⟨v.1, (mem_selfAdjoint_iff _).2 v.1.2⟩, ⟨v.2.1, (mem_selfAdjoint_iff _).2 v.2.1.2⟩), v.2.2)

theorem SC_TC (x : Ambient) : SC (TC x) = x := rfl
theorem TC_SC (v : ReaderC.VS) : TC (SC v) = v := rfl

theorem pFun_eq (v : ReaderC.VS) :
    ReaderC.pFun v = MvPolynomial.eval (coordinates (SC v)) polynomial := by
  rw [eval_polynomial_coordinates]
  unfold ReaderC.pFun
  rw [phiC_eq _ _ (by rw [Matrix.adjugate_transpose, v.1.2])]
  rfl

theorem closure_C_p_at_e : type_of% @ReaderC.reading_thm1_1_p_at_e := by
  rw [pFun_eq]; exact main_result.2.2.2.1

theorem SC_smul (c : ℝ) (v : ReaderC.VS) : SC (c • v) = c • SC v := rfl
theorem SC_sub (v w : ReaderC.VS) : SC (v - w) = SC v - SC w := rfl

theorem eval_smul_of_isHomogeneous {σ : Type*} {φ : MvPolynomial σ ℝ} {n : ℕ}
    (h : φ.IsHomogeneous n) (c : ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (c • x) φ = c ^ n * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [h.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem closure_C_homogeneous : type_of% @ReaderC.reading_thm1_1_homogeneous_deg20 := by
  intro c v
  rw [pFun_eq, pFun_eq, SC_smul, ← coordL_apply, map_smul, coordL_apply]
  exact eval_smul_of_isHomogeneous main_result.2.1 c _

/-- `VS` has the frozen coordinates. -/
def vsCoord : ReaderC.VS ≃ₗ[ℝ] (Coord → ℝ) where
  toFun v := coordinates (SC v)
  invFun c := TC (ofCoord c)
  map_add' v w := coordL.map_add (SC v) (SC w)
  map_smul' c v := coordL.map_smul c (SC v)
  left_inv v := by
    show TC (ofCoord (coordinates (SC v))) = v
    rw [ofCoord_coordinates, TC_SC]
  right_inv c := by
    show coordinates (SC (TC (ofCoord c))) = c
    rw [SC_TC, coordinates_ofCoord]

theorem card_coord : Fintype.card Coord = 23 := by decide

/-- An enumeration of the frozen coordinates. -/
noncomputable def eF : Coord ≃ Fin 23 := Fintype.equivFinOfCardEq card_coord

theorem closure_C_polynomial_in_23 : ReaderC.IsPolynomialFunctionIn 23 ReaderC.pFun := by
  refine ⟨vsCoord.trans (LinearEquiv.funCongrLeft ℝ ℝ eF.symm),
    MvPolynomial.rename eF polynomial, fun v => ?_⟩
  rw [MvPolynomial.eval_rename, pFun_eq]
  refine congrArg (fun f => MvPolynomial.eval f polynomial) (funext fun i => ?_)
  show coordinates (SC v) i = coordinates (SC v) (eF.symm (eF i))
  rw [Equiv.symm_apply_apply]

theorem closure_C_polynomial : type_of% @ReaderC.reading_thm1_1_polynomial :=
  ⟨23, closure_C_polynomial_in_23⟩

theorem pFun_line (v : ReaderC.VS) (t : ℝ) :
    (lineP (coordinates (SC v))).eval t = ReaderC.pFun (t • ReaderC.eVec - v) := by
  rw [lineP_eval, pFun_eq, SC_sub, SC_smul]
  refine congrArg (fun f => MvPolynomial.eval f polynomial) (funext fun i => ?_)
  show _ = coordL (t • SC ReaderC.eVec - SC v) i
  rw [map_sub, map_smul]
  rfl

theorem closure_C_hyperbolic : type_of% @ReaderC.reading_thm1_1_hyperbolic := by
  refine ⟨by norm_num, closure_C_homogeneous, closure_C_polynomial,
    by rw [closure_C_p_at_e]; exact one_ne_zero, fun v => ?_⟩
  refine ⟨lineP (coordinates (SC v)), pFun_line v, fun z hz => lineP_real (coordinates (SC v)) z ?_⟩
  rwa [Polynomial.eval_map, ← Polynomial.aeval_def] at hz

theorem mem_HypCone_iff (v : ReaderC.VS) :
    v ∈ ReaderC.HypCone ReaderC.pFun ReaderC.eVec ↔ SC v ∈ cone := by
  rw [mem_cone_iff, ← lineP_cone_iff]
  constructor
  · rintro ⟨U, hU, hroots⟩ z hz
    have hUe : U = lineP (coordinates (SC v)) :=
      Polynomial.funext fun t => by rw [hU t, pFun_line]
    subst hUe
    refine ⟨lineP_real _ z hz, hroots z ?_⟩
    rwa [Polynomial.eval_map, ← Polynomial.aeval_def]
  · intro h
    refine ⟨lineP (coordinates (SC v)), pFun_line v, fun z hz => (h z ?_).2⟩
    rwa [Polynomial.eval_map, ← Polynomial.aeval_def] at hz

theorem closure_C_not_spectrahedral : type_of% @ReaderC.reading_thm1_1_not_spectrahedral :=
  fun N hN L hL => not_psd_rep TC _ (fun x => by rw [mem_HypCone_iff, SC_TC]) N hN L hL

theorem closure_C_not_spectrahedral_cone :
    type_of% @ReaderC.reading_thm1_1_not_spectrahedral_cone := by
  rintro ⟨N, hN, L, hL, hK⟩
  exact closure_C_not_spectrahedral N hN L hL hK

/-! ### Corollary 1.2: algebra available without the missing facts -/

/-- A factor of a homogeneous polynomial by a nonzero homogeneous polynomial is homogeneous. -/
theorem isHomogeneous_of_mul_left {σ : Type*} {φ ψ : MvPolynomial σ ℝ} {m n : ℕ}
    (hφ : φ.IsHomogeneous m) (hφ0 : φ ≠ 0) (h : (φ * ψ).IsHomogeneous (m + n)) :
    ψ.IsHomogeneous n := by
  classical
  have key : ∀ k, k ≠ n → MvPolynomial.homogeneousComponent k ψ = 0 := by
    intro k hk
    have h1 : MvPolynomial.homogeneousComponent (m + k) (φ * ψ) = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 h), if_neg (by omega)]
    have h2 : MvPolynomial.homogeneousComponent (m + k) (φ * ψ) =
        φ * MvPolynomial.homogeneousComponent k ψ := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent ψ, Finset.mul_sum, map_sum]
      have : ∀ i, MvPolynomial.homogeneousComponent (m + k)
          (φ * MvPolynomial.homogeneousComponent i ψ) =
            if k = i then φ * MvPolynomial.homogeneousComponent i ψ else 0 := by
        intro i
        rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2
          (hφ.mul (MvPolynomial.homogeneousComponent_isHomogeneous i ψ)))]
        by_cases hki : k = i
        · subst hki; simp
        · rw [if_neg (by omega), if_neg hki]
      simp only [this, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hk'
      · rfl
      · have h0 : MvPolynomial.homogeneousComponent k ψ = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)
        rw [h0, mul_zero]
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left hφ0
  rw [← MvPolynomial.sum_homogeneousComponent ψ]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  by_cases hi : i = n
  · subst hi; exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
  · rw [key i hi]; exact MvPolynomial.isHomogeneous_zero _ _ _

theorem detX_homogeneous : ReaderA.detX.IsHomogeneous 4 := by
  unfold ReaderA.detX
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ => ?_
  have h1 : (((Equiv.Perm.sign s : ℤ) : MvPolynomial ReaderA.Idx ℝ)).IsHomogeneous 0 := by
    rw [← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial ReaderA.Idx ℝ)]
    exact MvPolynomial.isHomogeneous_C _ _
  have h2 : (∏ i, ReaderA.Xvar (s i) i).IsHomogeneous 4 := by
    have := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => ReaderA.Xvar (s i) i)
      (fun _ => 1) (fun i _ => by
        simp only [ReaderA.Xvar, ReaderA.symOf, Matrix.of_apply]
        split_ifs <;> exact MvPolynomial.isHomogeneous_X _ _)
    simpa using this
  simpa using h1.mul h2

theorem eval_detX (v : ReaderA.Idx → ℝ) :
    MvPolynomial.eval v ReaderA.detX = (ReaderB.Xof v).det := by
  unfold ReaderA.detX
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ReaderA.Xvar, ReaderA.symOf, ReaderB.Xof,
    ReaderB.symMat, Matrix.of_apply]
  split_ifs <;> simp

theorem Xof_ePt : ReaderB.Xof ReaderA.ePt = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem eval_detX_ePt : MvPolynomial.eval ReaderA.ePt ReaderA.detX = 1 := by
  rw [eval_detX, Xof_ePt, Matrix.det_one]

theorem detX_ne_zero : ReaderA.detX ≠ 0 := by
  intro h; have := eval_detX_ePt; rw [h, map_zero] at this; exact zero_ne_one this

/-- A degree-16 factor `q` with `p = det X · q` (the content of Cor. 1.2 that does not need the
cone): homogeneous of degree 16, hyperbolic, `q(e) = 1`. -/
theorem quotient_props (q : MvPolynomial ReaderA.Idx ℝ) (hq : ReaderA.pPoly = ReaderA.detX * q) :
    q.IsHomogeneous 16 ∧ MvPolynomial.eval ReaderA.ePt q = 1 ∧
      ∀ x : ReaderA.Idx → ℝ, ReaderA.restrictLine q ReaderA.ePt x ∣
        ReaderA.restrictLine ReaderA.pPoly ReaderA.ePt x := by
  refine ⟨isHomogeneous_of_mul_left detX_homogeneous detX_ne_zero
    (by rw [← hq]; exact closure_A_homogeneous), ?_, fun x => ?_⟩
  · have := closure_A_value
    rw [hq, map_mul, eval_detX_ePt, one_mul] at this
    exact this
  · rw [hq]; unfold ReaderA.restrictLine; rw [map_mul]; exact dvd_mul_left _ _

theorem quotient_hyperbolic (q : MvPolynomial ReaderA.Idx ℝ)
    (hq : ReaderA.pPoly = ReaderA.detX * q) (x : ReaderA.Idx → ℝ) (z : ℂ)
    (hz : Polynomial.aeval z (ReaderA.restrictLine q ReaderA.ePt x) = 0) : z.im = 0 := by
  obtain ⟨r, hr⟩ := (quotient_props q hq).2.2 x
  apply lineP_real (x ∘ eA) z
  rw [← restrictA, hr, map_mul, hz, zero_mul]

theorem repQ_iff (Q : MvPolynomial ReaderB.Amb ℝ) :
    ReaderB.RepQ Q ↔ ReaderA.pPoly = ReaderA.detX * Q := by
  constructor
  · intro hQ
    refine MvPolynomial.funext fun v => ?_
    rw [map_mul, eval_detX, mul_comm, hQ v, pfun_eq, pPoly_eq]
  · intro hq v
    rw [← eval_detX, mul_comm, ← map_mul, ← hq, pPoly_eq, ← pfun_eq]

theorem closure_B_cor12_value_at_e : type_of% @ReaderB.reading_cor12_value_at_e := by
  intro Q hQ
  have := hQ ReaderB.eAmb
  rw [closure_B_value_at_e, eAmb_eq, Xof_ePt, Matrix.det_one, mul_one] at this
  rw [eAmb_eq]; exact this

theorem closure_B_cor12_hyperbolic : type_of% @ReaderB.reading_cor12_hyperbolic := by
  intro Q hQ
  have hq := (repQ_iff Q).1 hQ
  obtain ⟨hhom, hval, hdvd⟩ := quotient_props Q hq
  refine ⟨by norm_num, hhom, by rw [eAmb_eq, hval]; exact one_ne_zero, fun x => ?_⟩
  rw [eAmb_eq]
  have hP : (ReaderA.restrictLine ReaderA.pPoly ReaderA.ePt x).Splits := by
    rw [restrictA]; exact splits_of_real_roots _ (lineP_real _)
  exact hP.of_dvd (by rw [restrictA]; exact lineP_ne_zero _) (hdvd x)

theorem closedCone_eq_hypCone (f : MvPolynomial ReaderA.Idx ℝ)
    (hf : ∀ x, ReaderA.restrictLine f ReaderA.ePt x ≠ 0) :
    ReaderB.closedCone f ReaderB.eAmb = ReaderA.hypCone f ReaderA.ePt := by
  ext x
  rw [eAmb_eq]
  show (∀ t ∈ (ReaderA.restrictLine f ReaderA.ePt x).roots, 0 ≤ t) ↔ _
  simp only [Polynomial.mem_roots (hf x), Polynomial.IsRoot.def]
  rfl

theorem restrict_quotient_ne_zero (q : MvPolynomial ReaderA.Idx ℝ)
    (hq : ReaderA.pPoly = ReaderA.detX * q) (x : ReaderA.Idx → ℝ) :
    ReaderA.restrictLine q ReaderA.ePt x ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := (quotient_props q hq).2.2 x
  rw [h, zero_mul, restrictA] at hr
  exact lineP_ne_zero _ hr

/-! ### Corollary 1.2: the missing facts, as named propositions -/

/-- Missing fact 1 (divisibility): `det X` divides `p = det((det X) Z - Φ_y(adj X))` in the
polynomial ring. Mathematically: `det Φ_y(S) = S₀₀² det Q(y) (S₀₀ tr(Q T) - rᵀ Q r)` (Schur), and for
`S = adj X` the `2 × 2` minors `S₀₀ Sᵢⱼ - S₀ᵢ S₀ⱼ` equal `det X` times complementary minors of `X`
(Jacobi's complementary-minor identity, absent from Mathlib). No frozen statement covers it. -/
def DetXDivides : Prop := ∃ q : MvPolynomial ReaderA.Idx ℝ, ReaderA.pPoly = ReaderA.detX * q

/-- Missing fact 2 (same cone): for the quotient `q = p / det X`, `Λ₊(q, e) = Λ₊(p, e)`. One
inclusion is the statement that `x ∈ Λ₊(q, e)` forces `X ⪰ 0` (the roots of `t ↦ det(t I - X)` are
then `≥ 0`); this is the paper's argument, not formalized and not covered by a frozen statement. -/
def SameCone : Prop :=
  ∀ q : MvPolynomial ReaderA.Idx ℝ, ReaderA.pPoly = ReaderA.detX * q →
    ReaderA.hypCone q ReaderA.ePt = ReaderA.Kcone

theorem closure_A_cor_1_2_of (hdiv : DetXDivides) (hcone : SameCone) :
    type_of% @ReaderA.reading_cor_1_2 := by
  obtain ⟨q, hq⟩ := hdiv
  obtain ⟨hhom, hval, -⟩ := quotient_props q hq
  refine ⟨q, fun x hx => ?_, hhom, ⟨16, by norm_num, hhom, by rw [hval]; exact one_ne_zero,
    quotient_hyperbolic q hq⟩, hval, hcone q hq, ?_⟩
  · rw [hq, map_mul]; field_simp
  · rw [hcone q hq]; exact closure_A_not_spectrahedral'

theorem closure_B_cor12_exists_homogeneous_of (hdiv : DetXDivides) :
    type_of% @ReaderB.reading_cor12_exists_homogeneous := by
  obtain ⟨q, hq⟩ := hdiv
  exact ⟨q, (repQ_iff q).2 hq, (quotient_props q hq).1⟩

theorem closure_B_cor12_same_cone_of (hcone : SameCone) :
    type_of% @ReaderB.reading_cor12_same_cone := by
  intro P Q hP hQ
  have hq := (repQ_iff Q).1 hQ
  rw [repP_unique P hP, closedCone_eq_hypCone Q (restrict_quotient_ne_zero Q hq), hcone Q hq,
    ← pPoly_eq, closedCone_eq_hypCone _ (fun x => by rw [restrictA]; exact lineP_ne_zero _)]
  rfl

theorem closure_B_cor12_not_spectrahedral_of (hcone : SameCone) :
    type_of% @ReaderB.reading_cor12_not_spectrahedral := by
  intro Q hQ
  rw [closure_B_cor12_same_cone_of hcone _ Q repP_rename hQ]
  exact closure_B_not_spectrahedral _ repP_rename

end HyperbolicClosure

#print axioms HyperbolicClosure.closure_A_homogeneous
#print axioms HyperbolicClosure.closure_A_value
#print axioms HyperbolicClosure.closure_A_hyperbolic
#print axioms HyperbolicClosure.closure_A_not_spectrahedral
#print axioms HyperbolicClosure.closure_A_not_spectrahedral'
#print axioms HyperbolicClosure.closure_B_dim
#print axioms HyperbolicClosure.closure_B_b_eq_quadratic
#print axioms HyperbolicClosure.closure_B_p_is_polynomial
#print axioms HyperbolicClosure.closure_B_homogeneous
#print axioms HyperbolicClosure.closure_B_value_at_e
#print axioms HyperbolicClosure.closure_B_hyperbolic
#print axioms HyperbolicClosure.closure_B_not_spectrahedral
#print axioms HyperbolicClosure.closure_C_p_at_e
#print axioms HyperbolicClosure.closure_C_homogeneous
#print axioms HyperbolicClosure.closure_C_polynomial_in_23
#print axioms HyperbolicClosure.closure_C_polynomial
#print axioms HyperbolicClosure.closure_C_hyperbolic
#print axioms HyperbolicClosure.closure_C_not_spectrahedral
#print axioms HyperbolicClosure.closure_C_not_spectrahedral_cone
#print axioms HyperbolicClosure.closure_B_cor12_value_at_e
#print axioms HyperbolicClosure.closure_B_cor12_hyperbolic
#print axioms HyperbolicClosure.closure_A_cor_1_2_of
#print axioms HyperbolicClosure.closure_B_cor12_exists_homogeneous_of
#print axioms HyperbolicClosure.closure_B_cor12_same_cone_of
#print axioms HyperbolicClosure.closure_B_cor12_not_spectrahedral_of
