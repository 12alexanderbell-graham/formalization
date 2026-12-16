import Mathlib
import Readings.hypercone

namespace TargetO.HyperconeDiv
open Matrix

section Generic
variable {R : Type*} [CommRing R]

theorem det4 (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3
          + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3
          + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3
          + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2
          + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three, submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-- The `Φ` construction with a free matrix `Q`. -/
def PhiQ (Q : Matrix (Fin 3) (Fin 3) R) (M : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R :=
  let M' : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) R :=
    Matrix.reindex (finSumFinEquiv (m := 1) (n := 3)).symm
      (finSumFinEquiv (m := 1) (n := 3)).symm M
  let a : R := M'.toBlocks₁₁ 0 0
  let r : Matrix (Fin 3) (Fin 1) R := M'.toBlocks₂₁
  let T : Matrix (Fin 3) (Fin 3) R := M'.toBlocks₂₂
  Matrix.reindex (finSumFinEquiv (m := 1) (n := 3)) (finSumFinEquiv (m := 1) (n := 3))
    (Matrix.fromBlocks (Matrix.of fun _ _ => Matrix.trace (Q * T)) (-(rᵀ * Q)) (-(Q * r))
      (a • Q))

theorem Phi_eq_PhiQ (y : Fin 3 → R) (M : Matrix (Fin 4) (Fin 4) R) :
    ReaderA.Phi y M = PhiQ (ReaderA.Qmat y) M := rfl

theorem PhiQ_eq (Q : Matrix (Fin 3) (Fin 3) R) (M : Matrix (Fin 4) (Fin 4) R) :
    PhiQ Q M = !![
      Q 0 0 * M 1 1 + Q 0 1 * M 2 1 + Q 0 2 * M 3 1 + Q 1 0 * M 1 2 + Q 1 1 * M 2 2
        + Q 1 2 * M 3 2 + Q 2 0 * M 1 3 + Q 2 1 * M 2 3 + Q 2 2 * M 3 3,
      -(M 1 0 * Q 0 0 + M 2 0 * Q 1 0 + M 3 0 * Q 2 0),
      -(M 1 0 * Q 0 1 + M 2 0 * Q 1 1 + M 3 0 * Q 2 1),
      -(M 1 0 * Q 0 2 + M 2 0 * Q 1 2 + M 3 0 * Q 2 2);
      -(Q 0 0 * M 1 0 + Q 0 1 * M 2 0 + Q 0 2 * M 3 0), M 0 0 * Q 0 0, M 0 0 * Q 0 1, M 0 0 * Q 0 2;
      -(Q 1 0 * M 1 0 + Q 1 1 * M 2 0 + Q 1 2 * M 3 0), M 0 0 * Q 1 0, M 0 0 * Q 1 1, M 0 0 * Q 1 2;
      -(Q 2 0 * M 1 0 + Q 2 1 * M 2 0 + Q 2 2 * M 3 0), M 0 0 * Q 2 0, M 0 0 * Q 2 1, M 0 0 * Q 2 2]
    := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [PhiQ, toBlocks₁₁, toBlocks₂₁, toBlocks₂₂, trace, Matrix.mul_apply, Fin.sum_univ_succ,
    finSumFinEquiv, Fin.addCases, Fin.castLT, Fin.subNat] <;> ring

theorem det_PhiQ (Q : Matrix (Fin 3) (Fin 3) R) (M : Matrix (Fin 4) (Fin 4) R) :
    (PhiQ Q M).det = M 0 0 ^ 2 * Q.det *
      ∑ i : Fin 3, ∑ j : Fin 3, Q i j * (M 0 0 * M j.succ i.succ - M i.succ 0 * M j.succ 0) := by
  rw [PhiQ_eq, det4, det_fin_three]
  simp [Fin.sum_univ_succ]
  ring

/-- A generic symmetric `4 × 4` matrix with ten free entries. -/
def symM (x00 x01 x02 x03 x11 x12 x13 x22 x23 x33 : R) : Matrix (Fin 4) (Fin 4) R :=
  !![x00, x01, x02, x03; x01, x11, x12, x13; x02, x12, x22, x23; x03, x13, x23, x33]

/-- Jacobi's identity for the `2 × 2` minors of the adjugate through the `(0,0)` entry. -/
theorem jacobi (x00 x01 x02 x03 x11 x12 x13 x22 x23 x33 : R) (i j : Fin 3) :
    adjugate (symM x00 x01 x02 x03 x11 x12 x13 x22 x23 x33) 0 0 *
        adjugate (symM x00 x01 x02 x03 x11 x12 x13 x22 x23 x33) j.succ i.succ -
      adjugate (symM x00 x01 x02 x03 x11 x12 x13 x22 x23 x33) i.succ 0 *
        adjugate (symM x00 x01 x02 x03 x11 x12 x13 x22 x23 x33) j.succ 0 =
      (symM x00 x01 x02 x03 x11 x12 x13 x22 x23 x33).det *
        adjugate !![x11, x12, x13; x12, x22, x23; x13, x23, x33] i j := by
  rw [det4, adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
  simp [symM, adjugate_fin_succ_eq_det_submatrix, det_fin_three, Fin.succAbove, Fin.lt_def] <;>
  ring

theorem det_dvd_det_Phi (x00 x01 x02 x03 x11 x12 x13 x22 x23 x33 : R) (y : Fin 3 → R) :
    (symM x00 x01 x02 x03 x11 x12 x13 x22 x23 x33).det ∣
      (ReaderA.Phi y (adjugate (symM x00 x01 x02 x03 x11 x12 x13 x22 x23 x33))).det := by
  rw [Phi_eq_PhiQ, det_PhiQ]
  refine Dvd.dvd.mul_left (Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => ?_) _
  refine Dvd.dvd.mul_left ?_ _
  rw [jacobi]
  exact dvd_mul_right _ _

end Generic
open ReaderA in
theorem Xvar_eq : Xvar = symM (Xvar 0 0) (Xvar 0 1) (Xvar 0 2) (Xvar 0 3) (Xvar 1 1)
    (Xvar 1 2) (Xvar 1 3) (Xvar 2 2) (Xvar 2 3) (Xvar 3 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symM, Xvar, symOf]

open ReaderA in
theorem detX_dvd_det_Phi : detX ∣ (Phi yvar (adjugate Xvar)).det := by
  rw [detX, Xvar_eq]
  exact det_dvd_det_Phi _ _ _ _ _ _ _ _ _ _ _

open ReaderA in
theorem detX_dvd : ∃ q : MvPolynomial ReaderA.Idx ℝ, ReaderA.pPoly = ReaderA.detX * q := by
  let f := Ideal.Quotient.mk (Ideal.span {detX})
  have hc : f (Xvar.det) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hP : f (Phi yvar (adjugate Xvar)).det = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr detX_dvd_det_Phi)
  have hm : f.mapMatrix (Xvar.det • Zvar - Phi yvar (adjugate Xvar)) =
      -(f.mapMatrix (Phi yvar (adjugate Xvar))) := by
    ext i j
    simp [hc]
  have h0 : f pPoly = 0 := by
    rw [pPoly, RingHom.map_det, hm, det_neg, ← RingHom.map_det, hP]
    simp
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)

end TargetO.HyperconeDiv
#print axioms TargetO.HyperconeDiv.detX_dvd
