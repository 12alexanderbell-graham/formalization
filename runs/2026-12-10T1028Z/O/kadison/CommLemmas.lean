import Mathlib
import Readings.kadison
import ComparatorChallenges.KadisonSimilarity
import ComparatorChallenges.UniformCommutator

/-! # Target O, family O62 (Kadison), Theorem 1.2 / Corollary 1.3: bridge lemmas (run 2026-12-10T1028Z).

Bridges between the frozen definitions of `ComparatorChallenges.UniformCommutator` (`OAI.Kadison`) and
`ComparatorChallenges.KadisonSimilarity` (`OAI.KadisonSimilarity`) and the three readers' definitions. -/

namespace TargetO.KadisonComm

open OAI

universe u

set_option linter.unusedSectionVars false

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem matrixOperator_apply {h : ℕ} (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K))
    (ξ : PiLp 2 fun _ : Fin h => K) (i : Fin h) :
    Kadison.matrixOperator h X ξ i = ∑ j, X i j (ξ j) := by
  simp [Kadison.matrixOperator]

theorem diagonalAmplification_apply (h : ℕ) (Y : K →L[ℂ] K)
    (ξ : PiLp 2 fun _ : Fin h => K) (i : Fin h) :
    Kadison.diagonalAmplification h Y ξ i = Y (ξ i) := by
  simp [Kadison.diagonalAmplification]

/-! ## Reader A -/

theorem A_matAct_eq {h : ℕ} (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) :
    ReaderA.matAct X = Kadison.matrixOperator h X := by
  ext ξ i
  simp [ReaderA.matAct, matrixOperator_apply]

theorem A_diagAmp_eq (h : ℕ) (Y : K →L[ℂ] K) :
    ReaderA.diagAmp h Y = Kadison.diagonalAmplification h Y := by
  ext ξ i
  simp only [ReaderA.diagAmp, ReaderA.matAct, diagonalAmplification_apply, Matrix.diagonal_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

theorem A_gP_eq (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    ReaderA.gP P Y = Kadison.commutatorSeminorm P Y := rfl

theorem A_alphaM_eq (M : VonNeumannAlgebra K) (T : K →L[ℂ] K) :
    ReaderA.alphaM M T = KadisonSimilarity.offDiagonalSeminorm M T := by
  unfold ReaderA.alphaM KadisonSimilarity.offDiagonalSeminorm
  congr 1
  ext r
  constructor
  · rintro ⟨e, he, hs, hi, rfl⟩
    exact ⟨⟨e, he, hs.symm, hi.symm⟩, rfl⟩
  · rintro ⟨⟨e, he, hs, hi⟩, rfl⟩
    exact ⟨e, he, hs.symm, hi.symm, rfl⟩

theorem commutatorSeminorm_nonneg (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    0 ≤ Kadison.commutatorSeminorm P Y := by
  apply Real.sSup_nonneg
  rintro r ⟨a, -, -, rfl⟩
  exact norm_nonneg _

theorem offDiagonalSeminorm_nonneg (M : VonNeumannAlgebra K) (T : K →L[ℂ] K) :
    0 ≤ KadisonSimilarity.offDiagonalSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨e, rfl⟩
  exact norm_nonneg _

/-! ## Reader B -/

theorem B_amplify_eq {h : ℕ} (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) :
    ReaderB.amplify X = Kadison.matrixOperator h X := rfl

theorem B_diagAmp_eq (h : ℕ) (Y : K →L[ℂ] K) :
    ReaderB.diagAmp h Y = Kadison.diagonalAmplification h Y := by
  ext ξ i
  simp only [ReaderB.diagAmp, B_amplify_eq, matrixOperator_apply, diagonalAmplification_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

theorem B_gP_eq (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    ReaderB.gP P Y = Kadison.commutatorSeminorm P Y := rfl

/-! ## Reader C -/

/-- Reader C's von Neumann algebra (a `StarSubalgebra` equal to its double commutant) as Mathlib's. -/
def toVNA (P : StarSubalgebra ℂ (K →L[ℂ] K)) (hP : ReaderC.IsUnitalVN P) : VonNeumannAlgebra K :=
  { P with centralizer_centralizer' := hP.2 }

theorem mem_toVNA (P : StarSubalgebra ℂ (K →L[ℂ] K)) (hP : ReaderC.IsUnitalVN P) (a : K →L[ℂ] K) :
    a ∈ toVNA P hP ↔ a ∈ P := Iff.rfl

theorem C_gP_eq (P : StarSubalgebra ℂ (K →L[ℂ] K)) (hP : ReaderC.IsUnitalVN P) (Y : K →L[ℂ] K) :
    ReaderC.gP P Y = Kadison.commutatorSeminorm (toVNA P hP) Y := by
  unfold ReaderC.gP Kadison.commutatorSeminorm
  congr 1
  ext r
  constructor
  · rintro ⟨a, ⟨ha, ha1⟩, rfl⟩
    exact ⟨a, ha, ha1, rfl⟩
  · rintro ⟨a, ha, ha1, rfl⟩
    exact ⟨a, ⟨ha, ha1⟩, rfl⟩

theorem C_l2norm_eq {h : ℕ} (x : Fin h → K) :
    ReaderC.l2norm x = ‖(WithLp.toLp 2 x : PiLp 2 fun _ : Fin h => K)‖ := by
  rw [PiLp.norm_eq_of_L2]
  rfl

/-- Reader C's `opNormH` of a map that is a continuous linear map of `ℓ²(Fin h, K)`, read through
`toLp`/`ofLp`, is that map's operator norm. -/
theorem C_opNormH_eq {h : ℕ} (T : (PiLp 2 fun _ : Fin h => K) →L[ℂ] (PiLp 2 fun _ : Fin h => K))
    (f : (Fin h → K) → (Fin h → K)) (hf : ∀ x, f x = WithLp.ofLp (T (WithLp.toLp 2 x))) :
    ReaderC.opNormH f = ‖T‖ := by
  rw [← T.sSup_unitClosedBall_eq_norm]
  unfold ReaderC.opNormH
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨WithLp.toLp 2 x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, ← C_l2norm_eq]
      exact hx
    · simp only [hf, C_l2norm_eq, WithLp.toLp_ofLp]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨WithLp.ofLp y, ?_, ?_⟩
    · show ReaderC.l2norm (WithLp.ofLp y) ≤ 1
      rw [C_l2norm_eq, WithLp.toLp_ofLp, ← dist_zero_right]
      exact hy
    · simp only [hf, C_l2norm_eq, WithLp.toLp_ofLp]

theorem C_matAct_eq {h : ℕ} (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) (x : Fin h → K) :
    ReaderC.matAct X x = WithLp.ofLp (Kadison.matrixOperator h X (WithLp.toLp 2 x)) := by
  funext i
  rw [ReaderC.matAct]
  exact (matrixOperator_apply X _ i).symm

theorem C_comm_eq {h : ℕ} (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) (Y : K →L[ℂ] K) (x : Fin h → K) :
    (ReaderC.diagAmp Y (ReaderC.matAct X x) - ReaderC.matAct X (ReaderC.diagAmp Y x)) =
      WithLp.ofLp ((Kadison.diagonalAmplification h Y * Kadison.matrixOperator h X -
        Kadison.matrixOperator h X * Kadison.diagonalAmplification h Y) (WithLp.toLp 2 x)) := by
  funext i
  simp [ReaderC.diagAmp, ReaderC.matAct, matrixOperator_apply, diagonalAmplification_apply]

end TargetO.KadisonComm
