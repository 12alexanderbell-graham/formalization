import Mathlib
import Readings.kadison
import Closure.KadisonBCNonneg
import OAI.Analysis.KadisonSimilarity.UnconditionalSimilarity

/-! # Target O, family O62 (Kadison), readers B's and C's Corollary 1.3 for EVERY admissible constant
(run 2026-12-17T0427Z).

Readers B and C read "with the absolute constant `C` from Theorem 1.2" as: for every `C` for which Theorem 1.2 holds,
`dist(T, M) ≤ 2C α_M(T)`. The frozen `universalHyperreflexivity` gives this only for OpenAI's `universalConstant`
(reader A's form, closed 2026-12-10T1028Z); the 2026-12-10 records filed B's and C's form as "needs the paper's
Arveson argument". OpenAI's library proves that argument for every `C ≥ 0` with a commutator estimate on
`M.commutant`: `hyperreflexivity_of_spectralSteps_and_arveson` (`Representation/SpectralSteps.lean`) with
`spectralStepApproximation` (`Representation/SpectralStepDischarge.lean`) and `arvesonDistanceFormula`
(`Similarity/ArvesonDischarge.lean`), all proved and all in the import closure of the solution module
`OAI.Analysis.KadisonSimilarity.UnconditionalSimilarity` (so this module imports the solution module, and the
replay's coverage checks it in its own environment without the challenge, whose names it restates).

What the closure needs from the readers' hypotheses:
* `C ≥ 0`: `admissible_nonneg`, `C_admissible_nonneg` (`Closure.KadisonBCNonneg`, run 2026-12-17T0227Z).
* `CommutatorEstimate Q C` for every von Neumann algebra `Q` (used with `Q = M.commutant`): the reader's estimate at
  `h ≥ 1` (B: `amplify`/`diagAmp` are the library's `matrixOperator`/`amplify`; C: its hand-written `ℓ²` operator
  norm `opNormH` is the operator norm, its `StarSubalgebra` with `IsUnitalVN` is a `VonNeumannAlgebra`), the reader's
  `g_P(Y) ≤ scalarCommutatorNorm P Y`, and `n = 0` trivially.
* `α_M = offDiagonalSeminorm` (same set of projections of the commutant).
The bridges of `runs/2026-12-17T0227Z/O/kadison/BridgeB.lean` (written against the challenge) are repeated here
against the library's definitions; the challenge cannot be imported next to the library. -/

namespace TargetO.KadisonBCCor

open OAI.KadisonSimilarity

universe u

set_option linter.unusedSectionVars false

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ## Shared -/

theorem mo_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (ξ : PiLp 2 fun _ : Fin n => K) (i : Fin n) :
    matrixOperator X ξ i = ∑ j, X i j (ξ j) := by
  simp [matrixOperator]

theorem amp_apply (Y : K →L[ℂ] K) (n : ℕ) (ξ : PiLp 2 fun _ : Fin n => K) (i : Fin n) :
    amplify Y n ξ i = Y (ξ i) := by
  simp [amplify]

/-- Every `‖Y a - a Y‖` with `a ∈ P`, `‖a‖ ≤ 1` is at most `scalarCommutatorNorm P Y`. -/
theorem comm_le_scalar (P : VonNeumannAlgebra K) (Y a : K →L[ℂ] K) (ha : a ∈ P) (hna : ‖a‖ ≤ 1) :
    ‖Y * a - a * Y‖ ≤ scalarCommutatorNorm P Y := by
  unfold scalarCommutatorNorm
  let D := (innerDerivation Y).comp P.toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL
  have hD : D ⟨a, ha⟩ = Y * a - a * Y := by simp [D, innerDerivation]; rfl
  calc ‖Y * a - a * Y‖ = ‖D ⟨a, ha⟩‖ := by rw [hD]
    _ ≤ ‖D‖ * ‖(⟨a, ha⟩ : P.toStarSubalgebra.toSubalgebra.toSubmodule)‖ := D.le_opNorm _
    _ ≤ ‖D‖ * 1 := by gcongr; exact hna
    _ = ‖D‖ := mul_one _

theorem scalar_nonneg (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) : 0 ≤ scalarCommutatorNorm P Y := by
  have h := comm_le_scalar P Y 0 P.toStarSubalgebra.zero_mem (by simp)
  simpa using h

theorem commutator_zero_dim (Y : K →L[ℂ] K) (X : Matrix (Fin 0) (Fin 0) (K →L[ℂ] K)) :
    commutator (amplify Y 0) (matrixOperator X) = 0 := by
  ext ξ i; exact absurd i.2 (Nat.not_lt_zero _)

/-! ## Reader B -/

theorem B_gP_le_scalar (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    ReaderB.gP P Y ≤ scalarCommutatorNorm P Y := by
  unfold ReaderB.gP
  refine csSup_le ⟨‖Y * 0 - 0 * Y‖, 0, P.toStarSubalgebra.zero_mem, by simp, rfl⟩ ?_
  rintro r ⟨a, ha, hna, rfl⟩
  exact comm_le_scalar P Y a ha hna

theorem B_amplify_eq {h : ℕ} (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) :
    ReaderB.amplify X = matrixOperator X := by
  ext ξ i
  simp [ReaderB.amplify, mo_apply]

theorem B_diagAmp_eq (h : ℕ) (Y : K →L[ℂ] K) : ReaderB.diagAmp h Y = amplify Y h := by
  ext ξ i
  simp only [ReaderB.diagAmp, B_amplify_eq, mo_apply, amp_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

/-- Reader B's admissibility gives the library's `CommutatorEstimate` on every von Neumann algebra. -/
theorem B_estimate {C : ℝ} (hC : ReaderB.UniformCommutatorConstant.{u} C) (P : VonNeumannAlgebra K) :
    CommutatorEstimate P C := by
  have hC0 := TargetO.KadisonBC.admissible_nonneg hC
  intro Y n X hX
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [commutator_zero_dim, norm_zero]
    exact mul_nonneg (mul_nonneg hC0 (scalar_nonneg P Y)) (norm_nonneg _)
  · have hb := hC K P Y n hn X hX
    rw [B_diagAmp_eq, B_amplify_eq] at hb
    calc ‖commutator (amplify Y n) (matrixOperator X)‖
        = ‖amplify Y n * matrixOperator X - matrixOperator X * amplify Y n‖ := rfl
      _ ≤ C * ReaderB.gP P Y * ‖matrixOperator X‖ := hb
      _ ≤ C * scalarCommutatorNorm P Y * ‖matrixOperator X‖ := by
          gcongr; exact B_gP_le_scalar P Y

theorem B_alphaM_eq (M : VonNeumannAlgebra K) (T : K →L[ℂ] K) :
    ReaderB.alphaM M T = offDiagonalSeminorm M T := by
  unfold ReaderB.alphaM offDiagonalSeminorm
  congr 1
  ext r
  constructor
  · rintro ⟨e, he, hs, hi, rfl⟩
    exact ⟨⟨e, he, hs, hi⟩, rfl⟩
  · rintro ⟨⟨e, he, hs, hi⟩, rfl⟩
    exact ⟨e, he, hs, hi, rfl⟩

/-- **Reader B's Corollary 1.3, closed**: for every constant `C` of reader B's Theorem 1.2, every von Neumann
algebra `M ⊆ B(H)` and every `T`, `dist(T, M) ≤ 2C α_M(T)`. -/
theorem closure_B_cor_1_3 : type_of% @ReaderB.readingHyperreflexivity.{u} := by
  intro C hC H _ _ _ M T
  rw [B_alphaM_eq]
  exact hyperreflexivity_of_spectralSteps_and_arveson M (spectralStepApproximation M.commutant) T
    (TargetO.KadisonBC.admissible_nonneg hC) (arvesonDistanceFormula M T) (B_estimate hC M.commutant)

/-! ## Reader C -/

/-- Reader C's von Neumann algebra (a `StarSubalgebra` equal to its double commutant) as Mathlib's. -/
def toVNA (P : StarSubalgebra ℂ (K →L[ℂ] K)) (hP : ReaderC.IsUnitalVN P) : VonNeumannAlgebra K :=
  { P with centralizer_centralizer' := hP.2 }

/-- Mathlib's von Neumann algebras satisfy reader C's `IsUnitalVN`. -/
theorem C_isUnitalVN (Q : VonNeumannAlgebra K) : ReaderC.IsUnitalVN Q.toStarSubalgebra :=
  ⟨Q.toStarSubalgebra.one_mem, Q.centralizer_centralizer'⟩

theorem C_gP_le_scalar (Q : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    ReaderC.gP Q.toStarSubalgebra Y ≤ scalarCommutatorNorm Q Y := by
  unfold ReaderC.gP
  refine csSup_le ⟨_, ⟨0, ⟨Q.toStarSubalgebra.zero_mem, by simp⟩, rfl⟩⟩ ?_
  rintro r ⟨a, ⟨ha, hna⟩, rfl⟩
  exact comm_le_scalar Q Y a ha hna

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
    ReaderC.matAct X x = WithLp.ofLp (matrixOperator X (WithLp.toLp 2 x)) := by
  funext i
  rw [ReaderC.matAct]
  exact (mo_apply X _ i).symm

theorem C_comm_eq {h : ℕ} (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) (Y : K →L[ℂ] K) (x : Fin h → K) :
    (ReaderC.diagAmp Y (ReaderC.matAct X x) - ReaderC.matAct X (ReaderC.diagAmp Y x)) =
      WithLp.ofLp (commutator (amplify Y h) (matrixOperator X) (WithLp.toLp 2 x)) := by
  funext i
  simp [ReaderC.diagAmp, ReaderC.matAct, OAI.KadisonSimilarity.commutator, mo_apply, amp_apply]

/-- Reader C's admissibility gives the library's `CommutatorEstimate` on every von Neumann algebra. -/
theorem C_estimate {C : ℝ} (hC : ReaderC.UniformCommutatorConst.{u} C) (Q : VonNeumannAlgebra K) :
    CommutatorEstimate Q C := by
  have hC0 := TargetO.KadisonBC.C_admissible_nonneg hC
  intro Y n X hX
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [commutator_zero_dim, norm_zero]
    exact mul_nonneg (mul_nonneg hC0 (scalar_nonneg Q Y)) (norm_nonneg _)
  · have hb := hC K Q.toStarSubalgebra (C_isUnitalVN Q) Y n hn X hX
    rw [C_opNormH_eq (commutator (amplify Y n) (matrixOperator X)) _ (C_comm_eq X Y),
      C_opNormH_eq (matrixOperator X) _ (C_matAct_eq X)] at hb
    calc ‖commutator (amplify Y n) (matrixOperator X)‖
        ≤ C * ReaderC.gP Q.toStarSubalgebra Y * ‖matrixOperator X‖ := hb
      _ ≤ C * scalarCommutatorNorm Q Y * ‖matrixOperator X‖ := by
          gcongr; exact C_gP_le_scalar Q Y

theorem C_alphaM_eq (M : StarSubalgebra ℂ (K →L[ℂ] K)) (hM : ReaderC.IsUnitalVN M) (T : K →L[ℂ] K) :
    ReaderC.alphaM M T = offDiagonalSeminorm (toVNA M hM) T := by
  unfold ReaderC.alphaM offDiagonalSeminorm
  congr 1
  ext r
  constructor
  · rintro ⟨e, ⟨he, hs, hi⟩, rfl⟩
    refine ⟨⟨e, ?_, hs, hi⟩, rfl⟩
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    exact Set.mem_centralizer_iff.1 he g hg
  · rintro ⟨⟨e, he, hs, hi⟩, rfl⟩
    refine ⟨e, ⟨?_, hs, hi⟩, rfl⟩
    rw [VonNeumannAlgebra.mem_commutant_iff] at he
    exact Set.mem_centralizer_iff.2 fun g hg => he g hg

/-- **Reader C's Corollary 1.3, at one universe**: for every constant `C` of reader C's Theorem 1.2 on Hilbert spaces
of `Type u`, every unital `*`-subalgebra `M ⊆ B(H)` equal to its double commutant with `H : Type u` and every `T`,
`dist(T, M) ≤ 2C α_M(T)`. Reader C's frozen reading has TWO universe parameters (`reading_cor_1_3.{u_1, u_2}`: its
hypothesis `UniformCommutatorConst C` was written without a universe and Lean generalized it, although the reader's
comment 3 says "K, H, A are all in one universe u"), so this closes it only at `u_1 = u_2`; the coverage gate reports
it UNIVERSE-SPECIALIZED. The general form needs the commutator estimate moved between universes (a small-model
argument), not attempted here. -/
theorem closure_C_cor_1_3 : type_of% @ReaderC.reading_cor_1_3.{u, u} := by
  intro C hC H _ _ _ M hM T
  rw [C_alphaM_eq M hM T]
  exact hyperreflexivity_of_spectralSteps_and_arveson (toVNA M hM) (spectralStepApproximation _) T
    (TargetO.KadisonBC.C_admissible_nonneg hC) (arvesonDistanceFormula _ T) (C_estimate hC _)

end TargetO.KadisonBCCor

#print axioms TargetO.KadisonBCCor.closure_B_cor_1_3
#print axioms TargetO.KadisonBCCor.closure_C_cor_1_3
