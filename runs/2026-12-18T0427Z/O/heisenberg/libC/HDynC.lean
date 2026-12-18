import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main
import Closure.HL.HBasic
import Closure.HL.HStates

/-!
# HDynC (closure module for reader C of the Heisenberg target, O157)

The frozen finite-volume dynamics is conjugation by unitaries, hence isometric and 1-Lipschitz; the
frozen dynamics, when the box limits exist (`DynamicsConverges`), is a pointwise limit of 1-Lipschitz
maps, hence 1-Lipschitz. `tendsto_of_dense`: 1-Lipschitz maps converging on a dense set to a
continuous limit converge everywhere.
-/

open OAI.Heisenberg
open Filter Topology

namespace ClosureH

/- `isClosed_quasiLocal` (from `Closure.HStates`) gives `QuasiLocal d ℓ` a second instance path to
its norm; the frozen definitions were elaborated without it. It is not needed here: norms are
computed in the ambient C*-algebra `SpinOperator d ℓ`. -/
attribute [-instance] isClosed_quasiLocal

noncomputable section

variable {d ℓ : ℕ}

/-! ### Self-adjointness of the Hamiltonian -/

theorem isSelfAdjoint_coe_iff {A : QuasiLocal d ℓ} :
    IsSelfAdjoint A ↔ IsSelfAdjoint (A : SpinOperator d ℓ) :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem spinZ_isSelfAdjoint' (x : Site d) : IsSelfAdjoint (spinZ d ℓ x) := by
  apply Subtype.ext
  change star (spinZ d ℓ x : SpinOperator d ℓ) = (spinZ d ℓ x : SpinOperator d ℓ)
  rw [spinZ_eq, star_siteOp]
  congr 1
  unfold zMat
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  simp

theorem spinX_isSelfAdjoint (x : Site d) : IsSelfAdjoint (spinX d ℓ x) := by
  rw [isSelfAdjoint_coe_iff, IsSelfAdjoint, spinX_eq, star_siteOp]
  congr 1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm]
  congr 1
  simp

theorem star_one_div_two_I : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
  simp

theorem spinY_isSelfAdjoint (x : Site d) : IsSelfAdjoint (spinY d ℓ x) := by
  rw [isSelfAdjoint_coe_iff, IsSelfAdjoint, spinY_eq, star_siteOp]
  congr 1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    star_one_div_two_I, neg_smul, ← smul_neg, neg_sub]

theorem ne_of_mem_volumeEdges {Λ : Finset (Site d)} {e : Site d × Site d}
    (he : e ∈ volumeEdges Λ) : e.1 ≠ e.2 := by
  intro h
  simp only [volumeEdges, Finset.mem_filter] at he
  have hn := he.2.1
  unfold NearestNeighbor at hn
  simp [h] at hn

theorem coe_commute_of_siteOp {A B : QuasiLocal d ℓ} {x y : Site d} (hxy : x ≠ y)
    {M N : Matrix (Level ℓ) (Level ℓ) ℂ} (hA : (A : SpinOperator d ℓ) = siteOp x M)
    (hB : (B : SpinOperator d ℓ) = siteOp y N) :
    Commute (A : SpinOperator d ℓ) (B : SpinOperator d ℓ) := by
  rw [hA, hB]
  exact siteOp_commute hxy M N

theorem hamiltonian_isSelfAdjoint (Λ : Finset (Site d)) :
    IsSelfAdjoint (hamiltonian d ℓ Λ) := by
  have hneg : ∀ S : SpinOperator d ℓ, IsSelfAdjoint S → IsSelfAdjoint (-S) := fun S h => IsSelfAdjoint.neg (R := SpinOperator d ℓ) h
  have hsum : ∀ (s : Finset (Site d × Site d)) (f : Site d × Site d → SpinOperator d ℓ),
      (∀ e ∈ s, IsSelfAdjoint (f e)) → IsSelfAdjoint (∑ e ∈ s, f e) :=
    fun s f h => isSelfAdjoint_sum (R := SpinOperator d ℓ) s h
  rw [isSelfAdjoint_coe_iff, hamiltonian, NegMemClass.coe_neg, coe_sum_quasiLocal]
  refine hneg _ (hsum _ _ fun e he => ?_)
  have hne := ne_of_mem_volumeEdges he
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul]
  refine IsSelfAdjoint.add (R := SpinOperator d ℓ) (IsSelfAdjoint.add (R := SpinOperator d ℓ) ?_ ?_) ?_
  · exact ((isSelfAdjoint_coe_iff.1 (spinX_isSelfAdjoint e.1)).commute_iff
      (isSelfAdjoint_coe_iff.1 (spinX_isSelfAdjoint e.2))).1
      (coe_commute_of_siteOp hne (spinX_eq e.1) (spinX_eq e.2))
  · exact ((isSelfAdjoint_coe_iff.1 (spinY_isSelfAdjoint e.1)).commute_iff
      (isSelfAdjoint_coe_iff.1 (spinY_isSelfAdjoint e.2))).1
      (coe_commute_of_siteOp hne (spinY_eq e.1) (spinY_eq e.2))
  · exact ((isSelfAdjoint_coe_iff.1 (spinZ_isSelfAdjoint' e.1)).commute_iff
      (isSelfAdjoint_coe_iff.1 (spinZ_isSelfAdjoint' e.2))).1
      (coe_commute_of_siteOp hne (spinZ_eq e.1) (spinZ_eq e.2))

/-! ### The finite-volume dynamics is isometric -/

theorem norm_coe_quasiLocal (A : QuasiLocal d ℓ) : ‖A‖ = ‖(A : SpinOperator d ℓ)‖ := rfl

theorem I_mul_mem_skewAdjoint (t : ℝ) : Complex.I * (t : ℂ) ∈ skewAdjoint ℂ := by
  rw [skewAdjoint.mem_iff]
  simp

theorem norm_finiteDynamics (Λ : Finset (Site d)) (t : ℝ) (A : QuasiLocal d ℓ) :
    ‖finiteDynamics d ℓ Λ t A‖ = ‖A‖ := by
  rw [norm_coe_quasiLocal, norm_coe_quasiLocal, coe_finiteDynamics]
  have hH : IsSelfAdjoint (hamiltonian d ℓ Λ : SpinOperator d ℓ) :=
    isSelfAdjoint_coe_iff.1 (hamiltonian_isSelfAdjoint Λ)
  let +nondep : NormedAlgebra ℚ (SpinOperator d ℓ) := .restrictScalars ℚ ℂ _
  have hS := IsSelfAdjoint.smul_mem_skewAdjoint (A := SpinOperator d ℓ) (I_mul_mem_skewAdjoint t) hH
  rw [CStarRing.norm_mul_mem_unitary _
      (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (neg_mem hS)),
    CStarRing.norm_mem_unitary_mul _ (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hS)]

theorem finiteDynamics_sub (Λ : Finset (Site d)) (t : ℝ) (A B : QuasiLocal d ℓ) :
    finiteDynamics d ℓ Λ t A - finiteDynamics d ℓ Λ t B = finiteDynamics d ℓ Λ t (A - B) := by
  simp only [finiteDynamics, mul_sub, sub_mul]

theorem lipschitz_finiteDynamics (Λ : Finset (Site d)) (t : ℝ) :
    LipschitzWith 1 (finiteDynamics d ℓ Λ t) :=
  LipschitzWith.of_dist_le_mul fun A B => by
    rw [dist_eq_norm, dist_eq_norm, finiteDynamics_sub, norm_finiteDynamics]
    simp

/-! ### Limits of 1-Lipschitz maps -/

theorem tendsto_of_dense {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (f : ℕ → E → F) (hf : ∀ k, LipschitzWith 1 (f k)) (g : E → F) (hg : Continuous g)
    (S : Set E) (hS : Dense S)
    (h : ∀ s ∈ S, Filter.Tendsto (fun k => f k s) Filter.atTop (nhds (g s))) (x : E) :
    Filter.Tendsto (fun k => f k x) Filter.atTop (nhds (g x)) := by
  have hE : Equicontinuous f :=
    Metric.equicontinuous_of_continuity_modulus id tendsto_id f fun a b k => by
      simpa using (hf k).dist_le_mul a b
  have hC := hE.isClosed_setOfPred_tendsto (l := Filter.atTop) hg
  have hsub : S ⊆ {x | Filter.Tendsto (fun k => f k x) Filter.atTop (nhds (g x))} := h
  have := hC.closure_subset_iff.2 hsub
  rw [hS.closure_eq] at this
  exact this (Set.mem_univ x)

theorem lipschitz_dynamics (hconv : DynamicsConverges d ℓ) (t : ℝ) :
    LipschitzWith 1 (dynamics d ℓ t) :=
  LipschitzWith.of_dist_le_mul fun A B => by
    have h := ((hconv t A).dist (hconv t B))
    refine le_of_tendsto' h fun k => ?_
    simpa using (lipschitz_finiteDynamics (box d k) t).dist_le_mul A B

end

end ClosureH

#print axioms ClosureH.hamiltonian_isSelfAdjoint
#print axioms ClosureH.norm_finiteDynamics
#print axioms ClosureH.lipschitz_finiteDynamics
#print axioms ClosureH.tendsto_of_dense
#print axioms ClosureH.lipschitz_dynamics
