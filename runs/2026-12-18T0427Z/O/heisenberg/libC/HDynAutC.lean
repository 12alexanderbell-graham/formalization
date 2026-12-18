import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main
import Closure.HL.HBasic
import Closure.HL.HStates
import Closure.HL.HDynC

/-!
# HDynAutC (closure module for reader C of the Heisenberg target)

Each finite-volume dynamics `finiteDynamics d ℓ Λ t` is conjugation by the unitary
`exp (i t H_Λ)`, hence a unital *-algebra endomorphism of `QuasiLocal d ℓ`, with inverse
`finiteDynamics d ℓ Λ (-t)`. Under the frozen hypothesis `DynamicsConverges d ℓ` these algebraic
laws pass to the box limits, and the inverse law passes to the limit because each
`finiteDynamics d ℓ Λ (-t)` is 1-Lipschitz. Result: `dynEquiv hconv t`, the frozen dynamics at
time `t` as a *-algebra automorphism of `QuasiLocal d ℓ` with inverse `dynamics d ℓ (-t)`.
-/

open OAI.Heisenberg
open Filter Topology

namespace ClosureH

/- As in `Closure.HDynC`: switch off the second instance path to the norm of `QuasiLocal d ℓ`. -/
attribute [-instance] isClosed_quasiLocal

noncomputable section

variable {d ℓ : ℕ}

/-! ### The generator `i t H_Λ` in the ambient algebra -/

/-- `(i t) • H_Λ` in `SpinOperator d ℓ`. -/
def dynGen (Λ : Finset (Site d)) (t : ℝ) : SpinOperator d ℓ :=
  (Complex.I * (t : ℂ)) • (hamiltonian d ℓ Λ : SpinOperator d ℓ)

theorem dynGen_mem_skewAdjoint (Λ : Finset (Site d)) (t : ℝ) :
    (dynGen Λ t : SpinOperator d ℓ) ∈ skewAdjoint (SpinOperator d ℓ) :=
  IsSelfAdjoint.smul_mem_skewAdjoint (A := SpinOperator d ℓ) (I_mul_mem_skewAdjoint t)
    (isSelfAdjoint_coe_iff.1 (hamiltonian_isSelfAdjoint Λ))

theorem dynGen_neg (Λ : Finset (Site d)) (t : ℝ) :
    (dynGen Λ (-t) : SpinOperator d ℓ) = -dynGen Λ t := by
  unfold dynGen
  rw [Complex.ofReal_neg, mul_neg]
  exact neg_smul (Complex.I * (t : ℂ)) (hamiltonian d ℓ Λ : SpinOperator d ℓ)

theorem exp_dynGen_mem_unitary (Λ : Finset (Site d)) (t : ℝ) :
    NormedSpace.exp (dynGen Λ t : SpinOperator d ℓ) ∈ unitary (SpinOperator d ℓ) := by
  let +nondep : NormedAlgebra ℚ (SpinOperator d ℓ) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (dynGen_mem_skewAdjoint Λ t)

theorem star_exp_dynGen (Λ : Finset (Site d)) (t : ℝ) :
    star (NormedSpace.exp (dynGen Λ t : SpinOperator d ℓ)) =
      NormedSpace.exp (-dynGen Λ t : SpinOperator d ℓ) := by
  rw [NormedSpace.star_exp, skewAdjoint.mem_iff.mp (dynGen_mem_skewAdjoint Λ t)]

theorem star_exp_neg_dynGen (Λ : Finset (Site d)) (t : ℝ) :
    star (NormedSpace.exp (-dynGen Λ t : SpinOperator d ℓ)) =
      NormedSpace.exp (dynGen Λ t : SpinOperator d ℓ) := by
  rw [NormedSpace.star_exp, star_neg, skewAdjoint.mem_iff.mp (dynGen_mem_skewAdjoint Λ t),
    neg_neg]

theorem exp_dynGen_mul_exp_neg (Λ : Finset (Site d)) (t : ℝ) :
    NormedSpace.exp (dynGen Λ t : SpinOperator d ℓ) *
      NormedSpace.exp (-dynGen Λ t : SpinOperator d ℓ) = 1 := by
  rw [← star_exp_dynGen]
  exact Unitary.mul_star_self_of_mem (exp_dynGen_mem_unitary Λ t)

theorem exp_neg_dynGen_mul_exp (Λ : Finset (Site d)) (t : ℝ) :
    NormedSpace.exp (-dynGen Λ t : SpinOperator d ℓ) *
      NormedSpace.exp (dynGen Λ t : SpinOperator d ℓ) = 1 := by
  rw [← star_exp_dynGen]
  exact Unitary.star_mul_self_of_mem (exp_dynGen_mem_unitary Λ t)

theorem coe_finiteDynamics' (Λ : Finset (Site d)) (t : ℝ) (A : QuasiLocal d ℓ) :
    (finiteDynamics d ℓ Λ t A : SpinOperator d ℓ) =
      NormedSpace.exp (dynGen Λ t : SpinOperator d ℓ) * (A : SpinOperator d ℓ) *
        NormedSpace.exp (-dynGen Λ t : SpinOperator d ℓ) :=
  coe_finiteDynamics Λ t A

/-! ### Algebraic laws of the finite-volume dynamics -/

theorem finiteDynamics_mul (Λ : Finset (Site d)) (t : ℝ) (A B : QuasiLocal d ℓ) :
    finiteDynamics d ℓ Λ t (A * B) = finiteDynamics d ℓ Λ t A * finiteDynamics d ℓ Λ t B := by
  apply Subtype.ext
  change (finiteDynamics d ℓ Λ t (A * B) : SpinOperator d ℓ) =
    (finiteDynamics d ℓ Λ t A : SpinOperator d ℓ) * (finiteDynamics d ℓ Λ t B : SpinOperator d ℓ)
  rw [coe_finiteDynamics', coe_finiteDynamics', coe_finiteDynamics', MulMemClass.coe_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (NormedSpace.exp (-dynGen Λ t : SpinOperator d ℓ)),
    exp_neg_dynGen_mul_exp, one_mul]

theorem finiteDynamics_one (Λ : Finset (Site d)) (t : ℝ) :
    finiteDynamics d ℓ Λ t 1 = 1 := by
  apply Subtype.ext
  change (finiteDynamics d ℓ Λ t 1 : SpinOperator d ℓ) = 1
  rw [coe_finiteDynamics', OneMemClass.coe_one, mul_one, exp_dynGen_mul_exp_neg]

theorem finiteDynamics_star (Λ : Finset (Site d)) (t : ℝ) (A : QuasiLocal d ℓ) :
    finiteDynamics d ℓ Λ t (star A) = star (finiteDynamics d ℓ Λ t A) := by
  apply Subtype.ext
  change (finiteDynamics d ℓ Λ t (star A) : SpinOperator d ℓ) =
    star (finiteDynamics d ℓ Λ t A : SpinOperator d ℓ)
  rw [coe_finiteDynamics', coe_finiteDynamics', StarMemClass.coe_star, star_mul, star_mul,
    star_exp_neg_dynGen, star_exp_dynGen, mul_assoc]

theorem finiteDynamics_add (Λ : Finset (Site d)) (t : ℝ) (A B : QuasiLocal d ℓ) :
    finiteDynamics d ℓ Λ t (A + B) = finiteDynamics d ℓ Λ t A + finiteDynamics d ℓ Λ t B := by
  simp only [finiteDynamics, mul_add, add_mul]

theorem finiteDynamics_smul (Λ : Finset (Site d)) (t : ℝ) (c : ℂ) (A : QuasiLocal d ℓ) :
    finiteDynamics d ℓ Λ t (c • A) = c • finiteDynamics d ℓ Λ t A := by
  simp only [finiteDynamics, mul_smul_comm, smul_mul_assoc]

theorem finiteDynamics_neg_finiteDynamics (Λ : Finset (Site d)) (t : ℝ) (A : QuasiLocal d ℓ) :
    finiteDynamics d ℓ Λ (-t) (finiteDynamics d ℓ Λ t A) = A := by
  apply Subtype.ext
  rw [coe_finiteDynamics', coe_finiteDynamics', dynGen_neg, neg_neg]
  simp only [mul_assoc]
  rw [exp_neg_dynGen_mul_exp, mul_one, ← mul_assoc, exp_neg_dynGen_mul_exp, one_mul]

/-! ### Passing to the limit -/

theorem dynamics_mul (hconv : DynamicsConverges d ℓ) (t : ℝ) (A B : QuasiLocal d ℓ) :
    dynamics d ℓ t (A * B) = dynamics d ℓ t A * dynamics d ℓ t B :=
  tendsto_nhds_unique (hconv t (A * B))
    (((hconv t A).mul (hconv t B)).congr fun _ => (finiteDynamics_mul _ t A B).symm)

theorem dynamics_add (hconv : DynamicsConverges d ℓ) (t : ℝ) (A B : QuasiLocal d ℓ) :
    dynamics d ℓ t (A + B) = dynamics d ℓ t A + dynamics d ℓ t B :=
  tendsto_nhds_unique (hconv t (A + B))
    (((hconv t A).add (hconv t B)).congr fun _ => (finiteDynamics_add _ t A B).symm)

theorem dynamics_smul (hconv : DynamicsConverges d ℓ) (t : ℝ) (c : ℂ) (A : QuasiLocal d ℓ) :
    dynamics d ℓ t (c • A) = c • dynamics d ℓ t A :=
  tendsto_nhds_unique (hconv t (c • A))
    (((hconv t A).const_smul c).congr fun _ => (finiteDynamics_smul _ t c A).symm)

/-- The star of `SpinOperator d ℓ` is isometric, hence continuous. (At this pin the instance
`ContinuousStar (SpinOperator d ℓ)` is not found: the operator star `ContinuousLinearMap.instStarId`
does not match the star of `NormedStarGroup.to_continuousStar` at instance transparency.) -/
theorem continuous_star_spinOperator :
    Continuous (fun x : SpinOperator d ℓ => star x) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := SpinHilbert d ℓ)
    (F := SpinHilbert d ℓ)).continuous

/-- The star of `QuasiLocal d ℓ` is continuous (it is the restriction of the star of the ambient
C*-algebra; no instance for subtypes is found at this pin). -/
theorem continuousStar_quasiLocal : ContinuousStar (QuasiLocal d ℓ) :=
  ⟨Topology.IsInducing.subtypeVal.continuous_iff.2
    (continuous_star_spinOperator.comp continuous_subtype_val)⟩

theorem dynamics_star (hconv : DynamicsConverges d ℓ) (t : ℝ) (A : QuasiLocal d ℓ) :
    dynamics d ℓ t (star A) = star (dynamics d ℓ t A) :=
  have := continuousStar_quasiLocal (d := d) (ℓ := ℓ)
  tendsto_nhds_unique (hconv t (star A))
    (((hconv t A).star).congr fun _ => (finiteDynamics_star _ t A).symm)

theorem dynamics_one (hconv : DynamicsConverges d ℓ) (t : ℝ) :
    dynamics d ℓ t 1 = 1 :=
  tendsto_nhds_unique (hconv t 1)
    ((tendsto_const_nhds (x := (1 : QuasiLocal d ℓ))).congr fun _ =>
      (finiteDynamics_one _ t).symm)

theorem dynamics_neg_dynamics (hconv : DynamicsConverges d ℓ) (t : ℝ) (A : QuasiLocal d ℓ) :
    dynamics d ℓ (-t) (dynamics d ℓ t A) = A := by
  have h1 : Tendsto (fun n : ℕ => finiteDynamics d ℓ (box d n) (-t) (dynamics d ℓ t A)) atTop
      (𝓝 A) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_iff_dist_tendsto_zero.1 (hconv t A))
    calc dist (finiteDynamics d ℓ (box d n) (-t) (dynamics d ℓ t A)) A
        = dist (finiteDynamics d ℓ (box d n) (-t) (dynamics d ℓ t A))
            (finiteDynamics d ℓ (box d n) (-t) (finiteDynamics d ℓ (box d n) t A)) := by
          rw [finiteDynamics_neg_finiteDynamics]
      _ ≤ dist (dynamics d ℓ t A) (finiteDynamics d ℓ (box d n) t A) := by
          simpa using (lipschitz_finiteDynamics (box d n) (-t)).dist_le_mul
            (dynamics d ℓ t A) (finiteDynamics d ℓ (box d n) t A)
      _ = dist (finiteDynamics d ℓ (box d n) t A) (dynamics d ℓ t A) := dist_comm _ _
  exact tendsto_nhds_unique (hconv (-t) (dynamics d ℓ t A)) h1

theorem dynamics_dynamics_neg (hconv : DynamicsConverges d ℓ) (t : ℝ) (A : QuasiLocal d ℓ) :
    dynamics d ℓ t (dynamics d ℓ (-t) A) = A := by
  have h := dynamics_neg_dynamics hconv (-t) A
  rwa [neg_neg] at h

/-! ### The automorphism -/

/-- Under `DynamicsConverges d ℓ`, the frozen dynamics at time `t` is a *-algebra automorphism of
`QuasiLocal d ℓ` (unital, being a ring equivalence) with inverse `dynamics d ℓ (-t)`. -/
def dynEquiv {d ℓ : ℕ} (hconv : DynamicsConverges d ℓ) (t : ℝ) :
    QuasiLocal d ℓ ≃⋆ₐ[ℂ] QuasiLocal d ℓ where
  toFun := dynamics d ℓ t
  invFun := dynamics d ℓ (-t)
  left_inv A := dynamics_neg_dynamics hconv t A
  right_inv A := dynamics_dynamics_neg hconv t A
  map_mul' := dynamics_mul hconv t
  map_add' := dynamics_add hconv t
  map_star' := dynamics_star hconv t
  map_smul' := dynamics_smul hconv t

theorem dynEquiv_apply {d ℓ : ℕ} (hconv : DynamicsConverges d ℓ) (t : ℝ) (A : QuasiLocal d ℓ) :
    dynEquiv hconv t A = dynamics d ℓ t A :=
  rfl

theorem dynEquiv_symm_apply {d ℓ : ℕ} (hconv : DynamicsConverges d ℓ) (t : ℝ)
    (A : QuasiLocal d ℓ) : (dynEquiv hconv t).symm A = dynamics d ℓ (-t) A :=
  rfl

end

end ClosureH

#print axioms ClosureH.dynEquiv
#print axioms ClosureH.dynEquiv_apply
#print axioms ClosureH.dynamics_one
