import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main

/-!
# HStates (closure module for the Heisenberg comparator challenge)

Analysis on `QuasiLocal d ℓ`, a closed star subalgebra of the C*-algebra `SpinOperator d ℓ`:
the exponential commutes with the inclusion, an explicit formula for `finiteDynamics` in the ambient
algebra, positive linear functionals are continuous and real on self-adjoint elements.
-/

open OAI.Heisenberg
open scoped ComplexOrder

namespace ClosureH

variable {d ℓ : ℕ}

/-- `quasiLocalAlgebra` is a topological closure, hence closed; this makes `QuasiLocal d ℓ` a
C*-algebra through `StarSubalgebra.cstarAlgebra`. -/
instance isClosed_quasiLocal (d ℓ : ℕ) :
    IsClosed ((quasiLocalAlgebra d ℓ : StarSubalgebra ℂ (SpinOperator d ℓ)) :
      Set (SpinOperator d ℓ)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem coe_exp (A : QuasiLocal d ℓ) :
    ((NormedSpace.exp A : QuasiLocal d ℓ) : SpinOperator d ℓ) =
      NormedSpace.exp (A : SpinOperator d ℓ) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (quasiLocalAlgebra d ℓ).subtype continuous_subtype_val A
    ((NormedSpace.expSeries_radius_eq_top ℂ (QuasiLocal d ℓ)).symm ▸ edist_lt_top _ _)

theorem coe_finiteDynamics (Λ : Finset (Site d)) (t : ℝ) (A : QuasiLocal d ℓ) :
    (finiteDynamics d ℓ Λ t A : SpinOperator d ℓ) =
      NormedSpace.exp ((Complex.I * t) • (hamiltonian d ℓ Λ : SpinOperator d ℓ)) * A *
        NormedSpace.exp (-((Complex.I * t) • (hamiltonian d ℓ Λ : SpinOperator d ℓ))) := by
  simp only [finiteDynamics, MulMemClass.coe_mul, coe_exp, SetLike.val_smul, neg_smul,
    NegMemClass.coe_neg]

theorem continuous_of_pos (ω : QuasiLocal d ℓ →ₗ[ℂ] ℂ) (h : ∀ a, 0 ≤ ω (star a * a)) :
    Continuous ω := by
  let _ := CStarAlgebra.spectralOrder (QuasiLocal d ℓ)
  have _ := CStarAlgebra.spectralOrderedRing (QuasiLocal d ℓ)
  let f : QuasiLocal d ℓ →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ω (fun x hx => by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    exact h b)
  obtain ⟨C, hC⟩ := PositiveLinearMap.exists_norm_apply_le f
  exact (LinearMap.mkContinuousOfExistsBound ω ⟨C, fun a => hC a⟩).continuous

theorem pos_iff (z : ℂ) : (z.im = 0 ∧ 0 ≤ z.re) ↔ 0 ≤ z := by
  rw [Complex.nonneg_iff]
  exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩

theorem im_of_selfAdjoint (ω : QuasiLocal d ℓ →ₗ[ℂ] ℂ) (h : ∀ a, 0 ≤ ω (star a * a))
    (a : QuasiLocal d ℓ) (ha : IsSelfAdjoint a) : (ω a).im = 0 := by
  have h1 := IsSelfAdjoint.one (QuasiLocal d ℓ)
  have hp : IsSelfAdjoint (a + 1) := ha.add h1
  -- `(a + 1)⋆ (a + 1) = a⋆ a + a + a + 1⋆ 1`, and three of these terms have real `ω`-values
  have key : star (a + 1) * (a + 1) = star a * a + a + a + star 1 * 1 := by
    rw [hp.star_eq, ha.star_eq, h1.star_eq]
    noncomm_ring
  have hp' := ((pos_iff _).mpr (h (a + 1))).1
  have ha' := ((pos_iff _).mpr (h a)).1
  have h1' := ((pos_iff _).mpr (h 1)).1
  rw [key, map_add, map_add, map_add, Complex.add_im, Complex.add_im, Complex.add_im, ha',
    h1'] at hp'
  linarith

end ClosureH

#print axioms ClosureH.coe_exp
#print axioms ClosureH.coe_finiteDynamics
#print axioms ClosureH.continuous_of_pos
#print axioms ClosureH.pos_iff
#print axioms ClosureH.im_of_selfAdjoint
