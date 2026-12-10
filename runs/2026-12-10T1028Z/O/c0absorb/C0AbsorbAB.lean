import Mathlib

/-! # Target O, family O34 (run 2026-12-10T1028Z): helper for closures of readers A and B.
A subspace of `ℓ^∞(ℕ, ℝ)` cut out by "tends to 0" (readers A and B define c₀ this way) is isometrically
isomorphic to `C₀(ℕ, ℝ)` (the frozen c₀); ℕ is discrete and `cocompact ℕ = atTop`. -/

open Filter Topology ENNReal
open scoped ZeroAtInfty

namespace Closure.C0AbsorbAB

variable (S : Submodule ℝ (lp (fun _ : ℕ => ℝ) ∞))
  (hS : ∀ f : lp (fun _ : ℕ => ℝ) ∞, f ∈ S ↔ Tendsto (fun n => (f : ℕ → ℝ) n) atTop (𝓝 0))

/-- The linear equivalence between a subspace of ℓ^∞ cut out by `→ 0` and `C₀(ℕ, ℝ)`. -/
noncomputable def linEquiv : S ≃ₗ[ℝ] C₀(ℕ, ℝ) where
  toFun f :=
    { toFun := fun n => (f : lp (fun _ : ℕ => ℝ) ∞) n
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_atTop (α := ℕ)]
        exact (hS _).1 f.2 }
  invFun g := ⟨⟨fun n => g n, by
      refine memℓp_infty ⟨‖g‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (BoundedContinuousFunction.norm_coe_le_norm g.toBCF n).trans_eq
        ZeroAtInftyContinuousMap.norm_toBCF_eq_norm⟩, by
      rw [hS]
      have := g.zero_at_infty'
      rw [cocompact_eq_atTop (α := ℕ)] at this
      exact this
      ⟩
  map_add' f g := by ext n; rfl
  map_smul' c f := by ext n; rfl
  left_inv f := by ext n; rfl
  right_inv g := by ext n; rfl

noncomputable def isoEquiv : S ≃ₗᵢ[ℝ] C₀(ℕ, ℝ) :=
  LinearIsometryEquiv.ofBounds (linEquiv S hS)
    (fun f => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun n => ?_
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (f : lp (fun _ : ℕ => ℝ) ∞) n)
    (fun g => by
      show ‖((linEquiv S hS).symm g : lp (fun _ : ℕ => ℝ) ∞)‖ ≤ ‖g‖
      refine lp.norm_le_of_forall_le (norm_nonneg _) fun n => ?_
      exact (BoundedContinuousFunction.norm_coe_le_norm g.toBCF n).trans_eq
        ZeroAtInftyContinuousMap.norm_toBCF_eq_norm)

end Closure.C0AbsorbAB
