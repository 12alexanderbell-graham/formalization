import Mathlib

/-!
# Algebraic closures and their automorphism groups across universes (piece (u5), general tool)

Run 2026-12-25T2027Z, for piece (u5) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.
For `c : k₀ ≃+* k` (any universes) and an algebraic closure `K` of `k`, Mathlib's `IsAlgClosure.equivOfEquiv` gives
`acK c K : AlgebraicClosure k₀ ≃+* K` over `c` (`acK_alg`); conjugation by it is **`autE`**:
`(K ≃ₐ[k] K) ≃* (AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀)` (`autE_apply`). This is the `K`-part of the
lowering of reader B's data `(k, X, f, K)`; the `σ` of reader B's claims moves along `autE`.
-/

namespace UnivAlgClosureLower

noncomputable section

variable {k₀ k : Type*} [Field k₀] [Field k] (c : k₀ ≃+* k) (K : Type*) [Field K] [Algebra k K] [IsAlgClosure k K]

/-- `AlgebraicClosure k₀ ≃+* K` over `c`. -/
def acK : AlgebraicClosure k₀ ≃+* K := IsAlgClosure.equivOfEquiv (AlgebraicClosure k₀) K c

theorem acK_alg (a : k₀) : acK c K (algebraMap k₀ (AlgebraicClosure k₀) a) = algebraMap k K (c a) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ c a

theorem acK_symm_alg (a : k) : (acK c K).symm (algebraMap k K a) = algebraMap k₀ (AlgebraicClosure k₀) (c.symm a) := by
  rw [RingEquiv.symm_apply_eq, acK_alg, RingEquiv.apply_symm_apply]

/-- Conjugation of a `k`-automorphism of `K` to a `k₀`-automorphism of `AlgebraicClosure k₀`. -/
def autLow (σ : K ≃ₐ[k] K) : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀ :=
  AlgEquiv.ofRingEquiv (f := (acK c K).trans (σ.toRingEquiv.trans (acK c K).symm)) (fun a => by
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, acK_alg,
      AlgEquiv.commutes, acK_symm_alg, RingEquiv.symm_apply_apply])

/-- And back. -/
def autUp (τ : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀) : K ≃ₐ[k] K :=
  AlgEquiv.ofRingEquiv (f := (acK c K).symm.trans (τ.toRingEquiv.trans (acK c K))) (fun a => by
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, acK_symm_alg,
      AlgEquiv.commutes, acK_alg, RingEquiv.apply_symm_apply])

/-- **`Aut_k(K) ≃* Aut_{k₀}(k₀̄)`, conjugation by `acK`.** -/
def autE : (K ≃ₐ[k] K) ≃* (AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀) where
  toFun := autLow c K
  invFun := autUp c K
  left_inv σ := by ext x; simp [autLow, autUp]
  right_inv τ := by ext x; simp [autLow, autUp]
  map_mul' σ τ := by ext x; simp [autLow]

theorem autE_apply (σ : K ≃ₐ[k] K) (x : AlgebraicClosure k₀) :
    autE c K σ x = (acK c K).symm (σ (acK c K x)) := rfl

end

end UnivAlgClosureLower
