import Mathlib

namespace ReaderISPB

universe u

/-- ℓ²(ℕ, ℂ) as Mathlib's `lp` space with exponent 2 (`Fact (1 ≤ 2)` instance exists). -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- `M` is a closed (in the norm topology of the ambient space) ℂ-linear subspace of `E`
invariant under `T`. -/
def IsClosedInvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (M : Submodule ℂ E) : Prop :=
  IsClosed (M : Set E) ∧ ∀ x ∈ M, T x ∈ M

/-- Invariant subspace problem (existence version): every bounded operator on every separable
infinite-dimensional complex Hilbert space has a closed invariant subspace other than ⊥ and ⊤. -/
def InvariantSubspaceProblem : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (_ : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H),
    ∃ M : Submodule ℂ H, IsClosedInvariant T M ∧ M ≠ ⊥ ∧ M ≠ ⊤

/-- Theorem 1.1. -/
theorem reading_main :
    ∃ T : L2 →L[ℂ] L2, ∀ M : Submodule ℂ L2,
      IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := sorry

/-- Negative answer to the invariant subspace problem (in universe 0). -/
theorem reading_isp_negative : ¬ InvariantSubspaceProblem.{0} := sorry

/-- The operator can be taken with ‖T‖ ≤ 1. -/
theorem reading_norm :
    ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧ ∀ M : Submodule ℂ L2,
      IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := sorry

/-
Choices and ambiguities.

* ℓ²: `lp (fun _ : ℕ => ℂ) 2`, Mathlib's ℓ² of complex sequences indexed by ℕ, matching
  ℓ²(ℕ, ℂ). Complex scalars (real scalars would change the problem; ℂ is what the source says). Its Hilbert structure (InnerProductSpace ℂ,
  CompleteSpace) is provided by Mathlib's instances, norm topology.
* Bounded operator: continuous ℂ-linear map `L2 →L[ℂ] L2` (equivalent to bounded linear).
* Subspace: `Submodule ℂ` (ℂ-linear, not merely additive or ℝ-linear). Closed: `IsClosed` in the
  norm topology of ℓ² (not weak topology, not just "closure of range" type notions); dropping
  closedness would make the claim false (e.g. span of a cyclic vector orbit), so it cannot
  help. Weak-closed would be equivalent for subspaces anyway.
* Invariant: T x ∈ M for all x ∈ M, only under T (not T and T*), which is the weaker hypothesis
  on M, so the conclusion is the stronger statement.
* {0} = ⊥, whole space = ⊤ as submodules. Conclusion `M = ⊥ ∨ M = ⊤`.
* ISP: the "problem" is read as the statement that every operator has a nontrivial closed
  invariant subspace (`InvariantSubspaceProblem`, a Prop); claim is its negation.
  The Hilbert space is a type `H : Type u` with `NormedAddCommGroup`, `InnerProductSpace ℂ`,
  `CompleteSpace`, `SeparableSpace` (norm topology), `¬ FiniteDimensional ℂ H` (infinite-
  dimensional as a vector space; for a Hilbert space this is the same as infinite Hilbert dimension). The instances are binders of the ∀, not existentials, so no instance
  shadowing. ¬ISP is stated at universe 0, which contains ℓ² and every separable Hilbert
  space up to isometric isomorphism; quantifying over fewer types makes ¬ISP.{0} formally the
  weaker-looking negation, but every separable infinite-dimensional Hilbert space is
  unitarily equivalent to ℓ², which lives in Type 0, so it is equivalent to ¬ISP.{u} for any u.
  Dimension finite is excluded (there every operator has an eigenvector, and ISP fails for
  dim ≤ 1 trivially), hence the infinite-dimensionality hypothesis is needed so the negation is not trivially true.
* Nontrivial: M ≠ ⊥ ∧ M ≠ ⊤.
* ‖T‖ ≤ 1: operator norm (`ContinuousLinearMap` norm instance) on ℓ².
-/

end ReaderISPB
