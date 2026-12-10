import Mathlib

/-!
Blind reading C, run 2026-12-10T1228Z, project isp-hilbert-spaces.
Source: sources/excerpts.tex (abstract, Introduction, Theorem 1.1 and the sentence after it).
Only `import Mathlib`; no other file of the repository was consulted.
-/

open scoped ENNReal

namespace ReaderISPC

/-- The Hilbert space ℓ²(ℕ, ℂ): Mathlib's `lp` over the constant family `fun _ : ℕ => ℂ`
with exponent `2 : ℝ≥0∞`. Its norm, inner product and completeness come from Mathlib's
`lp` instances (`lp.normedAddCommGroup`, `lp.instInnerProductSpace`, `lp.completeSpace`). -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The Hilbert space problem's standard hypotheses: `H` is a type (universe 0, the same
universe as ℓ²) with a complex inner product space structure, which is complete, separable,
and infinite-dimensional (not `FiniteDimensional ℂ H`). -/
def ISP : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H, ∃ M : Submodule ℂ H,
      IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M

/-- Theorem 1.1: there is a bounded operator `T` on ℓ² whose only closed invariant
subspaces are `{0}` and ℓ². Bounded = continuous ℂ-linear; subspace = `Submodule ℂ`;
closed = `IsClosed` in the norm topology; invariant = `∀ x ∈ M, T x ∈ M`. -/
theorem reading_main : ∃ T : L2 →L[ℂ] L2,
    ∀ M : Submodule ℂ L2, IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  sorry

/-- The negative answer to the invariant subspace problem on separable infinite-dimensional
complex Hilbert spaces, as the introduction's first sentence poses it. -/
theorem reading_isp_negative : ¬ ISP := by
  sorry

/-- The operator of Theorem 1.1 can be taken with `‖T‖ ≤ 1`, together with the conclusion
of Theorem 1.1. -/
theorem reading_norm : ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧
    ∀ M : Submodule ℂ L2, IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  sorry

end ReaderISPC

/-!
## Ambiguities and choices

1. ℓ²: `lp (fun _ : ℕ => ℂ) 2` (Mathlib's `ℓ²(ℕ, ℂ)` notation is `scoped` in `lp`, so it is
   spelled out). Complex scalars are fixed by the value type `ℂ`. The exponent `2` is
   `(2 : ℝ≥0∞)`, with the global instance `fact_one_le_two_ennreal` supplying `Fact (1 ≤ 2)`.
2. Bounded operator: `E →L[ℂ] E` (continuous ℂ-linear endomorphism). On a normed space this is
   exactly the bounded linear operators; the operator norm is `‖T‖`. Only ℂ-linearity is used, so
   real-linear operators are excluded (this would make the claim easier).
3. Subspace: `Submodule ℂ E`, i.e. a ℂ-linear subspace (not merely additive). Closed: `IsClosed`
   for the norm topology, which is the Hilbert-space topology. Non-closed subspaces are excluded by
   the `IsClosed` hypothesis, which is required by the source's wording ("closed invariant").
4. Invariant: `∀ x ∈ M, T x ∈ M`, i.e. `T(M) ⊆ M`. Only `T` is involved, not `T*`; invariance under
   both `T` and `T*` would make the claim harder, not easier, so this is the weaker/faithful reading.
5. {0} and the whole space: `⊥` and `⊤` of `Submodule ℂ E`, which are exactly `{0}` and `E`.
   `M ≠ ⊥ ∧ M ≠ ⊤` in `ISP` is the negation of "M = ⊥ ∨ M = ⊤".
6. Hilbert space in `ISP`: `H : Type` (universe 0, the same universe as ℓ²). Restricting `H` to
   `Type` makes `¬ISP` a claim about a counterexample in `Type`; since ℓ² lives in `Type`, the
   source's counterexample is available there, so the restriction does not make the claim easier
   than the source (a counterexample in some universe would be a weaker claim than one in `Type`).
   Given as `NormedAddCommGroup H`, `InnerProductSpace ℂ H` (complex inner product), `CompleteSpace H`.
   Separable: `TopologicalSpace.SeparableSpace H`. Infinite-dimensional: `¬ FiniteDimensional ℂ H`.
   Each of these hypotheses restricts the class of spaces that `ISP` quantifies over; dropping one
   would enlarge the class of candidate counterexamples and so make `¬ISP` easier. We keep all of
   them, as the source requires.
   Note `ISP` is quantified over all such `H` (not one fixed model), so `¬ISP` gives an existence
   claim: there exists some such space with an operator having no nontrivial closed invariant
   subspace. Theorem 1.1 is the concrete witness on ℓ².
7. `ISP` uses instance binders inside `∀`, so the instances are local to each `H`; no `∃`-bound
   structure is used, so no local-instance leakage occurs (cf. the warning about `∃ (H : Type) (_ : …)`).
8. `reading_main` and `reading_norm` are stated literally (no `def`), with the invariance written
   as `∀ x ∈ M, T x ∈ M`. `reading_norm` is the conjunction of `‖T‖ ≤ 1` with the conclusion of
   Theorem 1.1, for the same `T`.
9. "Trivial": `M = ⊥ ∨ M = ⊤` (in Mathlib `⊥` is `{0}` as a submodule). The ambiguity "closed in which
   topology" is resolved as the norm topology, which is the only sensible one on a Banach/Hilbert space.
10. Universe/`Type` for `L2` is `Type` (= `Type 0`), so `L2` lives in the same universe as `ISP`'s `H`.
-/
