import Mathlib

/-!
Blind reading A of "A counterexample to the invariant subspace problem on ℓ²"
(abstract, introduction up to Theorem 1.1 and the sentence after it).
All definitions below are written from the source text and the standard meaning of the words.
-/

namespace ReaderISPA

universe u

/-- `ℓ² = ℓ²(ℕ, ℂ)`: square-summable complex sequences indexed by `ℕ`, as Mathlib's `lp` space with
exponent `2`. (Mathlib's scoped notation `ℓ²(ℕ, ℂ)` unfolds to exactly this term.) It carries
Mathlib's `ℓ²` norm, inner product (`lp.instInnerProductSpace`) and completeness (`lp.completeSpace`). -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

-- Sanity checks: `L2` carries Mathlib's complex inner-product-space and completeness instances.
noncomputable example : InnerProductSpace ℂ L2 := inferInstance
example : CompleteSpace L2 := inferInstance

/-- A subspace `M` of a complex vector space is *invariant* under `T` when `T(M) ⊆ M`. -/
def IsInvariant {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∀ x ∈ M, T x ∈ M

/-- `M` is a *closed invariant subspace* of `T`: a `ℂ`-linear subspace, closed in the norm topology
of `H`, with `T(M) ⊆ M`. -/
def IsClosedInvariantSubspace {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ IsInvariant T M

/-- `T` has a *non-trivial* closed invariant subspace: one other than `{0}` (`⊥`) and the whole
space (`⊤`). -/
def HasNontrivialClosedInvariantSubspace {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) : Prop :=
  ∃ M : Submodule ℂ H, IsClosedInvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤

/-- The invariant subspace problem as the introduction's first sentence poses it, read as the
affirmative statement: every bounded linear operator on a separable infinite-dimensional complex
Hilbert space has a closed invariant subspace other than `{0}` and the whole space.
The space is any type `H` in universe `u` with a complex inner product space structure that is
complete (Hilbert), separable (`TopologicalSpace.SeparableSpace`) and not finite-dimensional. -/
def InvariantSubspaceProblem : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H, HasNontrivialClosedInvariantSubspace T

/-- Theorem 1.1: there is a bounded operator `T` on `ℓ²` whose only closed invariant subspaces are
`{0}` and `ℓ²`. "Only" is read as an equivalence (the converse direction is trivially true). -/
theorem reading_main :
    ∃ T : L2 →L[ℂ] L2, ∀ M : Submodule ℂ L2,
      IsClosedInvariantSubspace T M ↔ (M = ⊥ ∨ M = ⊤) := sorry

/-- The negative answer to the invariant subspace problem (stated in every universe). -/
theorem reading_isp_negative : ¬ InvariantSubspaceProblem.{u} := sorry

/-- Theorem 1.1 together with `‖T‖ ≤ 1` (the sentence after the theorem). -/
theorem reading_norm :
    ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧ ∀ M : Submodule ℂ L2,
      IsClosedInvariantSubspace T M ↔ (M = ⊥ ∨ M = ⊤) := sorry

end ReaderISPA

/-!
## Ambiguities and choices

* **ℓ²**: `lp (fun _ : ℕ => ℂ) 2` (Mathlib's `ℓ²(ℕ, ℂ)`), exactly the source's "ℓ² = ℓ²(ℕ, ℂ)":
  complex scalars, index set ℕ, Mathlib's ℓ²-norm. Real scalars would make the claim a different
  (and for the ISP easier/known) problem — real operators like rotations need not have
  eigenvectors; we use ℂ throughout, so this is not an issue. Its topology is the norm topology.
* **Bounded operator**: `L2 →L[ℂ] L2`, a continuous ℂ-linear map (for linear maps between normed
  spaces continuity = boundedness). ℂ-linearity, not just ℝ-linearity: an ℝ-linear operator has
  fewer ℂ-subspaces to worry about but ℂ-subspaces need not be ℝ-invariant, so the reading with ℂ is
  the source's; a merely additive or discontinuous map is excluded.
* **Subspace**: `Submodule ℂ L2` (ℂ-linear subspace), with closedness `IsClosed (M : Set L2)` in
  the norm topology. Not dropping "closed": a non-closed condition would range over more subspaces
  (dense non-closed invariant subspaces always exist, e.g. the span of the orbit of a vector), which
  would make Theorem 1.1 false/stronger, and for item 2 would make the ISP trivially true, so the
  negation harder; keeping "closed" is the source's meaning. Not requiring closedness in a weaker
  topology.
* **Invariant**: `∀ x ∈ M, T x ∈ M` (T(M) ⊆ M), invariance under T only — not under T and T*
  (reducing subspaces), which would make "no non-trivial one" a weaker claim than the source's.
* **{0} and the whole space**: `⊥` and `⊤` in the lattice `Submodule ℂ L2`.
* **"whose only closed invariant subspaces are {0} and ℓ²"**: stated as an iff for every
  `M : Submodule ℂ L2`. The ← direction is trivial (⊥ and ⊤ are closed and invariant), so this is
  equivalent to the bare implication; the iff is the more literal reading of "only … are".
* **Hilbert space (item 2)**: a type `H` with `[NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]` — a complete complex inner-product space. Instance arguments are bound by `∀`
  (not `∃`), so they do not leak as local instances elsewhere.
* **Separable**: `TopologicalSpace.SeparableSpace H` for the norm topology. Dropping it would put
  more spaces in the ∀, so the negation would only need a counterexample in a larger class
  (easier in form). In fact a non-separable space always has one — the closed span of the orbit
  {Tⁿx} of any x ≠ 0 is separable, hence proper — but we keep the hypothesis as the source states.
* **Infinite-dimensional**: `¬ FiniteDimensional ℂ H`. Allowing finite dimension would make the
  negation trivially easier (in dimension 1 every operator's only subspaces are ⊥, ⊤; this is why
  the source excludes it). Including it as a hypothesis is the source's meaning. Note `ℂ`-dimension, not `ℝ`.
* **Universe**: `InvariantSubspaceProblem` is universe-polymorphic (`H : Type u`), and the claim
  `¬ InvariantSubspaceProblem.{u}` is stated for an arbitrary universe `u`; it is not restricted to a
  small universe where the counterexample could be special. (Mathematically every separable
  infinite-dimensional complex Hilbert space is unitarily equivalent to ℓ², so the universe does not
  change the content; a proof in universe `u` would use `ULift` of `ℓ²` or similar.)
* **The ISP as a Prop**: the "problem asks whether every … has …"; we define the affirmative
  answer as the `Prop` and the paper's claim as its negation.
* **‖T‖ ≤ 1**: Mathlib's operator norm on `L2 →L[ℂ] L2`, conjoined with the full conclusion of
  Theorem 1.1 for the same `T`.
* Not formalized: the construction (norm limit of `\hat T_n` extending nilpotent `T_n`), the
  remarks about Banach spaces (Enflo, Read, Argyros–Haydon) and Lomonosov; they are context, not
  claims of the result.
-/
