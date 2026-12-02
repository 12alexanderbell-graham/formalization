import Mathlib

/-!
# Reader C, target O, item O109 (hyperinvariant subspaces; two papers)

Written only from the excerpts named in the brief:
`hyper/sources/backward.tex` (abstract, introduction, Corollary cor:direct-algebra,
items 1 and 2 of thm:direct-model in part) and `hyper/sources/rotation.tex`
(abstract, introduction, Theorem thm:main).
-/

open Filter Topology MeasureTheory

namespace ReaderC

/-! ## Operators, commutants and topologies -/

/-- Commutant of a set `𝒮` of bounded operators: `{A | A S = S A for all S ∈ 𝒮}`. -/
def setCommutant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (𝒮 : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {A | ∀ S ∈ 𝒮, A * S = S * A}

/-- The commutant `{S}'` of one operator `S`. -/
def commutantOf {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  setCommutant {S}

/-- The strong operator topology: the topology induced by `T ↦ (x ↦ T x)` from
`H →L[ℂ] H` into the product topology on `H → H` (pointwise norm convergence). -/
def sotTop (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    TopologicalSpace (H →L[ℂ] H) :=
  TopologicalSpace.induced (fun T : H →L[ℂ] H => fun x : H => T x) inferInstance

/-- "Strongly closed": closed for the strong operator topology. -/
def IsStronglyClosed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (𝒜 : Set (H →L[ℂ] H)) : Prop :=
  @IsClosed (H →L[ℂ] H) (sotTop H) 𝒜

/-- A closed subspace `K` is invariant for every operator in `𝒜`. -/
def IsClosedInvariantFor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (𝒜 : Set (H →L[ℂ] H)) (K : Submodule ℂ H) : Prop :=
  IsClosed (K : Set H) ∧ ∀ T ∈ 𝒜, ∀ x ∈ K, T x ∈ K

/-- A closed subspace is hyperinvariant for `S` if it is invariant for the commutant `{S}'`. -/
def IsClosedHyperinvariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Submodule ℂ H) (S : H →L[ℂ] H) : Prop :=
  IsClosedInvariantFor (commutantOf S) K

/-- Transitive: the only closed common invariant subspaces are `⊥` and `⊤`. -/
def IsTransitiveAlg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (𝒜 : Set (H →L[ℂ] H)) : Prop :=
  ∀ K : Submodule ℂ H, IsClosedInvariantFor 𝒜 K → K = ⊥ ∨ K = ⊤

/-- A unital complex operator algebra: contains `1`, closed under sums, products and
complex scalar multiples (the set is taken as given, no closure is added). -/
def IsUnitalComplexAlg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (𝒜 : Set (H →L[ℂ] H)) : Prop :=
  (1 : H →L[ℂ] H) ∈ 𝒜 ∧
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A + B ∈ 𝒜 ∧ A * B ∈ 𝒜) ∧
    (∀ c : ℂ, ∀ A ∈ 𝒜, c • A ∈ 𝒜)

/-- Norm-quasinilpotent: `lim_{n→∞} ‖Sⁿ‖^(1/n) = 0`. The index runs over `n + 1`
(i.e. `n ≥ 1`); the term `n = 0` is omitted because `‖S⁰‖^(1/0)` is not
meaningful in the text and `1/0 = 0` in Lean would make it the junk value `1`. -/
def IsNormQuasinilpotent {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : H →L[ℂ] H) : Prop :=
  Tendsto (fun n : ℕ => ‖S ^ (n + 1)‖ ^ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0)

/-- Infinite-dimensional and separable complex Hilbert space. -/
def SepInfDimHilb (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Prop :=
  TopologicalSpace.SeparableSpace E ∧ ¬ FiniteDimensional ℂ E

/-- The hyperinvariant-subspace problem: every bounded nonscalar operator on every
infinite-dimensional separable complex Hilbert space has a nonzero proper closed
hyperinvariant subspace. -/
def HyperinvariantSubspaceProblem : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
    SepInfDimHilb E → ∀ S : E →L[ℂ] E, (¬ ∃ c : ℂ, S = c • (1 : E →L[ℂ] E)) →
      ∃ K : Submodule ℂ E, K ≠ ⊥ ∧ K ≠ ⊤ ∧ IsClosedHyperinvariant K S

/-! ## The backward paper: abstract and Corollary -/

/-- The abstract, first sentence (as a statement about the constructed operator):
on every infinite-dimensional separable complex Hilbert space there is a nonzero bounded
norm-quasinilpotent operator with no nonzero proper closed hyperinvariant subspace. -/
theorem reading_backward_abstract_1 :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
      SepInfDimHilb E → ∃ S : E →L[ℂ] E, S ≠ 0 ∧ IsNormQuasinilpotent S ∧
        ∀ K : Submodule ℂ E, IsClosedHyperinvariant K S → K = ⊥ ∨ K = ⊤ := by
  sorry

/-- The abstract, second sentence: the commutant of that operator is a proper strongly
closed unital transitive complex operator algebra. -/
theorem reading_backward_abstract_2 :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
      SepInfDimHilb E → ∃ S : E →L[ℂ] E, S ≠ 0 ∧ IsNormQuasinilpotent S ∧
        commutantOf S ≠ Set.univ ∧ IsStronglyClosed (commutantOf S) ∧
        IsUnitalComplexAlg (commutantOf S) ∧ IsTransitiveAlg (commutantOf S) := by
  sorry

/-- Corollary cor:direct-algebra, first sentence. -/
theorem reading_backward_cor_sentence_1 :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
      SepInfDimHilb E → ∃ S : E →L[ℂ] E, S ≠ 0 ∧ IsNormQuasinilpotent S ∧
        ∀ K : Submodule ℂ E, IsClosedHyperinvariant K S → K = ⊥ ∨ K = ⊤ := by
  sorry

/-- Corollary cor:direct-algebra, second sentence. -/
theorem reading_backward_cor_sentence_2 :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
      SepInfDimHilb E → ∃ S : E →L[ℂ] E, S ≠ 0 ∧ IsNormQuasinilpotent S ∧
        commutantOf S ≠ Set.univ ∧ IsStronglyClosed (commutantOf S) ∧
        IsUnitalComplexAlg (commutantOf S) ∧ IsTransitiveAlg (commutantOf S) := by
  sorry

/-- Negative answer to the hyperinvariant-subspace problem, as the backward paper claims. -/
theorem reading_HIP_negation : ¬ HyperinvariantSubspaceProblem := by
  sorry

/-- Item 2 of thm:direct-model, in the form that can be stated without the construction:
if `S` is nonzero, has norm `exp(-10)` and satisfies the power bound
`‖Sⁿ‖ ≤ exp(-10 ⌊(n+1)²/4⌋)` for `n ≥ 1`, then it is norm-quasinilpotent.
The natural-number division `(n+1)^2 / 4` is floor division, so it is not junk.
The construction of `S` on `L²(ℤ₂, μ; ℓ²(ℤ))` is NOT formalized here. -/
theorem reading_backward_model_item2_consequence :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (S : E →L[ℂ] E), S ≠ 0 → ‖S‖ = Real.exp (-10) →
      (∀ n : ℕ, 1 ≤ n → ‖S ^ n‖ ≤ Real.exp (-10 * (((n + 1) ^ 2 / 4 : ℕ) : ℝ))) →
      IsNormQuasinilpotent S := by
  sorry

/-! ## The rotation paper -/

/-- Integer power of a unitary `U`, with `U⁻¹ = star U`. -/
noncomputable def intPowU {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H →L[ℂ] H) (m : ℤ) : H →L[ℂ] H :=
  if 0 ≤ m then U ^ m.toNat else (star U) ^ (-m).toNat

/-- The defining relations of the rotation pair: `U`, `V` unitary and `V U = e^{2πiθ} U V`. -/
def RotationRel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (θ : ℝ) (U V : H →L[ℂ] H) : Prop :=
  star U * U = 1 ∧ U * star U = 1 ∧ star V * V = 1 ∧ V * star V = 1 ∧
    V * U = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) • (U * V)

/-- The von Neumann algebra generated by a set: the double commutant. -/
def vNGen {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U V : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  setCommutant (setCommutant {U, V})

/-- `τ` is a tracial state on `𝒜`: linear on `𝒜`, `τ(1) = 1`, tracial, and positive
(`τ(x*x)` is a nonnegative real for `x ∈ 𝒜`). Normality and faithfulness are not included. -/
def IsTraceOn {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (𝒜 : Set (H →L[ℂ] H)) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  (∀ x ∈ 𝒜, ∀ y ∈ 𝒜, τ (x * y) = τ (y * x)) ∧ τ 1 = 1 ∧
    (∀ x ∈ 𝒜, ∀ y ∈ 𝒜, τ (x + y) = τ x + τ y) ∧
    (∀ c : ℂ, ∀ x ∈ 𝒜, τ (c • x) = c * τ x) ∧
    (∀ x ∈ 𝒜, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0)

/-- The rotation model: `U, V` satisfy the rotation relations, and `τ` is a tracial state on
`R_θ = {U, V}''` with `τ(U^m V^n) = 0` for `(m, n) ≠ (0, 0)`. -/
def IsRotationModel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (θ : ℝ) (U V : H →L[ℂ] H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  RotationRel θ U V ∧ IsTraceOn (vNGen U V) τ ∧
    ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → τ (intPowU U m * intPowU V n) = 0

/-- Projections in `B(H)`. -/
def IsProjOp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : H →L[ℂ] H) : Prop :=
  star p = p ∧ p * p = p

/-- `T_f = U f(V)` for a function `f` on the circle (continuous functional calculus). -/
noncomputable def weightedRotOp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : ℂ → ℝ) (U V : H →L[ℂ] H) : H →L[ℂ] H :=
  U * cfc (fun z : ℂ => (f z : ℂ)) V

/-- The unit circle `𝕋`. -/
def circleSet : Set ℂ := Metric.sphere (0 : ℂ) 1

/-- `-log` extended to `ENNReal`: `-log x` for `x ≠ 0` in `[0, 1]`, and `⊤` at `x = 0`
(this avoids the Lean value `Real.log 0 = 0`). Values are used only on `[0, 1]`. -/
noncomputable def negLogEN (x : ℝ) : ENNReal :=
  if x = 0 then ⊤ else ENNReal.ofReal (-Real.log x)

/-- `∫ log f dm = -∞` for the normalized Haar measure `m` on `𝕋`, written through the
parametrization `t ↦ e^{it}` on `[0, 2π]`. Since `-log f ≥ 0` (as `f ≤ 1`), the integral
of `log f` is `-∞` exactly when the lower integral of `-log f` is `⊤`; positive finite
normalization does not change `⊤`, so the unnormalized integral is used. -/
noncomputable def LogIntegralNegInf (f : ℂ → ℝ) : Prop :=
  ∫⁻ t in Set.Icc (0 : ℝ) (2 * Real.pi), negLogEN (f (Complex.exp ((t : ℂ) * Complex.I))) = ⊤

/-- The projection statement of thm:main: every projection `p ∈ R_θ` with `(1 - p) T_f p = 0`
is `0` or `1`, for every rotation model on every complex Hilbert space. -/
def RotProjectionClause (θ : ℝ) (f : ℂ → ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U V : E →L[ℂ] E) (τ : (E →L[ℂ] E) → ℂ), IsRotationModel θ U V τ →
    ∀ p ∈ vNGen U V, IsProjOp p →
      (1 - p) * weightedRotOp f U V * p = 0 → p = 0 ∨ p = 1

/-- thm:main, continuity of the weight. -/
theorem reading_rot_continuity :
    ∀ θ : ℝ, Irrational θ → θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ f : ℂ → ℝ, ContinuousOn f circleSet ∧ RotProjectionClause θ f := by
  sorry

/-- thm:main, values in `[0, 1]`. -/
theorem reading_rot_values :
    ∀ θ : ℝ, Irrational θ → θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ f : ℂ → ℝ, (∀ z ∈ circleSet, 0 ≤ f z ∧ f z ≤ 1) ∧ RotProjectionClause θ f := by
  sorry

/-- thm:main, `f⁻¹({0}) = {1}` on the circle. -/
theorem reading_rot_zero_set :
    ∀ θ : ℝ, Irrational θ → θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ f : ℂ → ℝ, (∀ z ∈ circleSet, (f z = 0 ↔ z = 1)) ∧ RotProjectionClause θ f := by
  sorry

/-- thm:main, `∫ log f dm = -∞`. -/
theorem reading_rot_log_integral :
    ∀ θ : ℝ, Irrational θ → θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ f : ℂ → ℝ, LogIntegralNegInf f ∧ RotProjectionClause θ f := by
  sorry

/-- thm:main, the projection statement alone. -/
theorem reading_rot_projection :
    ∀ θ : ℝ, Irrational θ → θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ f : ℂ → ℝ, RotProjectionClause θ f := by
  sorry

/-- thm:main, all conditions for one weight at once. -/
theorem reading_rot_joint :
    ∀ θ : ℝ, Irrational θ → θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ f : ℂ → ℝ, ContinuousOn f circleSet ∧ (∀ z ∈ circleSet, 0 ≤ f z ∧ f z ≤ 1) ∧
        (∀ z ∈ circleSet, (f z = 0 ↔ z = 1)) ∧ LogIntegralNegInf f ∧
        RotProjectionClause θ f := by
  sorry

/-- Last sentence of the rotation abstract: the operator is nonzero and norm-quasinilpotent,
for every rotation model on a separable infinite-dimensional Hilbert space. -/
theorem reading_rot_abstract_last :
    ∀ θ : ℝ, Irrational θ → θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ f : ℂ → ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (U V : E →L[ℂ] E) (τ : (E →L[ℂ] E) → ℂ), SepInfDimHilb E → IsRotationModel θ U V τ →
        weightedRotOp f U V ≠ 0 ∧ IsNormQuasinilpotent (weightedRotOp f U V) := by
  sorry

/-! ## Comment block: ambiguities and choices

Hyper (backward paper):
* Hilbert spaces are `Type`-valued, complex, complete. "Separable infinite-dimensional" is
  `SepInfDimHilb`: `TopologicalSpace.SeparableSpace E` and `¬ FiniteDimensional ℂ E`.
* "Closed" for a subspace is `IsClosed (K : Set E)`. `K = ⊥` is the zero subspace and
  `K = ⊤` is the whole space. Hyperinvariant means invariant under `commutantOf S = {S}'`.
* "Transitive" is `IsTransitiveAlg`: the only closed common invariant subspaces are `⊥`, `⊤`.
  The text's sentence "S has no nonzero proper closed hyperinvariant subspace precisely when
  its commutant is transitive" is only partly formalized: I did not state that equivalence.
* "Strongly closed": `IsStronglyClosed` uses the induced topology `sotTop` (pointwise
  norm convergence); the text says "strong operator topology is pointwise norm convergence".
* "Unital complex operator algebra": `IsUnitalComplexAlg` is a membership predicate, not a
  `Subalgebra`, because the commutant is a subset closed under the operations; it does not
  add that the commutant is the algebra generated by anything.
* "Norm-quasinilpotent" is the limit of the `(n+1)`-th roots (reciprocal exponent) of
  `‖S^(n+1)‖` tending to zero; the index `n = 0` is dropped.
  Real power with nonnegative base is used; no negative base occurs.
* "Proper" commutant: `commutantOf S ≠ Set.univ`.
* The hyperinvariant-subspace problem `HyperinvariantSubspaceProblem` quantifies over
  all separable infinite-dimensional complex Hilbert spaces and all nonscalar bounded `S`.
  The negation is stated as `¬ HyperinvariantSubspaceProblem`. The paper's abstract and the
  corollary give the negation via a specific operator; this is the consequence, not the proof.
* Corollary sentences 1 and 2 are stated with the same `∃ S`-form as in the paper (the
  second sentence says "its commutant"), and the abstract is stated as two theorems.
  The paper's sentences are not separate statements about different operators.
* Items of thm:direct-model: item 2 is stated only as a consequence on an arbitrary operator
  (the construction on `L²(Z₂, μ; ℓ²(ℤ))` with weights, `V`, `K_tail`, and the fibrewise
  statement of item 1 is NOT formalized: it needs Haar measure on the 2-adic integers and
  the weighted shifts on fibers; item 3 and item 4 are not stated).
* `Ktail` (the closed span of `e_j`, `j ≥ h`) is not formalized, because item 1 is not.

Rotation (rotation paper):
* `R_θ` is modeled as `{U, V}''` (double commutant) on a concrete complex Hilbert space;
  this is the von Neumann algebra generated by `U, V` (it contains `1`). No isomorphism with
  the hyperfinite II₁ factor is formalized; the claim that it is a II₁ factor is absent.
* The trace `τ` is a function `(H →L H) → ℂ` with the tracial-state axioms restricted to
  `R_θ`. Normality and faithfulness are omitted. The conditions `τ(U^m V^n) = 0` for
  `(m, n) ≠ (0, 0)` are stated with integer powers (`intPowU`, using `star U` as the inverse).
  Together with `τ(1) = 1` they are the defining trace conditions of the text.
* `T_f = U f(V)` is `weightedRotOp`, with `f(V) = cfc (f ∘ coe) V` (continuous functional
  calculus). `cfc` is only meaningful for `f` continuous on the spectrum of `V`; this is
  ensured by `ContinuousOn f circleSet` (the spectrum of a unitary lies on the circle), but
  the theorems above do not hypothesize that continuity inside the projection clause
  for every `f`.
* The projection statement: "every projection `p ∈ R_θ` with `(1-p) T_f p = 0` is `0` or `1`",
  as a clause quantified over all rotation models on all complex Hilbert spaces
  (`RotProjectionClause`). The paper states it for the concrete model; the model-independence
  is my reading of "in the associated hyperfinite type II₁ factor". Projections are
  `star p = p ∧ p * p = p`.
* `f : ℂ → ℝ` is used; only its restriction to the circle matters. Values outside the circle
  are irrelevant to the statements but are not restricted.
* The weight condition `f⁻¹({0}) = {1}` is stated on the circle: `∀ z ∈ 𝕋, f z = 0 ↔ z = 1`.
* `∫ log f dm = −∞`: `LogIntegralNegInf` uses `negLogEN`: `-log f` is `⊤` at zero values
  (so `Real.log 0 = 0` is avoided) and `ofReal (-log x)` otherwise. The integral is over
  `t ∈ [0, 2π]` with `e^{it}`, unnormalized; `⊤` is invariant under normalization.
* The abstract's last sentence is stated for "every rotation model on a separable
  infinite-dimensional Hilbert space" (`reading_rot_abstract_last`), since the paper's
  operator lives in the hyperfinite II₁ factor's concrete representation.
* Not formalized: the paper's construction of `R_θ` as group-measure-space and the proof
  that `R_θ` is a II₁ factor; the Fuglede–Kadison determinant `Δ(f(V))` (it is the
  `exp(∫ log|f|)`, which here is replaced by the log-integral clause).
-/

end ReaderC
