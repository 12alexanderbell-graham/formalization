import Mathlib

open Filter Topology MeasureTheory

namespace ReaderB

set_option warn.classDefReducibility false

/-! Reader B, O109: hyperinvariant subspaces (backward paper) and invariant projections (rotation paper). -/

/-! ## Part 1: operator-theoretic notions (only a normed space over C is needed for the definitions) -/

section Basic

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The commutant `{S}' = {A | A S = S A}` as a set of bounded operators. -/
def commutant (S : H →L[ℂ] H) : Set (H →L[ℂ] H) := {A | A * S = S * A}

/-- The commutant as a unital complex subalgebra (Mathlib's centralizer of `{S}`). -/
def commutantAlg (S : H →L[ℂ] H) : Subalgebra ℂ (H →L[ℂ] H) := Subalgebra.centralizer ℂ {S}

/-- Every operator of `𝒜` leaves the submodule `K` invariant. -/
def InvariantUnder (𝒜 : Set (H →L[ℂ] H)) (K : Submodule ℂ H) : Prop :=
  ∀ A ∈ 𝒜, ∀ x ∈ K, A x ∈ K

/-- A closed subspace invariant under every operator of the commutant. -/
def IsHyperinvariant (S : H →L[ℂ] H) (K : Submodule ℂ H) : Prop :=
  IsClosed (K : Set H) ∧ InvariantUnder (commutant S) K

/-- `S` has no nonzero proper closed hyperinvariant subspace. -/
def NoHyperinvariant (S : H →L[ℂ] H) : Prop :=
  ∀ K : Submodule ℂ H, IsHyperinvariant S K → K = ⊥ ∨ K = ⊤

/-- Transitive: the only closed common invariant subspaces are `{0}` and `H`. -/
def IsTransitive (𝒜 : Set (H →L[ℂ] H)) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → InvariantUnder 𝒜 K → K = ⊥ ∨ K = ⊤

/-- Strong operator topology: pointwise norm convergence, i.e. the topology induced by `T ↦ (T x)_x`
into the product of copies of `H` with the norm topology. -/
def sot : TopologicalSpace (H →L[ℂ] H) :=
  TopologicalSpace.induced (fun T : H →L[ℂ] H => fun x : H => T x) Pi.topologicalSpace

/-- Closed in the strong operator topology. -/
def IsSOTClosed (𝒜 : Set (H →L[ℂ] H)) : Prop := @IsClosed _ sot 𝒜

/-- `lim ‖Sⁿ‖^(1/n) = 0`, written along `n ↦ n+1` so that `n = 0` never occurs
(a limit at `atTop` ignores finitely many terms, so this is the same statement).
Bases are norms, hence nonnegative, so the real power is the honest one. -/
def IsNormQuasinilpotent (S : H →L[ℂ] H) : Prop :=
  Tendsto (fun n : ℕ => ‖S ^ (n + 1)‖ ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0)

/-- Not a scalar multiple of the identity. -/
def IsNonscalar (S : H →L[ℂ] H) : Prop := ∀ c : ℂ, S ≠ c • (1 : H →L[ℂ] H)

/-- The two descriptions of the commutant agree. -/
theorem commutantAlg_carrier (S : H →L[ℂ] H) :
    (commutantAlg S : Set (H →L[ℂ] H)) = commutant S := by
  ext A
  simp [commutantAlg, commutant, Set.mem_centralizer_iff, eq_comm]

end Basic

/-- The hyperinvariant-subspace problem: every bounded nonscalar operator on an
infinite-dimensional separable complex Hilbert space has a nonzero proper closed hyperinvariant
subspace.  (Hilbert spaces range over `Type`, universe zero; every separable space lives there.) -/
def HyperinvariantSubspaceProblem : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ S : H →L[ℂ] H, IsNonscalar S →
      ∃ K : Submodule ℂ H, IsHyperinvariant S K ∧ K ≠ ⊥ ∧ K ≠ ⊤

section Backward

/-- Introduction: `S` has no nonzero proper closed hyperinvariant subspace precisely when its
commutant is transitive. -/
theorem reading_noHyper_iff_transitive {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : H →L[ℂ] H) : NoHyperinvariant S ↔ IsTransitive (commutant S) := sorry

/-- Corollary, first sentence. -/
theorem reading_backward_cor_sentence1 (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ S : H →L[ℂ] H, S ≠ 0 ∧ IsNormQuasinilpotent S ∧ NoHyperinvariant S := sorry

/-- Corollary, second sentence.  "Its commutant" refers to the operator of the first sentence, so
the operator is existentially quantified again with the first sentence's properties. -/
theorem reading_backward_cor_sentence2 (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ S : H →L[ℂ] H, (S ≠ 0 ∧ IsNormQuasinilpotent S ∧ NoHyperinvariant S) ∧
      commutantAlg S ≠ ⊤ ∧ IsSOTClosed (commutantAlg S : Set (H →L[ℂ] H)) ∧
      IsTransitive (commutantAlg S : Set (H →L[ℂ] H)) := sorry

/-- Abstract, as one theorem: a nonzero bounded norm-quasinilpotent operator with no nonzero proper
closed hyperinvariant subspace on every infinite-dimensional separable complex Hilbert space. -/
theorem reading_backward_abstract_construction (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ S : H →L[ℂ] H, S ≠ 0 ∧ IsNormQuasinilpotent S ∧ NoHyperinvariant S := sorry

/-- Abstract, second sentence: its commutant is a proper strongly closed unital transitive complex
operator algebra. -/
theorem reading_backward_abstract_commutant (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ S : H →L[ℂ] H, (S ≠ 0 ∧ IsNormQuasinilpotent S ∧ NoHyperinvariant S) ∧
      commutantAlg S ≠ ⊤ ∧ IsSOTClosed (commutantAlg S : Set (H →L[ℂ] H)) ∧
      IsTransitive (commutantAlg S : Set (H →L[ℂ] H)) := sorry

/-- Abstract, first clause: the answer to the hyperinvariant-subspace problem is negative. -/
theorem reading_backward_negative_answer : ¬ HyperinvariantSubspaceProblem := sorry

/-- The explicit power bound implies norm-quasinilpotence. -/
theorem reading_power_bound_implies_quasinilpotent {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (S : H →L[ℂ] H)
    (h : ∀ n : ℕ, 1 ≤ n → ‖S ^ n‖ ≤ Real.exp (-10 * (⌊((n : ℝ) + 1) ^ 2 / 4⌋₊ : ℝ))) :
    IsNormQuasinilpotent S := sorry

end Backward

/-! ## Part 2: the construction theorem (items 1 to 4) -/

section DirectModel

/-- `K = ℓ²(ℤ)`. -/
noncomputable abbrev KK := lp (fun _ : ℤ => ℂ) 2

/-- The basis vector `e_j`. -/
noncomputable def ee (j : ℤ) : KK := lp.single 2 j (1 : ℂ)

/-- `K_{≥h}`: closed span of `e_j`, `j ≥ h`.  The two extreme tails are `⊤` (for `-∞`) and `⊥`
(for `+∞`), which is why they are written as `⊤`, `⊥` below. -/
noncomputable def tail (h : ℤ) : Submodule ℂ KK :=
  (Submodule.span ℂ {v : KK | ∃ j : ℤ, h ≤ j ∧ v = ee j}).topologicalClosure

/-- The 2-adic integers. -/
abbrev XX := ℤ_[2]

noncomputable instance : MeasurableSpace XX := borel XX
instance : BorelSpace XX := ⟨rfl⟩

/-- Bounded measurable scalar multipliers `M_g` on `L²(X, μ; K)`, as the set of operators that act
a.e. as multiplication by some bounded measurable `g`. -/
def multipliers (μ : Measure XX) : Set (Lp KK 2 μ →L[ℂ] Lp KK 2 μ) :=
  {T | ∃ g : XX → ℂ, Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧
    ∀ f : Lp KK 2 μ, ∀ᵐ x ∂μ, (T f : XX → KK) x = g x • (f : XX → KK) x}

/-- Theorem `thm:direct-model`, items 1 to 4 for one and the same data.  `X = ℤ_[2]` carries its
Borel structure and an additive Haar probability measure `μ` (Haar measure is unique, so this is the
paper's `μ`, up to completion, which does not change `L²` classes).  `θ x = x + 1`. -/
theorem reading_direct_model (μ : Measure XX) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] :
    ∃ (β : ℤ → XX → ℝ) (Sx : XX → (KK →L[ℂ] KK)) (S : Lp KK 2 μ →L[ℂ] Lp KK 2 μ)
      (b : ℤ → XX → ℝ) (Vx : XX → (KK →L[ℂ] KK)) (V : Lp KK 2 μ →L[ℂ] Lp KK 2 μ) (N : Set XX),
      -- the weights and the bounded operator S
      (∀ j, Measurable (β j)) ∧ (∀ j x, 0 < β j x) ∧
      (∀ x j, Sx x (ee j) = (β j x : ℂ) • ee (j + 1)) ∧
      (∀ f : Lp KK 2 μ, ∀ᵐ x ∂μ, (S f : XX → KK) x = Sx x ((f : XX → KK) x)) ∧
      -- item 1
      (∀ x (M : Submodule ℂ KK), (IsClosed (M : Set KK) ∧ InvariantUnder {Sx x} M) ↔
        (M = ⊥ ∨ M = ⊤ ∨ ∃ h : ℤ, M = tail h)) ∧
      -- item 2
      (S ≠ 0 ∧ ‖S‖ = Real.exp (-10) ∧
        ∀ n : ℕ, 1 ≤ n → ‖S ^ n‖ ≤ Real.exp (-10 * (⌊((n : ℝ) + 1) ^ 2 / 4⌋₊ : ℝ))) ∧
      -- item 3
      ‖V‖ ≤ 1 ∧ V * S = S * V ∧
      (∀ j, Measurable (b j)) ∧ (∀ j x, 0 ≤ b j x ∧ b j x ≤ 1) ∧
      (∀ x j, Vx x (ee j) = (b j x : ℂ) • ee (j - 1)) ∧
      (∀ f : Lp KK 2 μ, ∀ᵐ x ∂μ, (V f : XX → KK) (x + 1) = Vx x ((f : XX → KK) x)) ∧
      μ Nᶜ = 0 ∧ (∀ x ∈ N, ∀ j, 0 < b j x) ∧
      (∀ x ∈ N, (∀ h : ℤ, ((tail h).map (Vx x : KK →ₗ[ℂ] KK)).topologicalClosure = tail (h - 1)) ∧
        (LinearMap.range (Vx x : KK →ₗ[ℂ] KK)).topologicalClosure = ⊤) ∧
      -- item 4
      IsTransitive ((Algebra.adjoin ℂ ({S, V} ∪ multipliers μ) :
        Subalgebra ℂ (Lp KK 2 μ →L[ℂ] Lp KK 2 μ)) : Set (Lp KK 2 μ →L[ℂ] Lp KK 2 μ)) := sorry

end DirectModel

/-! ## Part 3: the rotation paper -/

section Rotation

/-- `e^{2π i t}`. -/
noncomputable def circ (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The von Neumann algebra generated by `U, V`: the double commutant of `{U, U*, V, V*}`.
(Mathlib has `VonNeumannAlgebra H` and `.commutant`; a generated algebra is not packaged there, so
the double commutant is written out with `Set.centralizer`.) -/
def genAlg (U V : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  Set.centralizer (Set.centralizer {U, star U, V, star V})

/-- A tracial representation of `R_θ`: unitaries `U, V` with `V U = e^{2π i θ} U V`, and a unit
vector `Ω` (the GNS vector) with `τ(x) = ⟨Ω, xΩ⟩` satisfying `τ(1) = 1`, `τ(Uᵐ Vⁿ) = 0` for
`(m,n) ≠ (0,0)`, `τ` tracial on the generated algebra `M`, and `Ω` cyclic for `M` (so `M` is the
GNS representation of the trace and `R_θ = M`).  Faithfulness and normality of `τ` are automatic
for a vector state that is tracial and cyclic. -/
structure RotationData (θ : ℝ) where
  U : unitary (H →L[ℂ] H)
  V : unitary (H →L[ℂ] H)
  Ω : H
  norm_Ω : ‖Ω‖ = 1
  comm : (V : H →L[ℂ] H) * (U : H →L[ℂ] H) = circ θ • ((U : H →L[ℂ] H) * (V : H →L[ℂ] H))
  trace_zero : ∀ m n : ℤ, (m, n) ≠ ((0 : ℤ), (0 : ℤ)) →
    inner ℂ Ω ((((U ^ m * V ^ n : unitary (H →L[ℂ] H))) : H →L[ℂ] H) Ω) = 0
  tracial : ∀ x ∈ genAlg H (U : H →L[ℂ] H) (V : H →L[ℂ] H),
    ∀ y ∈ genAlg H (U : H →L[ℂ] H) (V : H →L[ℂ] H),
      inner ℂ Ω ((x * y) Ω) = inner ℂ Ω ((y * x) Ω)
  cyclic : (Submodule.span ℂ {v : H | ∃ x ∈ genAlg H (U : H →L[ℂ] H) (V : H →L[ℂ] H), v = x Ω}
    ).topologicalClosure = ⊤

variable {H}

/-- The algebra `R_θ` of a representation. -/
def RotationData.M {θ : ℝ} (D : RotationData H θ) : Set (H →L[ℂ] H) :=
  genAlg H (D.U : H →L[ℂ] H) (D.V : H →L[ℂ] H)

/-- `T_f = U f(V)`, with `f(V)` the continuous functional calculus of the unitary (hence normal) `V`
for the real function `f` on `ℂ` (only its values on the spectrum, a subset of the circle,
matter). -/
noncomputable def RotationData.Tf {θ : ℝ} (D : RotationData H θ) (f : ℂ → ℝ) : H →L[ℂ] H :=
  (D.U : H →L[ℂ] H) * cfc (fun z : ℂ => ((f z : ℝ) : ℂ)) (D.V : H →L[ℂ] H)

/-- A projection of `R_θ` (self-adjoint idempotent in `M`) with `(1 - p) T_f p = 0` is `0` or `1`,
in every tracial representation. -/
def NoInvariantProjection (θ : ℝ) (f : ℂ → ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : RotationData H θ), ∀ p ∈ D.M, IsSelfAdjoint p → p * p = p →
      (1 - p) * D.Tf f * p = 0 → p = 0 ∨ p = 1

/-- Non-vacuity: for irrational `θ` a tracial representation exists (the concrete one is the
group-measure-space representation on `ℓ²(ℤ²)` or `ℓ²(ℤ, L²(𝕋))`). -/
theorem reading_rotation_data_exists (θ : ℝ) (hθ : Irrational θ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Nonempty (RotationData H θ) := sorry

/-- The text: this algebra is a factor (trivial centre).  Hyperfiniteness and type II₁ are not
stated (no Mathlib notion). -/
theorem reading_rotation_factor (θ : ℝ) (hθ : Irrational θ) (D : RotationData H θ) :
    ∀ z ∈ D.M, (∀ x ∈ D.M, z * x = x * z) → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H) := sorry

/-- Main Theorem, with every condition on `f` written out.  `f : ℂ → ℝ` is read on the unit circle
`sphere 0 1` only.  `∫ log f dm = -∞` is stated as: `-log f ≥ 0` has infinite lower integral over
`t ∈ (0,1)` (the open interval excludes `t = 0`, i.e. the only zero `z = 1`, so `Real.log 0 = 0`
never occurs; since `f ≤ 1`, `log f ≤ 0` and the integral of `log f` is `-∞` exactly when the
integral of `-log f` is `+∞`). `m` is the pushforward of Lebesgue measure on `(0,1)` by
`t ↦ e^{2π i t}`. -/
theorem reading_rotation_main (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hirr : Irrational θ) :
    ∃ f : ℂ → ℝ,
      ContinuousOn f (Metric.sphere (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ∈ Set.Icc (0 : ℝ) 1) ∧
      {z ∈ Metric.sphere (0 : ℂ) 1 | f z = 0} = {1} ∧
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (-Real.log (f (circ t)))) = ⊤ ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (D : RotationData H θ), ∀ p ∈ D.M, IsSelfAdjoint p → p * p = p →
          (1 - p) * (D.Tf f) * p = 0 → p = 0 ∨ p = 1 := sorry

/-- The same weight conditions, packaged. -/
def GoodWeight (f : ℂ → ℝ) : Prop :=
  ContinuousOn f (Metric.sphere (0 : ℂ) 1) ∧
  (∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ∈ Set.Icc (0 : ℝ) 1) ∧
  {z ∈ Metric.sphere (0 : ℂ) 1 | f z = 0} = {1} ∧
  (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (-Real.log (f (circ t)))) = ⊤

/-- Abstract, last sentence: the resulting operator `T_f` (for the `f` of the main theorem) is
nonzero and norm-quasinilpotent. -/
theorem reading_rotation_abstract_last (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hirr : Irrational θ) :
    ∃ f : ℂ → ℝ, GoodWeight f ∧ NoInvariantProjection θ f ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (D : RotationData H θ), D.Tf f ≠ 0 ∧ IsNormQuasinilpotent (D.Tf f) := sorry

/-- Abstract, the answer to the Zhu-Fang-Shi question: `f` nonzero almost everywhere, `|f|`
nonconstant, determinant zero (`∫ log |f| = -∞`), yet no nontrivial affiliated invariant
projection. (The text's `f` is a different quantifier pattern: for each angle some such `f`.) -/
theorem reading_rotation_abstract_zfs (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hirr : Irrational θ) :
    ∃ f : ℂ → ℝ, GoodWeight f ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), f (circ t) ≠ 0) ∧
      (¬ ∃ c : ℝ, ∀ z ∈ Metric.sphere (0 : ℂ) 1, |f z| = c) ∧
      NoInvariantProjection θ f := sorry

end Rotation

end ReaderB

/-
AMBIGUITIES AND CHOICES (reader B, hyper)

Hilbert spaces: all in `Type` (universe 0); separable = `TopologicalSpace.SeparableSpace`;
infinite-dimensional = `¬ FiniteDimensional ℂ H`. Definitions use only `NormedSpace ℂ H`; the
theorems add the Hilbert structure (inner product, completeness).

Operators: `H →L[ℂ] H`. Commutant `{A | A * S = S * A}` as a set, and also as `Subalgebra.centralizer`
(equality proved as `commutantAlg_carrier`). "Unital complex operator algebra" is modelled by
`Subalgebra ℂ`, which contains 1 by definition. "Proper" = different from the whole `B(H)` (`≠ ⊤`);
the text does not say more; this is the weakest sensible reading (nonzero is not asked).

Hyperinvariant: closed submodule invariant under all of the commutant. Transitive: only closed
invariant submodules are `⊥`, `⊤`; no assumption that the algebra is closed.

Strong operator topology: induced from the product of norm topologies via `T ↦ (T x)_x`;
"strongly closed" = closed for that topology (`IsSOTClosed`, `@IsClosed _ sot`). No nets or filters
needed.

Norm-quasinilpotence: `Tendsto (fun n => ‖S^(n+1)‖ ^ (1/(n+1))) atTop (𝓝 0)`, real powers with
nonnegative bases. The shift avoids `n = 0`, where `1/(0:ℝ) = 0` in Lean and `x^0 = 1`; the limit is
unaffected because finitely many terms do not change a limit at `atTop`.

HIP as a `def`: nonscalar means `∀ c, S ≠ c • 1`. Its negation as the paper claims it is
`¬ HyperinvariantSubspaceProblem`; I did not unfold it to an existential, `reading_backward_cor_*`
give the explicit counterexample (nonzero and quasinilpotent implies nonscalar, since a scalar
quasinilpotent operator is zero).

Corollary sentence 2 says "Its commutant": the same operator as sentence 1, so my statement
re-asserts the sentence-1 properties together with the commutant properties (existential over S).

Rotation algebra: no concrete model is built. `RotationData` is a predicate (structure) on any
(H, U, V, Ω): unitaries in the unitary group of B(H), `V U = e^{2πiθ} U V`, unit vector `Ω` with
`⟨Ω, UᵐVⁿ Ω⟩ = 0` off `(0,0)` (integer powers via the group `unitary`), trace property
`⟨Ω, xyΩ⟩ = ⟨Ω, yxΩ⟩` on the generated algebra, and cyclicity. `R_θ` is the double commutant of
`{U, U*, V, V*}` (Mathlib has `VonNeumannAlgebra` with `centralizer_centralizer'`, but no
"generated by" constructor; I wrote `Set.centralizer` twice). The text's `τ` is not otherwise
specified; I take it to be the vector state of the GNS vector (cyclic, tracial, hence faithful normal).
Such data are all unitarily equivalent to the concrete `ℓ²(ℤ²)` model, so quantifying over all of
them is the same as the concrete model; `reading_rotation_data_exists` rules out vacuity. The
projections are `p ∈ M`, `IsSelfAdjoint p`, `p * p = p`. The "affiliated invariant subspace"
formulation is only used through the projection form `(1-p) T_f p = 0`, as the text itself does.
`0 < τ(p) < 1` is replaced by `p ≠ 0, 1` (by faithfulness of the trace these are equivalent), which
is how the Theorem states it.

`T_f = U f(V)` uses `cfc` (continuous functional calculus) of the unitary `V` for
`z ↦ (f z : ℂ)`; junk would occur only if `V` were not normal or `f` not continuous on the spectrum;
`f` is continuous on the circle, and the spectrum of a unitary lies on the circle. `f` is a function
on all of `ℂ`, constrained only on the unit circle (any continuous function on the circle extends,
by Tietze).

Logarithmic integral: `m` is Haar measure on the circle, written as Lebesgue measure on `(0,1)`
pushed along `t ↦ e^{2πit}`. "∫ log f = -∞" is `∫⁻ ofReal (-log f) = ⊤` over the open interval
`(0,1)` (the endpoint corresponds to `z = 1`, the only zero, a null set), where `f > 0` so
`Real.log` is never evaluated at 0; `ofReal` is exact since `f ≤ 1` gives `-log f ≥ 0`.
No ⊤/⊥ quantity occurs elsewhere.

Direct model theorem: `X = ℤ_[2]` (with `borel` measurable structure that I declared as an instance),
`μ` an arbitrary additive Haar probability measure (unique); completion ignored (not needed for
`L²`). `H₀ = Lp KK 2 μ` Bochner `L²`. `S` is given by `S_x e_j = β_j(x) e_{j+1}`: `S_x` is
the unique bounded operator with that action on the basis; I state it as an existentially
quantified bounded `S_x` with that action, and `S` as the bounded operator acting a.e. as `S_x`.
Item 1: "closed invariant subspaces of `S_x` are exactly the tails" is written as an `↔`, with the tails
`h = ±∞` as `⊤` and `⊥`. Item 3 includes `‖V‖ ≤ 1` (contraction) and `(Vf)(x+1) = V_x f(x)` a.e.;
"positive on a common conull set" is `N` with `μ Nᶜ = 0`. Item 4: the unital algebra generated by
`S`, `V` and all bounded measurable multipliers (`Algebra.adjoin`, unital). I did not state
that `S` is bounded separately beyond it being an element of `→L[ℂ]`. The real power in the
bound uses `⌊(n+1)²/4⌋₊` on reals (nonnegative, so `Nat.floor` is exact); no ℕ subtraction.
`h - 1` and `j - 1` are on ℤ.
-/
