import Mathlib

/-!
# Blind reading A of O109: hyperinvariant subspaces and invariant projections

Two sources.

* The backward paper: the hyperinvariant-subspace problem, its negative answer
  (abstract and corollary `cor:direct-algebra`), and items of the construction theorem
  `thm:direct-model`.
* The rotation paper: the weighted rotation `T_f = U f(V)` in the irrational rotation
  algebra `R_θ`, its main theorem `thm:main`, and the abstract.

All definitions below are written from the text; ambiguities and choices are listed in the
comment block at the end of the file.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace ReaderA

/-! ## Operators on a complex Hilbert space -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The commutant `{S}' = {A ∈ B(H) : A S = S A}` of one operator. -/
def commutant (S : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  {A | A * S = S * A}

/-- The commutant of a set of operators. -/
def commutantSet (𝒮 : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {A | ∀ B ∈ 𝒮, A * B = B * A}

/-- A subspace is closed. -/
def IsClosedSubspace (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H)

/-- `A` leaves `M` invariant. -/
def IsInvariantFor (M : Submodule ℂ H) (A : H →L[ℂ] H) : Prop :=
  ∀ x ∈ M, A x ∈ M

/-- A closed subspace is hyperinvariant for `S` if every operator of `{S}'` leaves it
invariant. -/
def IsHyperinvariant (S : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  IsClosedSubspace M ∧ ∀ A ∈ commutant S, IsInvariantFor M A

/-- `S` has no nonzero proper closed hyperinvariant subspace. -/
def NoNontrivialHyperinvariant (S : H →L[ℂ] H) : Prop :=
  ∀ M : Submodule ℂ H, IsHyperinvariant S M → M = ⊥ ∨ M = ⊤

/-- A set of operators is transitive if its only closed common invariant subspaces are
`{0}` and `H`. -/
def IsTransitive (𝒜 : Set (H →L[ℂ] H)) : Prop :=
  ∀ M : Submodule ℂ H, IsClosedSubspace M → (∀ A ∈ 𝒜, IsInvariantFor M A) → M = ⊥ ∨ M = ⊤

/-- `S` is a scalar multiple of the identity. -/
def IsScalar (S : H →L[ℂ] H) : Prop :=
  ∃ c : ℂ, S = c • (1 : H →L[ℂ] H)

/-- The strong operator topology: pointwise norm convergence, i.e. the topology induced by
`A ↦ (x ↦ A x)` into the product topology on `H → H` (each factor with its norm topology). -/
@[instance_reducible] def sot : TopologicalSpace (H →L[ℂ] H) :=
  TopologicalSpace.induced (fun A : H →L[ℂ] H => (⇑A : H → H)) Pi.topologicalSpace

/-- A set of operators is strongly closed: closed in the strong operator topology. -/
def IsStronglyClosed (𝒮 : Set (H →L[ℂ] H)) : Prop :=
  @IsClosed (H →L[ℂ] H) sot 𝒮

/-- A set of operators is a unital complex operator algebra: it is the carrier of a
`ℂ`-subalgebra of `B(H)` (Mathlib subalgebras contain `1`). -/
def IsUnitalComplexOperatorAlgebra (𝒮 : Set (H →L[ℂ] H)) : Prop :=
  ∃ 𝒜 : Subalgebra ℂ (H →L[ℂ] H), (𝒜 : Set (H →L[ℂ] H)) = 𝒮

/-- A proper algebra: not all of `B(H)`. -/
def IsProperSet (𝒮 : Set (H →L[ℂ] H)) : Prop :=
  𝒮 ≠ Set.univ

/-- `p` is an (orthogonal) projection: `p² = p = p*`. -/
def IsProj (p : H →L[ℂ] H) : Prop :=
  p * p = p ∧ star p = p

end Operators

/-- Norm-quasinilpotence `lim_{n → ∞} ‖Sⁿ‖^{1/n} = 0`, written with the index shifted
(`n + 1` for `n : ℕ`) so that no exponent `1/0` occurs; the base is a norm, hence nonnegative,
so `Real.rpow` has no junk here. -/
def NormQuasinilpotent {A : Type*} [NormedRing A] (S : A) : Prop :=
  Tendsto (fun n : ℕ => ‖S ^ (n + 1)‖ ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0)

/-! ## The backward paper: introduction, problem, corollary, abstract -/

/-- Introduction: `S` has no nonzero proper closed hyperinvariant subspace precisely when its
commutant is transitive. -/
theorem reading_intro_noHyperinvariant_iff_transitive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) :
    NoNontrivialHyperinvariant S ↔ IsTransitive (commutant S) := sorry

/-- The hyperinvariant-subspace problem (positive form): every bounded nonscalar operator on
an infinite-dimensional separable complex Hilbert space has a nonzero proper closed
hyperinvariant subspace. -/
def HyperinvariantSubspaceProblem : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ S : H →L[ℂ] H, ¬ IsScalar S →
      ∃ M : Submodule ℂ H, IsHyperinvariant S M ∧ M ≠ ⊥ ∧ M ≠ ⊤

/-- The paper's claim: the hyperinvariant-subspace problem has a negative answer. -/
theorem reading_HSP_negative : ¬ HyperinvariantSubspaceProblem := sorry

/-- Corollary `cor:direct-algebra`, first sentence. -/
theorem reading_cor_sentence1
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ S : H →L[ℂ] H, S ≠ 0 ∧ NormQuasinilpotent S ∧ NoNontrivialHyperinvariant S := sorry

/-- Corollary `cor:direct-algebra`, both sentences (the second sentence speaks of the
commutant of the operator of the first one). -/
theorem reading_cor_full
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ S : H →L[ℂ] H, S ≠ 0 ∧ NormQuasinilpotent S ∧ NoNontrivialHyperinvariant S ∧
      IsProperSet (commutant S) ∧ IsStronglyClosed (commutant S) ∧
      IsUnitalComplexOperatorAlgebra (commutant S) ∧ IsTransitive (commutant S) := sorry

/-- The abstract of the backward paper: a negative answer to the problem, by an operator on
every infinite-dimensional separable complex Hilbert space as in the corollary. -/
theorem reading_backward_abstract :
    ¬ HyperinvariantSubspaceProblem ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
      ∃ S : H →L[ℂ] H, S ≠ 0 ∧ NormQuasinilpotent S ∧ NoNontrivialHyperinvariant S ∧
        IsProperSet (commutant S) ∧ IsStronglyClosed (commutant S) ∧
        IsUnitalComplexOperatorAlgebra (commutant S) ∧ IsTransitive (commutant S) := sorry

/-! ## The backward paper: the construction theorem `thm:direct-model` -/

/-- `K = ℓ²(ℤ)`. -/
abbrev Kspace : Type := lp (fun _ : ℤ => ℂ) 2

/-- The standard orthonormal basis `(e_j)_{j ∈ ℤ}` of `K`. -/
noncomputable def ebasis (j : ℤ) : Kspace := lp.single 2 j (1 : ℂ)

/-- The tail `K_{≥h}`: the closed span of `e_j`, `j ≥ h` (for `h ∈ ℤ`). The values at
`-∞` and `+∞` are `K = ⊤` and `{0} = ⊥`. -/
noncomputable def Ktail (h : ℤ) : Submodule ℂ Kspace :=
  (Submodule.span ℂ {v | ∃ j : ℤ, h ≤ j ∧ v = ebasis j}).topologicalClosure

/-- The tails `K_{≥h}`, `h ∈ ℤ ∪ {-∞, +∞}`. -/
def tails : Set (Submodule ℂ Kspace) :=
  {M | M = ⊤ ∨ M = ⊥ ∨ ∃ h : ℤ, M = Ktail h}

/-- Closed invariant subspaces of an operator on `K`. -/
def closedInvariantSubspaces (T : Kspace →L[ℂ] Kspace) : Set (Submodule ℂ Kspace) :=
  {M | IsClosed (M : Set Kspace) ∧ ∀ v ∈ M, T v ∈ M}

/-- `X = ℤ₂`, the `2`-adic integers. -/
abbrev Xspace : Type := ℤ_[2]

/-- The Borel σ-algebra on `ℤ₂` (completion is irrelevant for `L²`, see the comments). -/
noncomputable instance : MeasurableSpace Xspace := borel Xspace

instance : BorelSpace Xspace := ⟨rfl⟩

/-- Theorem `thm:direct-model`, items 1 and 2 (with the weights and the shifts). -/
theorem reading_direct_model_items_1_2
    (μ : Measure Xspace) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] :
    ∃ (β : ℤ → Xspace → ℝ) (Sx : Xspace → (Kspace →L[ℂ] Kspace))
      (S : Lp Kspace 2 μ →L[ℂ] Lp Kspace 2 μ),
      (∀ j, Measurable (β j)) ∧ (∀ j x, 0 < β j x) ∧
      (∀ x j, Sx x (ebasis j) = ((β j x : ℝ) : ℂ) • ebasis (j + 1)) ∧
      (∀ f : Lp Kspace 2 μ, (S f : Xspace → Kspace) =ᵐ[μ] fun x => Sx x (f x)) ∧
      -- item 1
      (∀ x, closedInvariantSubspaces (Sx x) = tails) ∧
      -- item 2
      S ≠ 0 ∧ ‖S‖ = Real.exp (-10) ∧
      (∀ n : ℕ, 1 ≤ n → ‖S ^ n‖ ≤ Real.exp (-(10 * (((n + 1) ^ 2 / 4 : ℕ) : ℝ)))) := sorry

/-- Theorem `thm:direct-model`, all four items. -/
theorem reading_direct_model_full
    (μ : Measure Xspace) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] :
    ∃ (β : ℤ → Xspace → ℝ) (Sx : Xspace → (Kspace →L[ℂ] Kspace))
      (S : Lp Kspace 2 μ →L[ℂ] Lp Kspace 2 μ)
      (b : ℤ → Xspace → ℝ) (Vx : Xspace → (Kspace →L[ℂ] Kspace))
      (V : Lp Kspace 2 μ →L[ℂ] Lp Kspace 2 μ),
      (∀ j, Measurable (β j)) ∧ (∀ j x, 0 < β j x) ∧
      (∀ x j, Sx x (ebasis j) = ((β j x : ℝ) : ℂ) • ebasis (j + 1)) ∧
      (∀ f : Lp Kspace 2 μ, (S f : Xspace → Kspace) =ᵐ[μ] fun x => Sx x (f x)) ∧
      ‖V‖ ≤ 1 ∧
      -- item 1
      (∀ x, closedInvariantSubspaces (Sx x) = tails) ∧
      -- item 2
      S ≠ 0 ∧ ‖S‖ = Real.exp (-10) ∧
      (∀ n : ℕ, 1 ≤ n → ‖S ^ n‖ ≤ Real.exp (-(10 * (((n + 1) ^ 2 / 4 : ℕ) : ℝ)))) ∧
      -- item 3
      V * S = S * V ∧
      (∀ f : Lp Kspace 2 μ, (fun x => (V f : Xspace → Kspace) (x + 1)) =ᵐ[μ]
        fun x => Vx x (f x)) ∧
      (∀ x j, Vx x (ebasis j) = ((b j x : ℝ) : ℂ) • ebasis (j - 1)) ∧
      (∀ j, Measurable (b j)) ∧ (∀ j x, 0 ≤ b j x ∧ b j x ≤ 1) ∧
      (∃ N : Set Xspace, μ N = 0 ∧ ∀ x ∉ N,
        (∀ j, 0 < b j x) ∧
        (∀ h : ℤ, ((Ktail h).map (Vx x : Kspace →ₗ[ℂ] Kspace)).topologicalClosure
            = Ktail (h - 1)) ∧
        ((⊤ : Submodule ℂ Kspace).map (Vx x : Kspace →ₗ[ℂ] Kspace)).topologicalClosure = ⊤) ∧
      -- item 4
      IsTransitive (H := Lp Kspace 2 μ) ((Algebra.adjoin ℂ
        ({S, V} ∪ {M : Lp Kspace 2 μ →L[ℂ] Lp Kspace 2 μ | ∃ g : Xspace → ℂ,
          Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧
          ∀ f : Lp Kspace 2 μ, (M f : Xspace → Kspace) =ᵐ[μ] fun x => g x • f x}) :
        Subalgebra ℂ (Lp Kspace 2 μ →L[ℂ] Lp Kspace 2 μ)) :
          Set (Lp Kspace 2 μ →L[ℂ] Lp Kspace 2 μ)) := sorry

/-! ## The rotation paper -/

section Rotation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The data `(U, V, ξ)` is (a copy of) the tracial representation of the irrational rotation
algebra with angle `θ`: `U, V` unitary, `VU = e^{2πiθ} UV`, `ξ` a unit vector with
`⟪ξ, U^m V^n ξ⟫ = 0` for `(m, n) ≠ (0, 0)` (so the vector state `τ(x) = ⟪ξ, x ξ⟫` is the
trace, `τ(1) = 1`), and `ξ` is cyclic: the span of the `U^m V^n ξ` is dense. -/
def IsTracialRotationRep (θ : ℝ) (U V : unitary (H →L[ℂ] H)) (ξ : H) : Prop :=
  (V : H →L[ℂ] H) * U = Complex.exp (2 * Real.pi * Complex.I * θ) • ((U : H →L[ℂ] H) * V) ∧
  ‖ξ‖ = 1 ∧
  (∀ m n : ℤ, (m, n) ≠ (0, 0) →
    ⟪ξ, ((U ^ m * V ^ n : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ⟫_ℂ = 0) ∧
  Dense ((Submodule.span ℂ (Set.range fun mn : ℤ × ℤ =>
    ((U ^ mn.1 * V ^ mn.2 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)) : Set H)

/-- `R_θ`, the von Neumann algebra generated by `U, V`, as the double commutant of
`{U, U*, V, V*}` (von Neumann's bicommutant theorem). -/
def rotAlg (U V : unitary (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  commutantSet (commutantSet
    {(U : H →L[ℂ] H), star (U : H →L[ℂ] H), (V : H →L[ℂ] H), star (V : H →L[ℂ] H)})

/-- The trace `τ(x) = ⟪ξ, x ξ⟫` (real part; it is real on projections). -/
noncomputable def traceRe (ξ : H) (x : H →L[ℂ] H) : ℝ :=
  Complex.re ⟪ξ, x ξ⟫_ℂ

/-- `f(V)` by the continuous functional calculus, for a real weight `f` given on `ℂ` (only
its values on the spectrum of `V`, a subset of the unit circle, matter). -/
noncomputable def weightOf (f : ℂ → ℝ) (V : unitary (H →L[ℂ] H)) : H →L[ℂ] H :=
  cfc (fun z : ℂ => ((f z : ℝ) : ℂ)) (V : H →L[ℂ] H)

/-- The weighted rotation `T_f = U f(V)`. -/
noncomputable def Tf (f : ℂ → ℝ) (U V : unitary (H →L[ℂ] H)) : H →L[ℂ] H :=
  (U : H →L[ℂ] H) * weightOf f V

end Rotation

/-- The unit circle `𝕋 ⊆ ℂ`. -/
def circleT : Set ℂ := Metric.sphere (0 : ℂ) 1

/-- `∫_𝕋 log f dm = -∞` for a weight `f` that is nonnegative and continuous on `𝕋`, with `m`
normalized Haar measure, written as `∫ (log f)⁻ dm = +∞` via a lower Lebesgue integral of
`ENNReal.ofReal (- log f)` over the parametrization `t ↦ exp(i t)`, `t ∈ (0, 2π]`. The positive
part of `log f` is bounded, the normalization constant is irrelevant for the value `+∞`, and
the single point where `f = 0` (where `Real.log 0 = 0`) has measure zero. -/
def LogIntegralNegInfty (f : ℂ → ℝ) : Prop :=
  ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
    ENNReal.ofReal (-Real.log (f (Complex.exp ((t : ℂ) * Complex.I)))) = ⊤

/-- Rotation paper, Theorem `thm:main`. -/
theorem reading_rotation_main (θ : ℝ) (hθ : Irrational θ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ f : ℂ → ℝ,
      ContinuousOn f circleT ∧
      Set.MapsTo f circleT (Set.Icc 0 1) ∧
      (∀ z ∈ circleT, f z = 0 ↔ z = 1) ∧
      LogIntegralNegInfty f ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (U V : unitary (H →L[ℂ] H)) (ξ : H), IsTracialRotationRep θ U V ξ →
        ∀ p ∈ rotAlg U V, IsProj p → (1 - p) * Tf f U V * p = 0 → p = 0 ∨ p = 1 := sorry

/-- Rotation paper, abstract, first sentence: a continuous nonnegative weight with exactly one
zero on the circle and logarithmic integral `-∞` such that `T_f` has no nontrivial invariant
projection `p ∈ R_θ` (`0 < τ(p) < 1`, `(1 - p) T_f p = 0`). -/
theorem reading_rotation_abstract_first (θ : ℝ) (hθ : Irrational θ) (h0 : 0 < θ)
    (h1 : θ < 1) :
    ∃ f : ℂ → ℝ,
      ContinuousOn f circleT ∧
      (∀ z ∈ circleT, 0 ≤ f z) ∧
      (∃! z, z ∈ circleT ∧ f z = 0) ∧
      LogIntegralNegInfty f ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (U V : unitary (H →L[ℂ] H)) (ξ : H), IsTracialRotationRep θ U V ξ →
        ¬ ∃ p ∈ rotAlg U V, IsProj p ∧ 0 < traceRe ξ p ∧ traceRe ξ p < 1 ∧
          (1 - p) * Tf f U V * p = 0 := sorry

/-- Rotation paper, abstract, last sentence: the resulting operator `T_f` (for the weight of
the first sentence) is nonzero and norm-quasinilpotent. -/
theorem reading_rotation_abstract_last (θ : ℝ) (hθ : Irrational θ) (h0 : 0 < θ)
    (h1 : θ < 1) :
    ∃ f : ℂ → ℝ,
      ContinuousOn f circleT ∧
      (∀ z ∈ circleT, 0 ≤ f z) ∧
      (∃! z, z ∈ circleT ∧ f z = 0) ∧
      LogIntegralNegInfty f ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (U V : unitary (H →L[ℂ] H)) (ξ : H), IsTracialRotationRep θ U V ξ →
        (¬ ∃ p ∈ rotAlg U V, IsProj p ∧ 0 < traceRe ξ p ∧ traceRe ξ p < 1 ∧
          (1 - p) * Tf f U V * p = 0) ∧
        Tf f U V ≠ 0 ∧ NormQuasinilpotent (Tf f U V) := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A)

General
* Complex Hilbert space: `NormedAddCommGroup H`, `InnerProductSpace ℂ H`, `CompleteSpace H`.
  Separable: `TopologicalSpace.SeparableSpace H`. Infinite-dimensional:
  `¬ FiniteDimensional ℂ H`. Bounded operators: `H →L[ℂ] H`; products are composition.
* Closed subspaces are `Submodule ℂ H` with `IsClosed`; "nonzero proper" is `M ≠ ⊥ ∧ M ≠ ⊤`.
* Commutant: `{A | A * S = S * A}` (the text's `AS = SA`), written by hand rather than
  Mathlib's `Subalgebra.centralizer`. "Unital complex operator algebra" is expressed as "is
  the carrier of some `Subalgebra ℂ (H →L[ℂ] H)`" (Mathlib subalgebras contain `1`), which
  states exactly closure under sums, products, scalars and containing the identity.
* "Proper" algebra: not all of `B(H)` (`≠ Set.univ`).
* Transitive: only closed common invariant subspaces are `⊥` and `⊤`, defined for any set
  of operators (for an algebra this is the text's notion).
* Strong operator topology: the topology induced by `A ↦ ⇑A` into `H → H` with the product
  (pointwise) topology, each factor carrying the norm topology; this is the text's
  "pointwise norm convergence". "Strongly closed" = closed in it. Mathlib's own SOT type
  synonym was not used, to keep the definition visibly the text's.
* Norm-quasinilpotence `lim ‖Sⁿ‖^{1/n} = 0`: written as `Tendsto` of
  `n ↦ ‖S^(n+1)‖ ^ (1/(n+1))` (index shifted by one), so `n = 0` never occurs and there
  is no `1/0`; the limit is asserted to exist and equal `0` (no `limUnder`). The base is a
  norm, so `Real.rpow` is never applied to a negative base.
* Nonscalar: `¬ ∃ c, S = c • 1`.
* The hyperinvariant-subspace problem is a `Prop` quantifying over `H : Type` (universe 0);
  every separable infinite-dimensional Hilbert space is isometric to one in `Type`, so this
  loses nothing. Its negation is `reading_HSP_negative`. The corollary and the reading of the
  abstract's operator part are stated universe-polymorphically or in `Type` respectively.
* Abstract: read as a conjunction of "negative answer" and the existence statement, with the
  second abstract sentence about the commutant of the same operator.
* Corollary: two theorems, the first sentence alone and both sentences together ("Its
  commutant" refers to the operator of the first sentence, so they share the witness).
* An extra theorem records the introduction's equivalence "no nontrivial hyperinvariant
  subspace iff commutant transitive".

Construction theorem `thm:direct-model`
* `K = ℓ²(ℤ)` is `lp (fun _ : ℤ => ℂ) 2`, `e_j = lp.single 2 j 1`. `K_{≥h}` for `h ∈ ℤ` is the
  topological closure of the span of `{e_j : j ≥ h}`; the values at `-∞`, `+∞` are `⊤`, `⊥`;
  the set `tails` is `{⊤, ⊥} ∪ {K_{≥h} : h ∈ ℤ}`.
* `X = ℤ_[2]` with the Borel σ-algebra (declared here as an instance; Mathlib has none on
  `ℤ_[p]`). The completed Haar probability: the theorem is stated for every measure `μ` that
  is an additive Haar measure and a probability measure on the Borel σ-algebra; by uniqueness
  of Haar measure this is the Haar probability. Completing a measure does not change `L²`
  (every completion-measurable function agrees a.e. with a Borel one), so `Lp K 2 μ` is the
  text's `H₀ = L²(X, μ; K)`.
* The weights `β_j : X → (0, ∞)` are measurable and positive everywhere. The fibre shifts
  `S_x` are asked to be bounded operators on `K` for every `x` (needed to speak of their
  closed invariant subspaces "for every x"), determined by `S_x e_j = β_j(x) e_{j+1}`.
  "Define a bounded operator S on H₀" is the existence of `S ∈ B(H₀)` with
  `(S f)(x) = S_x f(x)` for a.e. `x`, for every `f`.
* `θ x = x + 1`, so `(V f)(θ x) = V_x f(x)` is `(V f)(x + 1) = V_x (f x)` for a.e. `x`.
* Item 2: `‖S^n‖ ≤ exp(-10 ⌊(n+1)²/4⌋)` for `n ≥ 1`; the floor of `(n+1)²/4` for natural `n`
  is the natural-number division `(n+1)^2 / 4`, which is exactly the floor (no junk).
* Item 3: "positive on a common conull set; on that set ..." is the existence of a null set
  `N` off which all `b_j(x) > 0` and the closure statements hold. `overline{V_x K_{≥h}}` is the
  topological closure of the image submodule.
* Item 4: the scalar multipliers `M_g`, `g ∈ L^∞(X)`, are the operators `M` with
  `(M f)(x) = g(x) f(x)` a.e. for a bounded measurable `g` (every `L^∞` class has such a
  representative). The unital complex algebra they generate with `S, V` is `Algebra.adjoin ℂ`.
* "Contraction V": `‖V‖ ≤ 1`.

Rotation paper
* Modelling `R_θ`: rather than building one concrete Hilbert space, a predicate
  `IsTracialRotationRep θ U V ξ` on any complex Hilbert space `H`, unitaries `U, V`
  (elements of Mathlib's `unitary (H →L[ℂ] H)`, a group, so `U^m` for `m : ℤ` makes sense),
  and a unit vector `ξ` with: `VU = e^{2πiθ} UV`; `⟪ξ, U^m V^n ξ⟫ = 0` for `(m, n) ≠ (0, 0)`;
  `‖ξ‖ = 1` (`τ(1) = 1`); and `ξ` cyclic (the `U^m V^n ξ` span a dense subspace). Then
  `τ(x) = ⟪ξ, x ξ⟫` is the trace and `(H, ξ)` is unitarily equivalent to the GNS (tracial)
  representation, e.g. `ℓ²(ℤ × ℤ)` with `U δ_{m,n} = δ_{m+1,n}`,
  `V δ_{m,n} = e^{2πiθm} δ_{m,n+1}` (the group-measure-space representation). Cyclicity is
  needed: without it, a direct sum with another representation would add non-trivial
  reducing projections and make the claim false. The theorems quantify over all such data
  (in `Type`) after choosing `f`, which is the text's order (f depends only on θ).
  Mathlib's `VonNeumannAlgebra` structure and its `commutant` exist, but there is no
  "generated by" constructor, so `R_θ` is written as the double commutant of
  `{U, U*, V, V*}`, which is the generated von Neumann algebra by the bicommutant theorem.
* Mathlib's inner product is conjugate-linear in the first slot, so `⟪ξ, x ξ⟫ = ξ* x ξ`.
* `θ` irrational in `(0, 1)`: `Irrational θ ∧ 0 < θ ∧ θ < 1`.
* The weight: `f : ℂ → ℝ`, with all conditions imposed only on the unit circle `𝕋` (sphere
  of radius one): continuity on `𝕋`, values in `[0, 1]` on `𝕋`, and `f⁻¹({0}) = {1}` read
  inside `𝕋` as `∀ z ∈ 𝕋, f z = 0 ↔ z = 1`. Values off `𝕋` are irrelevant.
* `f(V)` is Mathlib's continuous functional calculus `cfc` for the normal element `V`, applied
  to `z ↦ (f z : ℂ)`; since the spectrum of a unitary lies in `𝕋` and `f` is continuous on
  `𝕋`, `cfc` returns the genuine `f(V)` (its junk value `0` only occurs for discontinuous
  functions or non-normal elements). `T_f = U * f(V)`.
* `∫_𝕋 log f dm = -∞` with `log 0 = -∞`: avoiding `Real.log 0 = 0` and the Bochner integral's
  junk value on non-integrable functions, it is written as the lower Lebesgue integral of
  `ENNReal.ofReal (-log f(e^{it}))` over `t ∈ (0, 2π]` being `⊤` (= `+∞`, a genuine value of
  the lower integral, not a junk value). Equivalence: `log f` is bounded above on `𝕋`
  (continuous on a compact set), so `∫ log f = -∞` iff `∫ (log f)⁻ = +∞`; `ofReal` takes the
  negative part; the normalization of `m` (division by the circumference) does not affect
  the value `+∞`; and the single point `z = 1`, where `Real.log 0 = 0` replaces `-∞`, is null.
* Projection: `p * p = p ∧ star p = p` (star = adjoint). "Either 0 or 1": `p = 0 ∨ p = 1`.
* Abstract: "continuous nonnegative circle weight with exactly one zero" (no upper bound one
  there), "no nontrivial invariant projection" read via the introduction as: no projection
  `p ∈ R_θ` with `0 < τ(p) < 1` and `(1 - p) T_f p = 0`, `τ(p)` the real part of `⟪ξ, p ξ⟫`.
  The answer to the Zhu-Fang-Shi question is not stated separately.
* Abstract last sentence: "the resulting operator" is the `T_f` of the abstract's first
  sentence, so it is stated with the same witness `f` together with the first sentence,
  in every tracial representation: `T_f ≠ 0` and `NormQuasinilpotent T_f`.
-/
