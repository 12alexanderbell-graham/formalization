import Mathlib

/-! Target O, run 2026-12-02T1228Z: readers A, B, C of hyper, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1228Z/O/hyper/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T1228Z/O/hyper/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T1228Z/O/hyper/C/reading.lean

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
