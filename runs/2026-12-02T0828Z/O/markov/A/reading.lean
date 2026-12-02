import Mathlib

/-!
# Blind reading A: O101, nontrivial Markov type forces superreflexivity

Every real Banach space with Markov type `p` for some `p > 1` is superreflexive;
together with the known converse this characterizes superreflexivity; consequently every
real Banach space with nontrivial Markov type admits an equivalent uniformly smooth norm.
The James--Enflo characterization of superreflexivity is also stated as used.

Equivalent norms are functions `X → ℝ` satisfying the norm axioms (not a second
`Norm` instance), compared with the given norm by two positive constants.
-/

namespace ReaderA

open scoped BigOperators

noncomputable section

/-- A finite stationary reversible Markov chain on the finite set `S`: a stochastic
transition matrix `P` and an initial distribution `π` with `π i * P i j = π j * P j i`. -/
structure ReversibleChain (S : Type) [Fintype S] where
  P : Matrix S S ℝ
  π : S → ℝ
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_row_sum : ∀ i, ∑ j, P i j = 1
  π_nonneg : ∀ i, 0 ≤ π i
  π_sum : ∑ i, π i = 1
  reversible : ∀ i j, π i * P i j = π j * P j i

/-- `E ‖f(Z_t) - f(Z_0)‖^p` for the chain started from `π`:
`∑_{i,j} π_i (P^t)_{ij} ‖f j - f i‖^p`, since `P(Z_0 = i, Z_t = j) = π_i (P^t)_{ij}`. -/
def expectedIncrement {S : Type} [Fintype S] [DecidableEq S] (Z : ReversibleChain S)
    {X : Type} [NormedAddCommGroup X] (f : S → X) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ i, ∑ j, Z.π i * (Z.P ^ t) i j * ‖f j - f i‖ ^ p

/-- `X` has Markov type `p > 0` with constant `0 < K < ∞` (`K` real): for every finite
stationary reversible chain, every `f : S → X` and every integer `t ≥ 1`,
`E‖f(Z_t) - f(Z_0)‖^p ≤ K^p t E‖f(Z_1) - f(Z_0)‖^p`. -/
def HasMarkovTypeWith (X : Type) [NormedAddCommGroup X] (p K : ℝ) : Prop :=
  0 < p ∧ 0 < K ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] (Z : ReversibleChain S) (f : S → X) (t : ℕ),
      1 ≤ t → expectedIncrement Z f p t ≤ K ^ p * (t : ℝ) * expectedIncrement Z f p 1

/-- `X` has Markov type `p` (with some constant). -/
def HasMarkovType (X : Type) [NormedAddCommGroup X] (p : ℝ) : Prop :=
  ∃ K : ℝ, HasMarkovTypeWith X p K

/-- Nontrivial Markov type: Markov type `p` for at least one `p > 1`. -/
def HasNontrivialMarkovType (X : Type) [NormedAddCommGroup X] : Prop :=
  ∃ p : ℝ, 1 < p ∧ HasMarkovType X p

/-- `N : X → ℝ` satisfies the axioms of a norm on the real vector space `X`. -/
structure IsNormFun {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (N : X → ℝ) :
    Prop where
  eq_zero_iff : ∀ x, N x = 0 ↔ x = 0
  add_le : ∀ x y, N (x + y) ≤ N x + N y
  smul_eq : ∀ (c : ℝ) (x : X), N (c • x) = |c| * N x

/-- `N` is a norm equivalent to `‖·‖`: `a ‖x‖ ≤ N x ≤ b ‖x‖` for some `a, b > 0`. -/
def IsEquivNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (N : X → ℝ) : Prop :=
  IsNormFun N ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : X, a * ‖x‖ ≤ N x ∧ N x ≤ b * ‖x‖

/-- `N` is uniformly convex: for every `ε ∈ (0,2]` there is `δ > 0` with
`N x, N y ≤ 1, N (x - y) ≥ ε ⟹ N ((x + y)/2) ≤ 1 - δ`. -/
def IsUniformlyConvexNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : X, N x ≤ 1 → N y ≤ 1 → ε ≤ N (x - y) → N ((2 : ℝ)⁻¹ • (x + y)) ≤ 1 - δ

/-- `N` is uniformly smooth (standard definition, not in the excerpt): the modulus of
smoothness `ρ(τ) = sup {(N(x+τy) + N(x-τy))/2 - 1 : N x = N y = 1}` satisfies
`ρ(τ)/τ → 0` as `τ → 0⁺`, written without `sup` and without limits. -/
def IsUniformlySmoothNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
    ∀ x y : X, N x = 1 → N y = 1 → (N (x + τ • y) + N (x - τ • y)) / 2 - 1 ≤ ε * τ

/-- Superreflexive (as the excerpt defines it): admits an equivalent uniformly convex
norm. -/
def Superreflexive (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ N : X → ℝ, IsEquivNorm N ∧ IsUniformlyConvexNorm N

/-- `Y` is finitely representable in `X`: for every finite-dimensional subspace
`E ⊆ Y` and every `η > 0` there is an injective linear `T : E → X` with
`‖T‖ ‖T⁻¹‖ < 1 + η`; the two operator norms are replaced by explicit constants `c, d`
with `‖T x‖ ≤ c ‖x‖`, `‖x‖ ≤ d ‖T x‖`, `c d < 1 + η`. -/
def FinitelyRepresentable (Y X : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ E : Submodule ℝ Y, FiniteDimensional ℝ E → ∀ η : ℝ, 0 < η →
    ∃ T : E →ₗ[ℝ] X, Function.Injective T ∧
      ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c * d < 1 + η ∧
        (∀ x : E, ‖T x‖ ≤ c * ‖x‖) ∧ (∀ x : E, ‖x‖ ≤ d * ‖T x‖)

/-- `Y` is reflexive: the canonical embedding into the bidual is onto. -/
def IsReflexive (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)

/-- Theorem 1.1: every real Banach space with Markov type `p` for at least one `p > 1`
is superreflexive. -/
theorem reading_markov_thm_1_1 (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (h : ∃ p : ℝ, 1 < p ∧ HasMarkovType X p) :
    Superreflexive X := sorry

/-- The characterization (Theorem 1.1 together with the known converse): a real Banach
space has nontrivial Markov type iff it is superreflexive. -/
theorem reading_markov_characterization (X : Type) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    HasNontrivialMarkovType X ↔ Superreflexive X := sorry

/-- Answer to Naor's question: every real Banach space with nontrivial Markov type admits
an equivalent uniformly smooth norm. -/
theorem reading_markov_naor (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (h : HasNontrivialMarkovType X) :
    ∃ N : X → ℝ, IsEquivNorm N ∧ IsUniformlySmoothNorm N := sorry

/-- eq:superreflexive-characterization (James--Enflo), as used: a real Banach space `X`
admits an equivalent uniformly convex norm iff every Banach space finitely representable
in `X` is reflexive. -/
theorem reading_superreflexive_characterization (X : Type) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    (∃ N : X → ℝ, IsEquivNorm N ∧ IsUniformlyConvexNorm N) ↔
      ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
        FinitelyRepresentable Y X → IsReflexive Y := sorry

end

end ReaderA

/-
Ambiguities and choices (reader A).

* Chains. A finite stationary reversible Markov chain is given by a finite type `S`
  (`Fintype`, `DecidableEq` for matrix powers), a row-stochastic matrix `P` and an
  initial distribution `π` with detailed balance `π i P i j = π j P j i`, which is the
  excerpt's definition (stationarity of `π` follows from it). The chain itself is not
  built as a stochastic process: the law of `(Z_0, Z_t)` is `π_i (P^t)_{ij}`, so
  `E‖f(Z_t) - f(Z_0)‖^p = ∑_{i,j} π_i (P^t)_{ij} ‖f j - f i‖^p` (`expectedIncrement`,
  with `P^t` the `t`-th matrix power, `P^1 = P`). `S` ranges over `Type` (universe 0);
  every finite set is in bijection with some `Fin n`, so nothing is lost.

* Markov type `p > 0` with constant `0 < K < ∞`: `K` is a real number with `0 < K`
  (finiteness is automatic); `p` real with `0 < p`; `‖·‖^p` and `K^p` are `Real.rpow`
  with nonnegative bases (no junk); `t` ranges over natural numbers with `1 ≤ t`. "Markov
  type `p` for at least one `p > 1`" / "nontrivial Markov type" is
  `∃ p > 1, ∃ K, HasMarkovTypeWith X p K`.

* Real Banach space: `NormedAddCommGroup X`, `NormedSpace ℝ X`, `CompleteSpace X`, with
  `X : Type` (universe 0).

* Equivalent norm: a function `N : X → ℝ` with the norm axioms (`N x = 0 ↔ x = 0`,
  triangle inequality, absolute homogeneity) and `a ‖x‖ ≤ N x ≤ b ‖x‖` for some
  `a, b > 0` (the excerpt's definition). This avoids a second `Norm` instance on the
  same type.

* Uniformly convex: exactly the excerpt's `ε ∈ (0,2]`, `δ > 0` condition, applied to `N`,
  with `(x+y)/2` written as `(2:ℝ)⁻¹ • (x + y)`.

* Superreflexive: as the excerpt defines it, "admits an equivalent uniformly convex norm"
  (not via finite representability; that equivalence is the separate James--Enflo
  theorem below).

* Uniformly smooth: not defined in the excerpt. Standard definition via the modulus of
  smoothness `ρ_N(τ) = sup{(N(x+τy)+N(x-τy))/2 - 1 : N x = N y = 1}` and
  `lim_{τ→0⁺} ρ_N(τ)/τ = 0`. Written as "for every `ε > 0` there is `τ₀ > 0` such that
  for `0 < τ < τ₀` and all unit vectors `x, y`: `(N(x+τy)+N(x-τy))/2 - 1 ≤ ε τ`", which
  is equivalent and avoids `sSup` and limits. (If `X = 0` the unit sphere is empty and
  the condition is vacuous, which is the standard convention.)

* Finitely representable: `E` ranges over finite-dimensional real subspaces
  (`Submodule ℝ Y` with `FiniteDimensional`), normed by restriction. `‖T‖ ‖T⁻¹‖ < 1 + η`
  for injective linear `T : E → X` (`T⁻¹` defined on `T(E)`) is expressed with
  constants `c, d ≥ 0`, `‖T x‖ ≤ c ‖x‖`, `‖x‖ ≤ d ‖T x‖`, `c d < 1 + η`; this is
  equivalent (take `c = ‖T‖`, `d = ‖T⁻¹‖`; conversely the operator norms are at most
  `c, d`) and avoids operator-norm junk.

* Reflexive: the canonical map `NormedSpace.inclusionInDoubleDual ℝ Y : Y → Y**` is
  surjective.

* eq:superreflexive-characterization: the quantifier "every Banach space finitely
  representable in X" ranges over real Banach spaces `Y : Type` (universe 0). Larger
  universes are not quantified; since reflexivity is separably determined and finite
  representability passes to subspaces, this restriction does not change the meaning.
  The left side is written out (rather than as `Superreflexive X`) to match the display.

* The characterization theorem is the biconditional "nontrivial Markov type ⇔
  superreflexive" for real Banach spaces; Theorem 1.1 is its forward direction; Naor's
  question answer is stated as its own theorem with the conclusion "admits an equivalent
  uniformly smooth norm" (not via the excerpt's remark on Pisier's theorem).
-/
