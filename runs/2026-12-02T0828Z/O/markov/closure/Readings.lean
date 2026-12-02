import Mathlib

/-! Target O, run 2026-12-02T0828Z: readers A, B, C of markov, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0828Z/O/markov/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0828Z/O/markov/B/reading.lean

namespace ReaderB

universe u

/-! ### Markov chains and Markov type -/

/-- A finite stationary reversible Markov chain on the state set `Fin n`: a transition matrix `P`
(nonnegative entries, rows summing to one), an initial distribution `π`, and detailed balance
`π i * P i j = π j * P j i`. (Detailed balance implies `π P = π`, i.e. stationarity.) -/
structure ReversibleChain (n : ℕ) where
  P : Matrix (Fin n) (Fin n) ℝ
  π : Fin n → ℝ
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_row : ∀ i, ∑ j, P i j = 1
  π_nonneg : ∀ i, 0 ≤ π i
  π_sum : ∑ i, π i = 1
  reversible : ∀ i j, π i * P i j = π j * P j i

/-- `E ‖f(Z_t) - f(Z_0)‖^p` for the chain started from `π`:
`∑_i ∑_j π_i (P^t)_{ij} ‖f j - f i‖^p`. -/
noncomputable def expDist {n : ℕ} {X : Type u} [NormedAddCommGroup X]
    (C : ReversibleChain n) (f : Fin n → X) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ i, ∑ j, C.π i * (C.P ^ t) i j * ‖f j - f i‖ ^ p

/-- `X` has Markov type `p` with constant `K`: `0 < p`, `0 < K`, and for every finite stationary
reversible chain, every `f : S → X` and every integer `t ≥ 1`,
`E‖f(Z_t) - f(Z_0)‖^p ≤ K^p t E‖f(Z_1) - f(Z_0)‖^p`. -/
def HasMarkovType (X : Type u) [NormedAddCommGroup X] (p K : ℝ) : Prop :=
  0 < p ∧ 0 < K ∧ ∀ (n : ℕ) (C : ReversibleChain n) (f : Fin n → X) (t : ℕ), 1 ≤ t →
    expDist C f p t ≤ K ^ p * (t : ℝ) * expDist C f p 1

/-- Nontrivial Markov type: Markov type `p` for some `p > 1`, with some constant `K`. -/
def NontrivialMarkovType (X : Type u) [NormedAddCommGroup X] : Prop :=
  ∃ p K : ℝ, 1 < p ∧ HasMarkovType X p K

/-! ### Equivalent norms, uniform convexity, uniform smoothness -/

/-- `N : X → ℝ` is a norm on the real vector space `X` (seminorm axioms plus definiteness). -/
structure IsNormFn {X : Type u} [AddCommGroup X] [Module ℝ X] (N : X → ℝ) : Prop where
  triangle : ∀ x y, N (x + y) ≤ N x + N y
  homog : ∀ (c : ℝ) x, N (c • x) = |c| * N x
  definite : ∀ x, N x = 0 → x = 0

/-- `N` is equivalent to the given norm `‖·‖` of `X`: `a ‖x‖ ≤ N x ≤ b ‖x‖` for some `a, b > 0`. -/
def IsEquivNorm {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (N : X → ℝ) : Prop :=
  IsNormFn N ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x, a * ‖x‖ ≤ N x ∧ N x ≤ b * ‖x‖

/-- The norm `N` is uniformly convex: for every `ε ∈ (0,2]` there is `δ > 0` with
`N x, N y ≤ 1`, `N (x - y) ≥ ε` ⟹ `N ((x+y)/2) ≤ 1 - δ`. -/
def IsUniformlyConvexNorm {X : Type u} [AddCommGroup X] [Module ℝ X] (N : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X,
    N x ≤ 1 → N y ≤ 1 → ε ≤ N (x - y) → N ((1 / 2 : ℝ) • (x + y)) ≤ 1 - δ

/-- The norm `N` is uniformly smooth (standard definition: the modulus of smoothness
`ρ(τ) = sup {(N(x+τy) + N(x-τy))/2 - 1 : N x = N y = 1}` satisfies `ρ(τ)/τ → 0` as `τ → 0`),
written without a supremum: for each `ε > 0` there is `δ > 0` such that for all `0 < τ < δ` and
all `x, y` of `N`-norm one, `(N (x+τy) + N (x-τy))/2 ≤ 1 + ε τ`. -/
def IsUniformlySmoothNorm {X : Type u} [AddCommGroup X] [Module ℝ X] (N : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → τ < δ → ∀ x y : X,
    N x = 1 → N y = 1 → (N (x + τ • y) + N (x - τ • y)) / 2 ≤ 1 + ε * τ

/-- A real Banach space is superreflexive if it admits an equivalent uniformly convex norm. -/
def Superreflexive (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ N : X → ℝ, IsEquivNorm N ∧ IsUniformlyConvexNorm N

/-! ### Reflexive and finitely representable spaces -/

/-- Reflexive: the canonical embedding into the bidual is surjective. -/
def IsReflexiveSpace (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)

/-- `Y` is finitely representable in `X`: for every finite-dimensional subspace `E ⊆ Y` and every
`η > 0` there is an injective linear `T : E → X` with `‖T‖ ‖T⁻¹‖ < 1 + η`. Written without operator
norms: there are `0 < m ≤ M` with `M < (1+η) m` and `m ‖e‖ ≤ ‖T e‖ ≤ M ‖e‖` for all `e ∈ E`
(equivalent: take `M = ‖T‖`, `m = ‖T⁻¹‖⁻¹`; conversely `‖T‖ ‖T⁻¹‖ ≤ M/m`). -/
def FinitelyRepresentable (Y X : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ E : Submodule ℝ Y, FiniteDimensional ℝ E → ∀ η : ℝ, 0 < η →
    ∃ T : E →ₗ[ℝ] X, Function.Injective T ∧ ∃ m M : ℝ, 0 < m ∧ M < (1 + η) * m ∧
      ∀ e : E, m * ‖e‖ ≤ ‖T e‖ ∧ ‖T e‖ ≤ M * ‖e‖

/-! ### The theorems -/

/-- Theorem 1.1: a real Banach space with Markov type `p` for at least one `p > 1` is
superreflexive. -/
theorem reading_markov_thm1_1 (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (p K : ℝ) (hp : 1 < p) (h : HasMarkovType X p K) :
    Superreflexive X := sorry

/-- The characterization: nontrivial Markov type is equivalent to superreflexivity
(Theorem 1.1 together with the known converse). -/
theorem reading_markov_characterization (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] : NontrivialMarkovType X ↔ Superreflexive X := sorry

/-- Answer to Naor's question: nontrivial Markov type implies an equivalent uniformly smooth norm. -/
theorem reading_markov_naor (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (h : NontrivialMarkovType X) :
    ∃ N : X → ℝ, IsEquivNorm N ∧ IsUniformlyConvexNorm N ∧ IsUniformlySmoothNorm N := sorry

/-- Naor's question, literally: only the smoothness conclusion. -/
theorem reading_markov_naor_smooth (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (h : NontrivialMarkovType X) :
    ∃ N : X → ℝ, IsEquivNorm N ∧ IsUniformlySmoothNorm N := sorry

/-- The James--Enflo characterization (eq:superreflexive-characterization). -/
theorem reading_markov_james_enflo (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    Superreflexive X ↔
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
        FinitelyRepresentable Y X → IsReflexiveSpace Y := sorry

/-
AMBIGUITIES AND CHOICES.
* State space `S` is `Fin n` for every `n : ℕ` (every finite set is in bijection with some `Fin n`, and
  the inequality is invariant under relabelling; `∑ π = 1` forces `n ≥ 1`). The chain is given by `P`
  and `π` only; `E‖f(Z_t) - f(Z_0)‖^p = ∑_i ∑_j π_i (P^t)_{ij} ‖f j - f i‖^p`, with matrix power `P^t`
  (`t : ℕ`, `t ≥ 1` hypothesis; no ℕ subtraction). Stationarity (`πP = π`) follows from detailed balance
  plus row sums one; I include only detailed balance as the text does ("stationary and reversible if ...").
* `‖·‖ ^ p` is `Real.rpow` with nonnegative base and `p > 0` (part of `HasMarkovType`), no junk.
* Markov type with constant `K`: `K ^ p` with `K > 0`, so rpow is of a positive base; `t` cast to ℝ.
* "Markov type p for at least one p > 1": `NontrivialMarkovType` (some `K` too). The remark "every normed
  space has Markov type 1" explains why `p > 1` is called nontrivial; the theorem uses `p > 1`.
* Equivalent norm: a function `N : X → ℝ` with the norm axioms (`IsNormFn`: triangle, homogeneity over ℝ,
  definiteness; nonnegativity follows) together with `a‖x‖ ≤ N x ≤ b‖x‖`, as in the text. Since
  equivalence gives completeness automatically no further axiom is needed. Superreflexivity quantifies
  over such `N` (no second `NormedAddCommGroup` instance, which would clash with the existing one).
* Uniform convexity: literal translation of the displayed implication; "(x+y)/2" as `(1/2)•(x+y)`.
* Uniform smoothness: the excerpt does not define it. I use the standard (Lindenstrauss--Tzafriri)
  `lim_{τ→0} ρ(τ)/τ = 0`, with `ρ` the modulus of smoothness over `N x = N y = 1`, rewritten
  sup-free as an ε–δ inequality (sup over a possibly empty set avoided; for `X = 0` it is vacuous).
  Standard alternative (Fréchet differentiability of the norm uniformly on the sphere) is equivalent.
* Real Banach space: `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`. `Superreflexive`
  itself does not need completeness. Markov type only needs a normed space. Universe: all spaces in `Type u`.
* Reflexive: surjectivity of `NormedSpace.inclusionInDoubleDual ℝ X`. Finitely representable: finite-
  dimensional subspaces `E` as `Submodule ℝ Y` with the induced norm; `‖T‖‖T⁻¹‖ < 1+η` is replaced by the
  equivalent `m‖e‖ ≤ ‖Te‖ ≤ M‖e‖`, `M < (1+η) m`, avoiding operator norms of inverses (junk when not
  invertible) and sSup. For `E = 0` it holds with `T = 0`, `m = M = 1`.
  In the James--Enflo theorem `Y` ranges over Banach spaces in the same universe as `X` (a restriction
  of universe only; finite representability only involves finite-dimensional subspaces).
* `reading_markov_naor` gives one norm that is simultaneously equivalent, uniformly convex and
  uniformly smooth (the stronger reading via Pisier); `reading_markov_naor_smooth` states the literal
  answer to Naor's question (an equivalent uniformly smooth norm).
* Junk-value check: no ℕ subtraction, division, sSup/sInf, log, deriv, integrals, limUnder, ncard.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0828Z/O/markov/C/reading.lean

/-!
# Reading C of target O101: Markov type characterizes superreflexivity

Real Banach spaces. Markov type is tested on finite stationary reversible chains with
transition matrix `P` over a finite state type `S`, and the expectations are finite sums
with the matrix powers `P ^ t`. Superreflexivity and uniform smoothness are expressed for
an explicit function `N : X → ℝ` that is a norm and is equivalent to the given norm.
-/

open Filter Topology

namespace ReaderC

noncomputable section

/-- A finite stationary reversible Markov chain on the finite state type `S`: `π` is a
probability vector, `P` is a stochastic matrix, `π P = π` and detailed balance holds. -/
def IsStatRevChain (S : Type) [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧
  (∀ j, ∑ i, π i * P i j = π j) ∧
  (∀ i j, π i * P i j = π j * P j i)

/-- The expectation `E ‖f(Z_t) − f(Z_0)‖^p` for the chain with initial law `π` and transition
matrix `P`: `Z_0 ∼ π` and `Z_t` has transition matrix `P ^ t`, so the expectation is the
finite sum `∑ i, ∑ j, π i * (P ^ t) i j * ‖f j − f i‖ ^ p`. The power is real (`Real.rpow`)
and the base is a norm, which is nonnegative, so there is no junk value for `p > 0`. -/
def chainExpDiff (S : Type) [Fintype S] [DecidableEq S] {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Matrix S S ℝ) (π : S → ℝ) (f : S → X) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ i, ∑ j, π i * (P ^ t) i j * ‖f j - f i‖ ^ p

/-- Markov type `p` with constant `K`: `0 < p`, `0 < K`, and for every finite stationary
reversible chain, every `f : S → X` and every integer `t ≥ 1`,
`E ‖f(Z_t) − f(Z_0)‖^p ≤ K^p t E ‖f(Z_1) − f(Z_0)‖^p`. -/
def HasMarkovType (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (p K : ℝ) : Prop :=
  0 < p ∧ 0 < K ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ),
      IsStatRevChain S P π → ∀ f : S → X, ∀ t : ℕ, 1 ≤ t →
        chainExpDiff S P π f p t ≤ K ^ p * (t : ℝ) * chainExpDiff S P π f p 1

/-- Nontrivial Markov type: Markov type `p` for some `p > 1` with some constant `K`. -/
def HasNontrivialMarkovType (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ p : ℝ, 1 < p ∧ ∃ K : ℝ, HasMarkovType X p K

/-- `N` is a norm, as a function `X → ℝ`: nonnegative, definite, subadditive, absolutely
homogeneous. -/
def IsNormFn {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (N : X → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 → x = 0) ∧ (∀ x y, N (x + y) ≤ N x + N y) ∧
    (∀ (c : ℝ) (x : X), N (c • x) = |c| * N x)

/-- `N` is equivalent to the given norm: `a ‖x‖ ≤ N x ≤ b ‖x‖` for some `0 < a`, `0 < b`. -/
def IsEquivNormTo {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (N : X → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x, a * ‖x‖ ≤ N x ∧ N x ≤ b * ‖x‖

/-- `N` is uniformly convex: for every `ε ∈ (0, 2]` there is `δ > 0` such that
`N x, N y ≤ 1` and `N (x − y) ≥ ε` imply `N ((x + y)/2) ≤ 1 − δ`. -/
def IsUnifConvexNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (N : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : X, N x ≤ 1 → N y ≤ 1 → ε ≤ N (x - y) → N ((2 : ℝ)⁻¹ • (x + y)) ≤ 1 - δ

/-- `X` is superreflexive: it admits an equivalent uniformly convex norm. -/
def IsSuperreflexive (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ N : X → ℝ, IsNormFn N ∧ IsEquivNormTo N ∧ IsUnifConvexNorm N

/-- `N` is uniformly smooth: the modulus of smoothness `ρ(τ)` (the supremum of
`(N (x + y) + N (x − y))/2 − 1` over `N x = 1`, `N y ≤ τ`) satisfies `ρ(τ)/τ → 0` as
`τ → 0⁺`. Written in ε-δ form, which avoids a supremum (no junk for unbounded sets). -/
def IsUnifSmoothNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (N : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ δ → ∀ x y : X, N x = 1 → N y ≤ τ →
      (N (x + y) + N (x - y)) / 2 - 1 ≤ ε * τ

/-- `Y` is finitely representable in `X`: for every finite-dimensional subspace `E ⊆ Y` and
every `η > 0`, there is an injective linear `T : E → X` with `‖T‖ ‖T⁻¹‖ < 1 + η`. The
product `‖T‖ ‖T⁻¹‖` is written as: there are `a, b > 0` with `b < (1 + η) a` and
`a ‖e‖ ≤ ‖T e‖ ≤ b ‖e‖` for all `e ∈ E` (the best `b/a` is exactly `‖T‖ ‖T⁻¹‖`). -/
def IsFinRepresentable (Y X : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ E : Submodule ℝ Y, FiniteDimensional ℝ E → ∀ η : ℝ, 0 < η →
    ∃ T : E →ₗ[ℝ] X, Function.Injective T ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b < (1 + η) * a ∧
        ∀ e : E, a * ‖(e : Y)‖ ≤ ‖T e‖ ∧ ‖T e‖ ≤ b * ‖(e : Y)‖

/-- Reflexivity of a Banach space: the canonical embedding into the bidual is surjective. -/
def IsReflexiveBanach (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)

/-- Theorem 1.1: every real Banach space with Markov type `p` for at least one `p > 1` is
superreflexive. -/
theorem reading_O101_thm1_1 :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      (∃ p : ℝ, 1 < p ∧ ∃ K : ℝ, HasMarkovType X p K) → IsSuperreflexive X :=
  sorry

/-- The characterization: nontrivial Markov type holds exactly for superreflexive real Banach
spaces (the converse is the known one stated in the excerpt). -/
theorem reading_O101_characterization :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      HasNontrivialMarkovType X ↔ IsSuperreflexive X :=
  sorry

/-- Naor's question, answered: a real Banach space with nontrivial Markov type admits an
equivalent uniformly smooth norm. -/
theorem reading_O101_naor_question :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      HasNontrivialMarkovType X →
        ∃ N : X → ℝ, IsNormFn N ∧ IsEquivNormTo N ∧ IsUnifSmoothNorm N :=
  sorry

/-- The James--Enflo characterization, eq:superreflexive-characterization: `X` admits an
equivalent uniformly convex norm iff every Banach space finitely representable in `X` is
reflexive. -/
theorem reading_O101_superreflexive_characterization :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      IsSuperreflexive X ↔
        ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
          IsFinRepresentable Y X → IsReflexiveBanach Y :=
  sorry

end

end ReaderC

/-
Ambiguities and choices (reader C, O101):

1. Real Banach spaces: `[NormedAddCommGroup X] [NormedSpace ℝ X]` with `[CompleteSpace X]`
   in the theorems. Types live in `Type` (universe 0). Markov type is tested over all finite
   types S in `Type`.
2. Chains: a finite state type `S` with `[Fintype S] [DecidableEq S]`, a real matrix P, and a
   real vector π. `IsStatRevChain` says: π is a probability vector, P is stochastic, πP = π,
   and detailed balance π_i P_ij = π_j P_ji. The excerpt's "stationary and reversible" is
   exactly this.
3. Expectations: `E ‖f(Z_t) − f(Z_0)‖^p = ∑ i ∑ j π_i (P^t)_{ij} ‖f j − f i‖^p`. Here Z_0 ∼ π
   and Z_t has transition matrix P^t (Markov property). `‖·‖^p` is `Real.rpow`; the base is a
   norm, so it is nonnegative and `0^p = 0` for p > 0: no junk. For t = 1, `P ^ 1 = P`.
4. Markov type: `HasMarkovType X p K` requires `0 < p`, `0 < K` (K is a real number, hence
   finite; the excerpt's K < ∞ is automatic), and the inequality for every chain, f and every
   integer t ≥ 1. "Nontrivial Markov type" is taken to mean Markov type p for some p > 1
   (the excerpt's Theorem 1.1 uses p > 1 for this), in `HasNontrivialMarkovType`.
5. Equivalent norms: a norm on X is a function `N : X → ℝ` with `IsNormFn N` (nonnegativity,
   definiteness, triangle inequality, absolute homogeneity), and it is equivalent to the given
   norm when `a ‖x‖ ≤ N x ≤ b ‖x‖` for some `0 < a`, `0 < b` (`IsEquivNormTo`). This avoids
   building a second `NormedAddCommGroup` structure on the same type.
6. Uniform convexity: `IsUnifConvexNorm N` is the excerpt's displayed definition. The
   midpoint is written `(2 : ℝ)⁻¹ • (x + y)`. The quantifier over ε ∈ (0, 2] is included.
7. Superreflexive: `IsSuperreflexive X` = there is an equivalent norm function which is
   uniformly convex, as in the excerpt.
8. Uniform smoothness (not defined in the excerpt): standard modulus of smoothness
   ρ(τ) = sup{(N(x+y) + N(x−y))/2 − 1 : N x = 1, N y ≤ τ}; `IsUnifSmoothNorm N` says
   ρ(τ)/τ → 0 as τ → 0⁺, written as: for every ε > 0 there is δ > 0 with ρ(τ) ≤ ετ for all
   0 < τ ≤ δ. The bound on `N y ≤ τ` (rather than `N y = τ`) gives the same supremum, since
   the bracket is monotone in y along rays. No `sSup` is used.
9. Finite representability: `IsFinRepresentable Y X` means Y is finitely representable in X.
   Finite-dimensional subspaces E of Y are `Submodule ℝ Y` with `FiniteDimensional ℝ E`. The
   norm on E is the restriction of the norm of Y (`(e : Y)`). Injective linear T : E → X,
   with `‖T‖‖T⁻¹‖ < 1 + η`, written with a, b as in the module doc comment: the best
   constant b/a equals ‖T‖‖T⁻¹‖.
10. Reflexive: `IsReflexiveBanach` is surjectivity of the canonical embedding into the bidual
    (`NormedSpace.inclusionInDoubleDual ℝ X`), the standard definition for Banach spaces.
11. eq:superreflexive-characterization is stated as an iff: X superreflexive iff every Banach
    space Y (universe 0) that is finitely representable in X is reflexive.
12. Theorem 1.1 uses `∃ p, 1 < p ∧ ∃ K, HasMarkovType X p K` for "Markov type p for at least
    one p > 1" (K is not fixed in the excerpt). The Naor answer uses `HasNontrivialMarkovType`.
13. Only the reading theorems contain `sorry`; the definitions are total and junk-free.
-/
