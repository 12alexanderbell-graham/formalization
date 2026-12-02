import Mathlib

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
