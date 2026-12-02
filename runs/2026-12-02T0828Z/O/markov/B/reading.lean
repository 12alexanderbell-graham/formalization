import Mathlib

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
