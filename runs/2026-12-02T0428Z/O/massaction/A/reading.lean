import Mathlib

/-!
# Blind reading A of O79: boundedness and persistence of weakly reversible mass-action systems

Definitions of finite reaction networks, weak reversibility, the mass-action vector field and
forward solutions, and the statement of the main theorem (`thm:main`) of the introduction.
-/

namespace ReaderA

open Set

/-- A finite reaction network with `d` species: a finite set of complexes in `ℤ_{≥0}^d`
(written `Fin d → ℕ`) and a set of directed reactions `y → y'` between distinct complexes. -/
structure ReactionNetwork (d : ℕ) where
  /-- the finite set of complexes `𝒞 ⊆ ℤ_{≥0}^d` -/
  complexes : Finset (Fin d → ℕ)
  /-- the set of directed reactions `ℛ`, a reaction `y → y'` being the pair `(y, y')` -/
  reactions : Finset ((Fin d → ℕ) × (Fin d → ℕ))
  /-- every reaction joins two distinct complexes of `𝒞` -/
  reactions_subset : ∀ r ∈ reactions, r.1 ∈ complexes ∧ r.2 ∈ complexes ∧ r.1 ≠ r.2

namespace ReactionNetwork

variable {d : ℕ}

/-- One directed reaction step: `y → y'` belongs to `ℛ`. -/
def Step (N : ReactionNetwork d) (y y' : Fin d → ℕ) : Prop :=
  (y, y') ∈ N.reactions

/-- Weak reversibility: for each reaction `y → y' ∈ ℛ` there is a directed path (of at least
one reaction) from `y'` to `y`. -/
def WeaklyReversible (N : ReactionNetwork d) : Prop :=
  ∀ r ∈ N.reactions, Relation.TransGen N.Step r.2 r.1

end ReactionNetwork

/-- The monomial `x^y = ∏_{i=1}^d x_i^{y_i}` (natural-number exponents). -/
def monomial {d : ℕ} (x : Fin d → ℝ) (y : Fin d → ℕ) : ℝ :=
  ∏ i, x i ^ y i

/-- The reaction vector `y' - y ∈ ℤ^d`, computed in `ℝ^d` (no natural-number subtraction). -/
def reactionVector {d : ℕ} (y y' : Fin d → ℕ) : Fin d → ℝ :=
  fun i => (y' i : ℝ) - (y i : ℝ)

/-- The mass-action vector field `f(x) = ∑_{y→y'∈ℛ} κ_{y→y'} x^y (y' - y)`.
Rates are a function on the reactions of `N`. -/
def massActionField {d : ℕ} (N : ReactionNetwork d) (κ : N.reactions → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  ∑ r : N.reactions, (κ r * monomial x r.1.1) • reactionVector r.1.1 r.1.2

/-- `x : ℝ → ℝ^d` is a solution of `ẋ = f(x)` with `x(0) = x⁰` existing for every `t ≥ 0`:
at every `t ≥ 0` it has derivative `f(x(t))` within `[0, ∞)` (one-sided at `t = 0`).
Values at negative times are irrelevant. -/
def IsForwardSolution {d : ℕ} (N : ReactionNetwork d) (κ : N.reactions → ℝ)
    (x0 : Fin d → ℝ) (x : ℝ → Fin d → ℝ) : Prop :=
  x 0 = x0 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt x (massActionField N κ (x t)) (Ici 0) t

/-- Theorem 1.1. For `d ≥ 1`, a finite weakly reversible network and positive rates, and any
`x⁰ ∈ ℝ_{>0}^d`: a solution of the mass-action equation with `x(0) = x⁰` exists for every
`t ≥ 0`, and there is `ε ∈ (0,1)` such that every such solution satisfies
`ε ≤ x_i(t) ≤ ε⁻¹` for all `t ≥ 0` and all species `i`. -/
theorem reading_thm_main (d : ℕ) (hd : 1 ≤ d) (N : ReactionNetwork d)
    (hN : N.WeaklyReversible) (κ : N.reactions → ℝ) (hκ : ∀ r, 0 < κ r)
    (x0 : Fin d → ℝ) (hx0 : ∀ i, 0 < x0 i) :
    (∃ x : ℝ → Fin d → ℝ, IsForwardSolution N κ x0 x) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ x : ℝ → Fin d → ℝ, IsForwardSolution N κ x0 x →
        ∀ t, 0 ≤ t → ∀ i, ε ≤ x t i ∧ x t i ≤ ε⁻¹ := sorry

end ReaderA

/-
Ambiguities and choices.

* Species and complexes. `ℤ_{≥0}^d` is `Fin d → ℕ`; species are indexed by `Fin d` (the text's
  `1 ≤ i ≤ d`). `d ≥ 1` is kept as a hypothesis `hd` although the definitions make sense for
  `d = 0`.
* Reactions. `ℛ` is a `Finset` of ordered pairs `(y, y')` of complexes with `y ≠ y'`. Since
  `𝒞` is finite, `ℛ ⊆ 𝒞 × 𝒞` is finite, so nothing is lost. Empty `ℛ` and isolated complexes
  are allowed (no condition excludes them). Linkage classes are not needed for the statement and
  are not defined; their number is unrestricted.
* Weak reversibility. "A directed path from `y'` to `y`" is `Relation.TransGen` of the
  reaction relation (a path of length at least one); since `y' ≠ y`, `ReflTransGen` would be
  equivalent.
* Rates. `κ` is a real function on the reactions of the network with `κ r > 0` for all `r`
  ("all reaction rates positive constants"); constants in time.
* Mass-action field. `x^y` uses natural-number powers `x_i ^ y_i`, so `f` is the polynomial
  field on all of `ℝ^d`, as in the text ("f is a polynomial vector field"); `0^0 = 1` is the
  usual convention for a polynomial. `y' - y` is computed after casting to `ℝ`, avoiding
  natural-number subtraction.
* "The solution exists for every `t ≥ 0`." Stated as existence of `x : ℝ → ℝ^d` with
  `x 0 = x⁰` and `HasDerivWithinAt x (f (x t)) (Ici 0) t` for every `t ≥ 0`, i.e. a
  differentiable solution on `[0, ∞)`, one-sided at `0`. No positivity of the solution is
  assumed in the definition of a solution; positivity is part of the conclusion.
* Which solutions the bound is about. Since `f` is polynomial (locally Lipschitz), the forward
  solution is unique, so "the solution" is well defined. I state the bound for every forward
  solution with `x(0) = x⁰` (with one `ε` chosen before the solution), which by uniqueness
  is the same as the bound for the solution; this does not rely on uniqueness being proved
  separately, and together with the existence conjunct the bound is not vacuous.
* `ε`. One `ε ∈ (0,1)`, chosen after the network, rates and `x⁰` (the existential is inside
  all those quantifiers), uniform over `t ≥ 0` and species `i`. `ε⁻¹` is applied to `ε > 0`,
  so no division by zero.
* Persistence and the closing "in particular" sentence are consequences and are not stated
  separately.
-/
