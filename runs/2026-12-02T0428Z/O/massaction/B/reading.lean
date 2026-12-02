import Mathlib

namespace ReaderB

open Set

/-! Reading of "Boundedness and persistence of weakly reversible mass-action systems", Theorem 1.1. -/

/-- A finite reaction network with `d` species: complexes in `ℤ≥0^d` (as `Fin d → ℕ`) and
directed reactions `y → y'` between distinct complexes. -/
structure Network (d : ℕ) where
  complexes : Finset (Fin d → ℕ)
  reactions : Finset ((Fin d → ℕ) × (Fin d → ℕ))
  mem : ∀ r ∈ reactions, r.1 ∈ complexes ∧ r.2 ∈ complexes ∧ r.1 ≠ r.2

/-- Weakly reversible: for each reaction `y → y'` there is a directed path from `y'` to `y`. -/
def Network.WeaklyReversible {d : ℕ} (N : Network d) : Prop :=
  ∀ r ∈ N.reactions, Relation.ReflTransGen (fun a b => (a, b) ∈ N.reactions) r.2 r.1

/-- Mass-action vector field `f(x) = ∑ κ_{y→y'} x^y (y' - y)`, with `x^y = ∏ x_i^{y_i}`
(natural-number exponents). Rates are a function on pairs of complexes. -/
noncomputable def Network.field {d : ℕ} (N : Network d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  ∑ r ∈ N.reactions, (κ r * ∏ i, x i ^ (r.1 i)) • (fun i => (r.2 i : ℝ) - (r.1 i : ℝ))

/-- `x : ℝ → ℝ^d` solves `ẋ = f(x)` on `[0,∞)` with `x 0 = x₀`: right/two-sided derivative
`f (x t)` at every `t ≥ 0` (within `[0,∞)`, i.e. one-sided at `0`, two-sided for `t > 0`). -/
def Network.IsSolution {d : ℕ} (N : Network d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (x₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (N.field κ (x t)) (Ici (0 : ℝ)) t

/-- Theorem 1.1. Existence: some function solves the equation on all of `[0,∞)`. Bounds:
one `ε ∈ (0,1)` such that every solution on `[0,∞)` from `x₀` satisfies
`ε ≤ x t i ≤ ε⁻¹` for all `t ≥ 0` and all species `i`. -/
theorem readingMain (d : ℕ) (hd : 1 ≤ d) (N : Network d) (hN : N.WeaklyReversible)
    (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (hκ : ∀ r ∈ N.reactions, 0 < κ r)
    (x₀ : Fin d → ℝ) (hx₀ : ∀ i, 0 < x₀ i) :
    (∃ x : ℝ → Fin d → ℝ, N.IsSolution κ x₀ x) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ x : ℝ → Fin d → ℝ, N.IsSolution κ x₀ x →
        ∀ t : ℝ, 0 ≤ t → ∀ i, ε ≤ x t i ∧ x t i ≤ ε⁻¹ := sorry

/-
Ambiguities and choices.
* Species `1 ≤ d` is a hypothesis `hd`; vectors are `Fin d → ℕ` (nonnegative integer
  exponents, so `x^y` is a natural-power product, no `rpow`, and `0^0 = 1` is the intended
  convention for the empty power) and `Fin d → ℝ` (sup norm; any norm gives the same derivative).
* Network: finite sets of complexes and reactions, reactions between distinct complexes in the
  complex set (`mem`); empty reaction sets and isolated complexes are allowed. Linkage classes
  are not needed in the statement, so not defined.
* Weak reversibility: `ReflTransGen` of the reaction relation from `y'` to `y`. Since
  `y ≠ y'` this equals a nontrivial directed path.
* Rates: a total function `κ` on pairs, positive on reactions (`hκ`); values off the reaction set
  are never used.
* "Solution exists for every `t ≥ 0`": there exists one function `x : ℝ → ℝ^d` (values for
  `t < 0` are irrelevant) with `x 0 = x₀` and `HasDerivWithinAt x (f (x t)) (Ici 0) t` for every
  `t ≥ 0`. This avoids `deriv` (junk where not differentiable): the derivative is asserted
  to exist and equal `f (x t)`. `HasDerivWithinAt` on `Ici 0` at `t > 0` is the ordinary
  derivative, at `0` the right derivative; with `f` polynomial the solution is unique, so
  quantifying over all solutions below is the same as the unique one.
* The bound is about every such solution from the same `x₀` with one `ε ∈ (0,1)` chosen
  (before the solution) depending on the network, rates and `x₀`; `ε⁻¹` of a positive
  number, no division junk. The existence conjunct and the bound conjunct are separate so the
  bound is not vacuous.
-/

end ReaderB
