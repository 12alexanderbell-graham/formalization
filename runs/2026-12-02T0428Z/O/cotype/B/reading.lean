import Mathlib

namespace ReaderB

open scoped BigOperators

/-! Reading of "The cotype-cotype conjecture under the approximation property", Theorem 1.1. -/

/-- Approximation property: for every compact `M` and `δ > 0` there is a bounded finite-rank
linear `S : X → X` with `‖S x - x‖ < δ` on `M`. -/
def HasAP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ M : Set X, IsCompact M → ∀ δ : ℝ, 0 < δ →
    ∃ S : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range (S : X →ₗ[ℝ] X)) ∧ ∀ x ∈ M, ‖S x - x‖ < δ

/-- A sign `±1` for a `Bool`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Expectation over the uniform measure on the sign cube `{-1,1}^s`, as a finite average. -/
noncomputable def cubeE {s : ℕ} (g : (Fin s → Bool) → ℝ) : ℝ :=
  (Fintype.card (Fin s → Bool) : ℝ)⁻¹ * ∑ e : Fin s → Bool, g e

/-- `C` is a constant for Rademacher cotype `q` of `Y`: for every finite family
`(∑ ‖y i‖^q)^(1/q) ≤ C (E ‖∑ ε_i y_i‖²)^(1/2)`. -/
def IsCotypeConst (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q C : ℝ) : Prop :=
  ∀ (s : ℕ) (y : Fin s → Y),
    (∑ i, ‖y i‖ ^ q) ^ (1 / q) ≤ C * (cubeE (fun e => ‖∑ i, sgn (e i) • y i‖ ^ (2 : ℕ))) ^ (1 / (2 : ℝ))

/-- `C_q(Y) < ∞` for some finite `q ≥ 2`. -/
def HasFiniteCotype (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ q : ℝ, 2 ≤ q ∧ ∃ C : ℝ, IsCotypeConst Y q C

/-- Discrete `L₂` norm on the sign cube with uniform probability measure. -/
noncomputable def l2 {X : Type*} [NormedAddCommGroup X] {s : ℕ} (f : (Fin s → Bool) → X) : ℝ :=
  (cubeE (fun e => ‖f e‖ ^ (2 : ℕ))) ^ (1 / (2 : ℝ))

/-- Rademacher projection `(R_s f)(ε) = ∑ ε_i E_η[η_i f(η)]`. -/
noncomputable def radProj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    (f : (Fin s → Bool) → X) : (Fin s → Bool) → X :=
  fun e => ∑ i : Fin s, sgn (e i) •
    ((Fintype.card (Fin s → Bool) : ℝ)⁻¹ • ∑ η : Fin s → Bool, sgn (η i) • f η)

/-- `K(X) < ∞`: the operator norms of all `R_s` on `L₂({-1,1}^s; X)` are bounded by one `K`. -/
def IsKConvex (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ K : ℝ, ∀ (s : ℕ) (f : (Fin s → Bool) → X), l2 (radProj f) ≤ K * l2 f

/-- Theorem 1.1, both directions, under AP, for nonzero real Banach spaces. -/
theorem readingMain (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Nontrivial X] (hAP : HasAP X) :
    IsKConvex X ↔ (HasFiniteCotype X ∧ HasFiniteCotype (StrongDual ℝ X)) := sorry

/-- The forward implication holds for every real Banach space, no approximation hypothesis. -/
theorem readingForward (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    IsKConvex X → (HasFiniteCotype X ∧ HasFiniteCotype (StrongDual ℝ X)) := sorry

/-
Ambiguities and choices.
* Real scalars only; `StrongDual ℝ X` is the continuous dual with the operator norm.
* "Nonzero" is `[Nontrivial X]`; `readingForward` has no such hypothesis (the zero space is
  K-convex and has all cotypes, so it is true there too).
* AP: `sup_{x in M} ‖Sx-x‖ < δ` is written `∀ x ∈ M, ‖Sx-x‖ < δ`; for compact `M` these agree
  (the sup is attained), and this avoids `sSup` of an empty set. Finite rank is
  `FiniteDimensional` of the range. Norms of the `S` are unrestricted.
* Sign cube: `Fin s → Bool` with `sgn true = 1`, `sgn false = -1`; expectation is the finite
  average `(2^s)⁻¹ ∑`, so no integrals or measures (no non-integrable junk). The
  inverse of the cardinality is of a positive number.
* `C_q(Y)` is a least constant, defined by `sInf`; to avoid `sInf` of an empty or unbounded set I
  state finiteness as existence of a constant `C` with the inequality (`IsCotypeConst`).
  `C_q(Y) < ∞` iff such a real `C` exists. All `s : ℕ` allowed (s = 0 is trivial: both sides 0).
  Real power `rpow` is applied only to nonnegative bases (norm powers, sums of them,
  a mean of squares), with `q ≥ 2` so `1/q` is defined; the 2nd moment uses the square `^2`
  (natural power) then `^(1/2)` on a nonnegative base.
* `q, r ∈ [2,∞)` are reals with `2 ≤ q`; the two exponents are independent (separate
  existentials in `HasFiniteCotype`, one per space).
* K-convexity: `K(X) = sup_s ‖R_s‖` is not formed (sup of an unbounded set). `IsKConvex` says
  some single real `K` bounds `‖R_s f‖₂ ≤ K ‖f‖₂` for all `s` and all `f`; this is equivalent to
  `K(X) < ∞` since the operator norm is the least such constant. `L₂({-1,1}^s;X)` is the space of
  all functions on the finite cube (all are measurable and square-integrable) with the uniform
  probability measure, so `l2` is the plain average. `s ≥ 1` in the paper; `s = 0` gives
  `R_0 f = 0`, harmless. `radProj` rescales by the cardinality inverse, uses `Bool` signs.
* No completeness is used in the statement beyond `[CompleteSpace X]` as "Banach".
-/

end ReaderB
