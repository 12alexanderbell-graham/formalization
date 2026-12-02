import Mathlib

/-! Target O, run 2026-12-02T0428Z: readers A, B, C of massaction, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0428Z/O/massaction/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0428Z/O/massaction/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0428Z/O/massaction/C/reading.lean

/-!
Reader C, family massaction (O79). Reaction networks on d species with complexes in
the nonnegative integer lattice, weak reversibility, the mass-action vector field,
solutions on the forward time axis, and Theorem 1.1 as a reading.
-/

namespace ReaderC

/-- A finite reaction network on `d` species: finitely many complexes `C` and a finite set `R`
of directed reactions `(y, y')` between distinct complexes of `C`. -/
structure Network (d : ℕ) where
  C : Finset (Fin d → ℕ)
  R : Finset ((Fin d → ℕ) × (Fin d → ℕ))
  R_sub : ∀ r ∈ R, r.1 ∈ C ∧ r.2 ∈ C ∧ r.1 ≠ r.2

/-- There is a directed path (of length at least one) from `a` to `b` along reactions of `N`. -/
def Network.Path {d : ℕ} (N : Network d) (a b : Fin d → ℕ) : Prop :=
  Relation.TransGen (fun u v => (u, v) ∈ N.R) a b

/-- Weak reversibility: every reaction `y → y'` has a directed path from `y'` back to `y`. -/
def Network.WeaklyReversible {d : ℕ} (N : Network d) : Prop :=
  ∀ r ∈ N.R, N.Path r.2 r.1

/-- The mass-action vector field `f(x) = Σ_{y→y'} κ_{y→y'} x^y (y' - y)`, with
`x^y = ∏ i, x i ^ y i` (natural-number exponents). -/
noncomputable def massActionField {d : ℕ} (N : Network d)
    (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  ∑ r ∈ N.R, (κ r * ∏ i, x i ^ (r.1 i)) • (fun i => ((r.2 i : ℕ) : ℝ) - ((r.1 i : ℕ) : ℝ))

/-- `x : ℝ → (Fin d → ℝ)` solves the mass-action equation on the forward time axis `[0, ∞)`
with initial state `x0`: it takes the value `x0` at time `0` and has the right-derivative
`f(x t)` within `[0, ∞)` at every `t ≥ 0`. Values of `x` on `(-∞, 0)` are unconstrained.
The solution is not required to stay in the positive orthant a priori. -/
def IsSolutionOn {d : ℕ} (N : Network d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (x0 : Fin d → ℝ) (x : ℝ → (Fin d → ℝ)) : Prop :=
  x 0 = x0 ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (massActionField N κ (x t)) (Set.Ici 0) t

/-- Theorem 1.1 (O79). Global existence for every positive initial state, and the two-sided
bound with one `ε` for all `t ≥ 0` and all species. The bound is quantified over every solution
on `[0, ∞)` with the given initial state; `ε` may depend on that solution (see comments). -/
theorem reading_O79_thm11 (d : ℕ) (hd : 1 ≤ d) (N : Network d) (hwr : N.WeaklyReversible)
    (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (hκ : ∀ r ∈ N.R, 0 < κ r)
    (x0 : Fin d → ℝ) (hx0 : ∀ i, 0 < x0 i) :
    (∃ x : ℝ → (Fin d → ℝ), IsSolutionOn N κ x0 x) ∧
    (∀ x : ℝ → (Fin d → ℝ), IsSolutionOn N κ x0 x →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, ε ≤ x t i ∧ x t i ≤ ε⁻¹) := sorry

/-!
Comments on ambiguities and choices (O79).

1. "The solution exists for every t ≥ 0": formalized as existence of some
   `x : ℝ → (Fin d → ℝ)` with `IsSolutionOn`, i.e. a C^1 solution on `[0, ∞)` (one-sided
   derivative at `0`, within `Set.Ici 0`) that starts at `x0`. The values on `(-∞, 0)` are
   unconstrained, so no time reversal is involved. We do not assert uniqueness; the
   polynomial field is locally Lipschitz, so uniqueness is true, but the text's phrase
   "the solution" is read as "a solution", and the bound quantifier below covers every
   solution anyway.

2. "Which solutions the bound is about": the second conjunct quantifies over all solutions
   `x` on `[0, ∞)` with `x 0 = x0`. Because the bound is `∃ ε` after `x` is fixed, `ε` may
   depend on the solution, the network, the rates and `x0`. This matches the text ("depending
   on the network, the rates, and x0"; uniqueness makes the solution determined by `x0`).
   The conjunction with the existence conjunct is deliberate: the second conjunct is
   vacuous when there is no solution, so existence must be asserted separately.

3. The bound quantifies `∀ t ≥ 0` and `∀ i`, with `ε ∈ (0,1)`; `ε⁻¹` is the real inverse
   and is only used with `0 < ε`, so no division-by-zero junk arises.

4. Rates: `κ` is an arbitrary real function on pairs, with positivity required only on the
   reactions of `R` (`hκ`). Values off `R` are irrelevant, since the field sums over `R` only.
   "Positive constant rates" is read as one positive real number per reaction.

5. Complexes: `C ⊂ ℤ≥0^d` is modeled as `Fin d → ℕ`, finite as a `Finset`. The reaction set
   is a `Finset` of ordered pairs of distinct complexes of `C` (`R_sub`). Empty `R` and isolated
   complexes are allowed, as the text says. Weak reversibility uses `Relation.TransGen`, so a
   directed path has length at least one; for `y ≠ y'` this is the same as a path of any
   length.

6. Linkage classes: no restriction on their number. No connectivity hypothesis is imposed.

7. Mass-action: `x^y = ∏ i, x i ^ (y i)` uses natural-number powers (`0^0 = 1`), matching the
   exponent convention of the text. The vector field is a `Finset` sum, so there is no junk
   from an empty sum (it is the zero vector).

8. "for every d ≥ 1": `hd : 1 ≤ d` is included and the theorem is quantified over all `d`.
   `hd` is not used in the proof-free statement; it is kept for literalness.

9. The positive orthant is not built into the solution notion. The conclusion
   `ε ≤ x t i` already gives positivity for all `t ≥ 0`.

10. Persistence (`liminf > 0`) and boundedness as separate statements are not formalized
    here; the text says they follow from the two-sided bound.

11. No decimals or fractions appear in any module doc. Real division appears only as `ε⁻¹`.
-/

end ReaderC
