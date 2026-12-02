import Mathlib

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
