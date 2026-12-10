import Mathlib

/-!
Blind reader C, run 2026-12-10T1228Z, project vp-vnp.
Written only from BRIEF.md and sources/excerpts.txt (no other file of the repository, no web).
Every claim is `sorry`. Ambiguities and choices are discussed in the comment block at the end.
-/

open MvPolynomial

namespace ReaderVPC

universe u v

/-! ## Arithmetic circuits (Section 1.3) -/

/-- An entry of a circuit's list over a commutative ring `R` with variables in `σ`:
a variable, a constant of `R`, or the sum / product of two entries, given by their list
indices (the two indices may coincide). -/
inductive Gate (R : Type u) (σ : Type v) : Type (max u v)
  | var : σ → Gate R σ
  | const : R → Gate R σ
  | add : ℕ → ℕ → Gate R σ
  | mul : ℕ → ℕ → Gate R σ

/-- Well-formedness: every sum or product refers to two strictly earlier entries. -/
def GateListValid {R : Type u} {σ : Type v} (gs : List (Gate R σ)) : Prop :=
  ∀ (k : ℕ) (h : k < gs.length),
    match gs[k] with
    | .add i j => i < k ∧ j < k
    | .mul i j => i < k ∧ j < k
    | _ => True

section Circuits

variable {R : Type u} [CommRing R] {σ : Type v}

/-- The polynomial that the entry of index `k` computes, given the polynomials `P` of earlier
entries. -/
noncomputable def gateVal (P : ℕ → MvPolynomial σ R) : Gate R σ → MvPolynomial σ R
  | .var x => X x
  | .const c => C c
  | .add i j => P i + P j
  | .mul i j => P i * P j

/-- `P k` is the polynomial of entry `k` of the list `gs`, for every entry. -/
def Evaluates (gs : List (Gate R σ)) (P : ℕ → MvPolynomial σ R) : Prop :=
  ∀ (k : ℕ) (h : k < gs.length), P k = gateVal P gs[k]

/-- `gs` is a circuit for `f`: it is well formed and `f` is one of its entries.
The size of the circuit is `gs.length` (variables and constants count). -/
def CircuitFor (gs : List (Gate R σ)) (f : MvPolynomial σ R) : Prop :=
  GateListValid gs ∧
    ∃ P : ℕ → MvPolynomial σ R, Evaluates gs P ∧ ∃ (k : ℕ) (h : k < gs.length), P k = f

end Circuits

/-! ## Approximate computation (Definition 1.3) -/

/-- ε in the field of formal Laurent series k((ε)) = `LaurentSeries k` (Hahn series over ℤ, whose
supports are well-ordered, hence bounded below, as for Laurent series). -/
noncomputable def eps (k : Type u) [CommRing k] : LaurentSeries k :=
  HahnSeries.single (1 : ℤ) (1 : k)

/-- All coefficients of `g` lie in k[[ε]] ⊆ k((ε)): each coefficient has no negative exponent. -/
def CoeffsInPowerSeries {k : Type u} [CommRing k] {σ : Type v}
    (g : MvPolynomial σ (LaurentSeries k)) : Prop :=
  ∀ (m : σ →₀ ℕ) (i : ℤ), i < 0 → HahnSeries.coeff (g.coeff m) i = 0

/-- `gs` is a circuit over k((ε)) that approximates `f` over k: it computes `f + ε g` for some
polynomial `g` whose coefficients lie in k[[ε]]. -/
def ApproxCircuitFor {k : Type u} [Field k] {σ : Type v}
    (gs : List (Gate (LaurentSeries k) σ)) (f : MvPolynomial σ k) : Prop :=
  ∃ g : MvPolynomial σ (LaurentSeries k), CoeffsInPowerSeries g ∧
    CircuitFor gs
      (MvPolynomial.map (algebraMap k (LaurentSeries k)) f + MvPolynomial.C (eps k) * g)

/-! ## Families, VP, VNP, VP-bar (Section 1.3 and Definition 1.3)

A family is `f : ℕ → MvPolynomial ℕ k`; `f n` is the n-th polynomial, with variables indexed by ℕ. -/

/-- The family `f` is in VP: number of variables, degree and the smallest circuit size
(of a circuit for `f n`, over `k`, variables in `ℕ`) are polynomially bounded in `n`. -/
def InVP {k : Type u} [Field k] (f : ℕ → MvPolynomial ℕ k) : Prop :=
  (∃ P : Polynomial ℕ, ∀ n, (f n).vars.card ≤ P.eval n) ∧
  (∃ P : Polynomial ℕ, ∀ n, (f n).totalDegree ≤ P.eval n) ∧
  (∃ P : Polynomial ℕ, ∀ n, ∃ gs : List (Gate k ℕ), CircuitFor gs (f n) ∧ gs.length ≤ P.eval n)

/-- Substitution of the 0/1 values of `e` for the extra variables.
Variables `x_i`, `i < Nx`, stay; the variable `Nx + j`, `j < r`, becomes the constant `e j`. -/
noncomputable def substEps {k : Type u} [Field k] (Nx r : ℕ) (e : Fin r → Bool) : ℕ → MvPolynomial ℕ k :=
  fun i =>
    if i < Nx then X i
    else if h : i - Nx < r then C (if e ⟨i - Nx, h⟩ then 1 else 0)
    else 0

/-- The family `f` is in VNP: there are polynomially bounded `Nx` (the x-variables of `f n`
are below `Nx n`) and `r` (number of extra 0/1 variables), and a family `g` in VP whose
variables are below `Nx n + r n`, such that `f n` is the sum over all 0/1 assignments `e` of
the extra variables of `g n` with those values substituted. -/
def InVNP {k : Type u} [Field k] (f : ℕ → MvPolynomial ℕ k) : Prop :=
  ∃ (Nx r : Polynomial ℕ) (g : ℕ → MvPolynomial ℕ k),
    InVP g ∧
    (∀ n, ∀ i ∈ (f n).vars, i < Nx.eval n) ∧
    (∀ n, ∀ i ∈ (g n).vars, i < Nx.eval n + r.eval n) ∧
    ∀ n, f n = ∑ e : Fin (r.eval n) → Bool,
      MvPolynomial.aeval (substEps (Nx.eval n) (r.eval n) e) (g n)

/-- The family `f` is in VP-bar: defined like VP, with approximating circuits in place of
circuits (Definition 1.3). -/
def InVbar {k : Type u} [Field k] (f : ℕ → MvPolynomial ℕ k) : Prop :=
  (∃ P : Polynomial ℕ, ∀ n, (f n).vars.card ≤ P.eval n) ∧
  (∃ P : Polynomial ℕ, ∀ n, (f n).totalDegree ≤ P.eval n) ∧
  (∃ P : Polynomial ℕ, ∀ n, ∃ gs : List (Gate (LaurentSeries k) ℕ),
      ApproxCircuitFor gs (f n) ∧ gs.length ≤ P.eval n)

/-! ## The polynomials PERM_m and HC_m (Section 1, equation after the abstract) -/

/-- PERM_m over k in the m × m matrix variables x_{i,j}, i, j ∈ {0, …, m-1}. -/
noncomputable def permPoly (k : Type u) [Field k] (m : ℕ) : MvPolynomial (Fin m × Fin m) k :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, X (i, σ i)

open Classical in
/-- HC_m: the sum over the permutations with one cycle through all m points, i.e. the
permutations σ with `σ.SameCycle x y` for all `x y`. (For m ≥ 2 these are exactly the
(m-1)! cyclic permutations; for m = 1 the identity is the only one, for m = 0 the
empty product gives 1.) -/
noncomputable def hcPoly (k : Type u) [Field k] (m : ℕ) : MvPolynomial (Fin m × Fin m) k :=
  ∑ σ : Equiv.Perm (Fin m),
    if (∀ x y : Fin m, σ.SameCycle x y) then ∏ i : Fin m, X (i, σ i) else 0

/-- The bound `m ^ (c * (log₂ m) ^ (1/3))` of Theorem 1.1, with `log = log₂`. -/
noncomputable def bound (c : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ (c * (Real.logb 2 (m : ℝ)) ^ ((1 : ℝ) / 3))

/-! ## The claims -/

/-- Theorem 1.1 (main theorem). There is an absolute c > 0 such that for every p, zero or prime,
there is m₀ such that over every field of characteristic p and for every m ≥ m₀, every circuit
for HC_m, and every circuit for PERM_m if p ≠ 2, has more than m^(c (log m)^(1/3)) gates. -/
theorem reading_thm_1_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
      ∀ (k : Type u) [Field k], CharP k p → ∀ m : ℕ, m₀ ≤ m →
        (∀ gs : List (Gate k (Fin m × Fin m)), CircuitFor gs (hcPoly k m) →
            (gs.length : ℝ) > bound c m) ∧
        (p ≠ 2 → ∀ gs : List (Gate k (Fin m × Fin m)), CircuitFor gs (permPoly k m) →
            (gs.length : ℝ) > bound c m) := by
  sorry

/-- Corollary 1.2. Over every field, VP is a proper subset of VNP. -/
theorem reading_cor_1_2 :
    ∀ (k : Type u) [Field k],
      (∀ F : ℕ → MvPolynomial ℕ k, InVP F → InVNP F) ∧
      ∃ F : ℕ → MvPolynomial ℕ k, InVNP F ∧ ¬ InVP F := by
  sorry

/-- Theorem 1.4, first sentence: the bound of Theorem 1.1 holds for circuits that approximate
HC_m, respectively PERM_m. (Same quantifier shape as Theorem 1.1.) -/
theorem reading_thm_1_4 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
      ∀ (k : Type u) [Field k], CharP k p → ∀ m : ℕ, m₀ ≤ m →
        (∀ gs : List (Gate (LaurentSeries k) (Fin m × Fin m)),
            ApproxCircuitFor gs (hcPoly k m) → (gs.length : ℝ) > bound c m) ∧
        (p ≠ 2 → ∀ gs : List (Gate (LaurentSeries k) (Fin m × Fin m)),
            ApproxCircuitFor gs (permPoly k m) → (gs.length : ℝ) > bound c m) := by
  sorry

/-- Theorem 1.4, second sentence: VNP is not contained in VP-bar over every field. -/
theorem reading_thm_1_4' :
    ∀ (k : Type u) [Field k], ¬ (∀ F : ℕ → MvPolynomial ℕ k, InVNP F → InVbar F) := by
  sorry

end ReaderVPC

/-!
## Comment block: ambiguities and choices

Circuits. A circuit is a list of `Gate`s; entry k is a variable, a constant, or the sum/product of
two entries with indices < k (the two may coincide). Well-formedness (`GateListValid`) is required.
The value of the list is the unique `P` with `Evaluates`; `CircuitFor gs f` says `f` equals one of
the entries (`∃ k < length`). Size = `gs.length`, so variable and constant gates count, as the source
says. Choices:
- "f is one of the entries" vs "f is the last entry": equivalent for lower bounds, because a
  circuit whose entry k equals f truncates to the list of length k+1 with f last (validity is kept).
  "Some entry" is the reading that makes the universal bound stronger, so it is the conservative one.
- Circuit over the matrix variables `Fin m × Fin m` only (not a larger variable type). Allowing
  extra variables would make the claim harder, not easier: setting extra variables to 0 turns any
  such circuit over the matrix variables into one of the same size computing the same polynomial.
- Constants come from the coefficient ring `R` (the field k, or LaurentSeries k for approximating
  circuits), not from a larger ring.
- Sizes are compared as reals: `(gs.length : ℝ) > bound c m`, so no ℕ subtraction is involved.

Index sets. PERM_m, HC_m use `Fin m × Fin m` (0-indexed; relabelling 1..m to 0..m-1 is a bijection of
variables and of permutations, so nothing changes). "Cyclic permutation" = σ with `SameCycle x y`
for all x, y. For m ≥ 2 this equals a single (m-1)-cycle through all points (for m ≥ 2 a fixed point x
would make the orbit of x a singleton, forcing m = 1). The alternative `σ.IsCycle` (Mathlib) allows
fixed points, so it would not be "one cycle through all m points"; using it would make HC_m a
larger sum (more permutations, including non-Hamiltonian cycles with fixed points), which would
change the polynomial, so I did not use it. `if` uses classical decidability; this only affects how
the sum is written, not its value.

Field and characteristic. The statement quantifies over `k : Type u` with `[Field k]` and
`CharP k p`, with `u` universe-polymorphic in the theorem; so it covers every field in every universe,
not one fixed universe. `p` ranges over ℕ with `p = 0 ∨ p.Prime`; `CharP k 0` is characteristic
zero. "Every field of characteristic p" is `∀ k [Field k], CharP k p → …`, with m₀ chosen before k
(one m₀ per p), as in the source ("for every p there is m₀ … over every field of characteristic p").

Families, number of variables, degree. A family is `ℕ → MvPolynomial ℕ k`. "Number of variables" is
`(f n).vars.card` (occurring variables), bounded by a `Polynomial ℕ` evaluated at n. Degree is
`totalDegree`, bounded likewise. Choice: a bound on occurring variables is weaker than a bound on the
largest index (which would be an "allowed variables" reading); the weaker one gives a larger VP, which
makes VP ⊆ VNP and "VNP ⊄ VP" harder, so it is not the easier choice. Dropping the degree or
variable bound would enlarge VP, again harder. Polynomial bounds are `∃ P : Polynomial ℕ, ∀ n`,
evaluated at ℕ, so "bounded by polynomials in n" is literal (no ℝ, no junk values).

VP. f ∈ VP iff the three bounds hold, and the smallest circuit size is bounded by a polynomial
(stated as: for each n a circuit for `f n` with at most P(n) entries exists). The circuit for `f n`
is over `k` with variables in ℕ (see above on extra variables).

VNP. f ∈ VNP iff there are polynomially bounded `Nx` and `r` (ℕ-valued at each n), and a family g ∈ VP
with `vars(f n) < Nx n` and `vars(g n) < Nx n + r n`, such that f n equals the sum over e ∈ {0,1}^{r n}
of g n with x_i kept for i < Nx n and the variable Nx n + j replaced by the constant 0 or 1 = e_j.
Choices:
- r may be any polynomial (a bounded number of extra variables, not an unbounded or non-polynomial r).
- Substitution is of constants 0/1 in k, as in the paper (`e ∈ {0,1}^{r(n)}`).
- The identity `f n = ∑ e, …` is a formal identity in `MvPolynomial ℕ k`, not an equality of values
  on k-points (the brief's "formal expression" reading; the paper says the polynomial itself).
  Over finite fields the value reading would be weaker and would make VNP larger, so the formal
  reading is the non-easier one.
- The x-variables of f must be below Nx and not beyond it: Nx is existentially quantified but
  polynomially bounded, so this is no more permissive than "f's variables among the first N(n)".

VP-bar and approximation. `eps k = HahnSeries.single 1 1` is ε in k((ε)) = `LaurentSeries k`
(Hahn series over ℤ; the field k((ε)) is the Laurent series over k, a commutative ring here, which is
all that circuits need). "g's coefficients lie in k[[ε]]" is stated coefficientwise: every coefficient
`g.coeff m` of the polynomial g has no negative exponent (`HahnSeries.coeff … i = 0` for `i < 0`); this
is exactly the image of k[[ε]] in k((ε)). Approximation: a circuit over k((ε)) approximates f if one of
its entries equals `map (algebraMap k k((ε))) f + C ε * g` for such a g. VP-bar is VP with approximating
circuits: same variable and degree bounds on f, and polynomial-size approximating circuits.
Choices and why they do not help:
- Constants of the approximating circuit come from k((ε)), as the definition says ("over k((ε))"),
  not from some larger ring, so they are not made easier.
- Coefficients of g in k[[ε]] (no negative exponents) rather than arbitrary Laurent series: with
  arbitrary coefficients g would be an unrestricted perturbation, which would make approximation
  easier and VP-bar larger; the restriction is kept, so VP-bar is not enlarged.
- "polynomial f + εg" is `MvPolynomial.map f + C ε * g` (ε multiplies g only), matching the text.

Theorem 1.4. The circuit bound for approximating circuits uses the same c and the same m₀ shape as
Theorem 1.1 (the source says "Theorem 1.1 holds for circuits that approximate"), so it is not a weaker
separate constant. The second sentence is stated as `¬ (VNP ⊆ VP-bar)`, which is `∃ F ∈ VNP, F ∉ VP-bar`.
Corollary 1.2 is `VP ⊆ VNP` and `∃ F ∈ VNP, F ∉ VP` (a proper subset given the inclusion).

Junk values (none makes a claim easier, because the claims quantify over all m ≥ m₀ with m₀ free):
- `Real.logb 2 (m : ℝ)`: at m = 0 and m = 1 the log is 0 (Mathlib: `Real.log 0 = 0`, `Real.log 1 = 0`),
  so logb = 0. Then `0 ^ (1/3 : ℝ)` = 0 (rpow of 0 with nonzero exponent is 0), so the exponent is
  c * 0 = 0 and the bound is `(0:ℝ) ^ 0 = 1` (m = 0) or `1 ^ 0 = 1` (m = 1). Both give 1, so the
  claim at m ≤ 1 is "more than 1 gate", which is false for HC_0 = 1 (one constant gate). This junk makes
  the claim false at tiny m only; it cannot make it easier since m₀ is existential and may be chosen
  large (the source also says "all sufficiently large m").
- `x ^ (y : ℝ)` with x = 0 and y > 0: gives 0 (and 1 for y = 0). Here x = m ≥ m₀ ≥ 1 in the relevant
  range, and the exponent is nonnegative, so no junk arises for large m.
- ℕ subtraction: only `i - Nx` in `substEps`, guarded by `i < Nx` first (no truncation is ever used).
  `Fin r` with r = 0 has no e (only one, empty, assignment), giving the sum over one term, so VNP with
  r = 0 is just "f n = g n", which is right.
- `Polynomial.eval` of the bound polynomials is at ℕ arguments, so no junk values.
- The sum over `Equiv.Perm (Fin m)` for m = 0 has one term (the empty permutation), so PERM_0 = 1
  and HC_0 = 1; this is consistent with the m₀ quantifier.

Mathlib names checked: `MvPolynomial` (`X`, `C`, `vars`, `totalDegree`, `coeff`, `map`, `aeval`),
`LaurentSeries` (abbrev for `HahnSeries ℤ R`), `HahnSeries.single`, `HahnSeries.coeff`,
`Equiv.Perm.SameCycle`, `Equiv.Perm.IsCycle` (not used; it allows fixed points), `Real.logb`, `CharP`.
`PowerSeries.toLaurent` does not exist in this Mathlib pin, so the embedding k[[ε]] → k((ε)) is
replaced by the coefficientwise "no negative exponents" condition.
-/
