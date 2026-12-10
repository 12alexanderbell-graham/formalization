import Mathlib

/-!
# Blind reading A of "VP ≠ VNP over every field" (Theorem 1.1, Corollary 1.2, Theorem 1.4)

Written from `sources/excerpts.txt` only (abstract, PERM_m / HC_m, Section 1.1, Section 1.3).
-/

namespace ReaderVPA

open MvPolynomial

universe u

/-! ## Arithmetic circuits (Section 1.3) -/

/-- An arithmetic circuit over a commutative ring `R` in the variables `σ`, given as a finite list
`g 0, …, g (s-1)` of polynomials (a list of length `s` is written as a function `Fin s → _`):
each entry is a variable, a constant from `R`, or the sum or the product of two *earlier* entries,
which may be the same entry. -/
def IsCircuit {R σ : Type*} [CommSemiring R] {s : ℕ} (g : Fin s → MvPolynomial σ R) : Prop :=
  ∀ i : Fin s,
    (∃ j : σ, g i = X j) ∨
    (∃ r : R, g i = C r) ∨
    (∃ a b : Fin s, a < i ∧ b < i ∧ (g i = g a + g b ∨ g i = g a * g b))

/-- "the circuit computes each of the polynomials in the list": `g` computes `f` iff `f` is one of
its entries. -/
def Computes {R σ : Type*} [CommSemiring R] {s : ℕ} (g : Fin s → MvPolynomial σ R)
    (f : MvPolynomial σ R) : Prop :=
  ∃ i : Fin s, g i = f

/-- A circuit of size `s` (= length of the list; variables and constants count) for `f`. -/
def HasCircuitOfSize {R σ : Type*} [CommSemiring R] (f : MvPolynomial σ R) (s : ℕ) : Prop :=
  ∃ g : Fin s → MvPolynomial σ R, IsCircuit g ∧ Computes g f

/-! ## PERM_m and HC_m -/

/-- `PERM_m = ∑_{σ ∈ S_m} ∏_{i=1}^m x_{i,σ(i)}`, indices `{1,…,m}` written as `Fin m`. -/
noncomputable def PERM (k : Type*) [CommSemiring k] (m : ℕ) : MvPolynomial (Fin m × Fin m) k :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, X (i, σ i)

open Classical in
/-- `HC_m = ∑_σ ∏_{i=1}^m x_{i,σ(i)}`, the sum over the cyclic permutations of `S_m`: permutations
with one cycle through all `m` points (`IsCycleOn Set.univ`; there are `(m-1)!` of them for
`m ≥ 1`, the identity counting for `m = 1`). -/
noncomputable def HC (k : Type*) [CommSemiring k] (m : ℕ) : MvPolynomial (Fin m × Fin m) k :=
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ.IsCycleOn Set.univ),
    ∏ i : Fin m, X (i, σ i)

/-! ## Families and Valiant's classes -/

/-- "bounded by a polynomial in `n`". -/
def PolyBounded (b : ℕ → ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n, b n ≤ q.eval n

/-- A family `(f_n)` of polynomials over `k`; `f_n` lives in `k[x_0, x_1, …]` and its number of
variables is controlled by `vars (f n) ⊆ {0, …, v(n)-1}` in the classes below. -/
abbrev Family (k : Type*) [CommSemiring k] := ℕ → MvPolynomial ℕ k

/-- VP: the number of variables of `f_n`, its degree, and the size of the smallest circuit (over
`k`, constants from `k`) that computes it are all polynomially bounded in `n`. -/
def VP (k : Type u) [Field k] : Set (Family k) :=
  {f | (∃ v : ℕ → ℕ, PolyBounded v ∧ ∀ n, (f n).vars ⊆ Finset.range (v n)) ∧
       PolyBounded (fun n => (f n).totalDegree) ∧
       (∃ s : ℕ → ℕ, PolyBounded s ∧ ∀ n, HasCircuitOfSize (f n) (s n))}

/-- Substitution `(x, e) ↦ g_n(x, e)`: the variables `x_i`, `i < v`, are kept; the variable with
index `v + j`, `j < r`, receives `e_j ∈ {0,1}`; any other variable (absent if `g_n` is in the right
ring) is set to `0`. -/
noncomputable def substE {k : Type*} [CommSemiring k] (v r : ℕ) (e : Fin r → Fin 2) :
    ℕ → MvPolynomial ℕ k :=
  fun i => if i < v then X i else if h : i - v < r then (((e ⟨i - v, h⟩ : ℕ)) : MvPolynomial ℕ k)
    else 0

/-- VNP: `f_n(x) = ∑_{e ∈ {0,1}^{r(n)}} g_n(x, e)` for some family `(g_n)` in VP, `r` polynomially
bounded. -/
def VNP (k : Type u) [Field k] : Set (Family k) :=
  {f | ∃ g ∈ VP k, ∃ v r : ℕ → ℕ, PolyBounded r ∧
       ∀ n, f n = ∑ e : Fin (r n) → Fin 2, bind₁ (substE (v n) (r n) e) (g n)}

/-! ## Approximation (Definition 1.3) -/

/-- A polynomial `h` over `k((ε))` is of the form `f + ε g` with `g` a polynomial over `k[[ε]]`:
coefficientwise, each coefficient of `h` is a Laurent series with no negative powers of `ε` and
constant term equal to the corresponding coefficient of `f`. -/
def IsFPlusEpsG {k σ : Type*} [Field k] (h : MvPolynomial σ (LaurentSeries k))
    (f : MvPolynomial σ k) : Prop :=
  ∀ d : σ →₀ ℕ, (∀ j : ℤ, j < 0 → (h.coeff d).coeff j = 0) ∧ (h.coeff d).coeff 0 = f.coeff d

/-- A circuit over `k((ε))` (constants from `k((ε))`) approximates `f` over `k` if it computes a
polynomial of the form `f + ε g`, `g` with coefficients in `k[[ε]]`. -/
def Approximates {k σ : Type*} [Field k] {s : ℕ} (g : Fin s → MvPolynomial σ (LaurentSeries k))
    (f : MvPolynomial σ k) : Prop :=
  ∃ i : Fin s, IsFPlusEpsG (g i) f

/-- VP-bar: like VP, with approximating circuits in place of circuits. -/
def VPbar (k : Type u) [Field k] : Set (Family k) :=
  {f | (∃ v : ℕ → ℕ, PolyBounded v ∧ ∀ n, (f n).vars ⊆ Finset.range (v n)) ∧
       PolyBounded (fun n => (f n).totalDegree) ∧
       (∃ s : ℕ → ℕ, PolyBounded s ∧ ∀ n,
          ∃ g : Fin (s n) → MvPolynomial ℕ (LaurentSeries k), IsCircuit g ∧ Approximates g (f n))}

/-! ## The claims -/

/-- Theorem 1.1. -/
theorem reading_thm_1_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
      ∀ (k : Type u) [Field k] [CharP k p], ∀ m : ℕ, m₀ ≤ m → ∀ s : ℕ,
        ((HasCircuitOfSize (HC k m) s) ∨ (p ≠ 2 ∧ HasCircuitOfSize (PERM k m) s)) →
          (m : ℝ) ^ (c * (Real.logb 2 m) ^ (1 / 3 : ℝ)) < s := sorry

/-- Corollary 1.2. -/
theorem reading_cor_1_2 : ∀ (k : Type u) [Field k], VP k ⊂ VNP k := sorry

/-- Theorem 1.4, both sentences. -/
theorem reading_thm_1_4 :
    (∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
      ∀ (k : Type u) [Field k] [CharP k p], ∀ m : ℕ, m₀ ≤ m → ∀ s : ℕ,
        ∀ g : Fin s → MvPolynomial (Fin m × Fin m) (LaurentSeries k), IsCircuit g →
          (Approximates g (HC k m) ∨ (p ≠ 2 ∧ Approximates g (PERM k m))) →
            (m : ℝ) ^ (c * (Real.logb 2 m) ^ (1 / 3 : ℝ)) < s) ∧
    (∀ (k : Type u) [Field k], ¬ VNP k ⊆ VPbar k) := sorry

/-!
## Choices and ambiguities

* Circuit (Sec. 1.3): a list of length `s` is `g : Fin s → MvPolynomial σ R`; entry `i` is `X j`,
  `C r` with `r ∈ R` (constants from the circuit's own ring: `k` in Thm 1.1/VP, `k((ε))` in
  Thm 1.4/VP-bar, as Def. 1.3 says "a circuit over k((ε))"), or `g a + g b` / `g a * g b` with
  `a, b < i` (`a = b` allowed). Size = `s` = length of the list, variables and constants counted.
  No larger constant ring and no other size measure, so nothing is made easier.
* "a circuit for f" = a circuit that computes f = f is SOME entry (the paper: "the circuit computes
  each of the polynomials in the list"). Choosing "last entry" instead gives the same minimal size
  (truncate the list after f's entry, which stays a circuit since entries only use earlier ones);
  the "some entry" reading quantifies over more circuits, so the lower bound is the stronger one.
* Thm 1.1 is stated with `HasCircuitOfSize f s`, i.e. for all s and every circuit of length s
  computing f. Variables of HC_m/PERM_m: `Fin m × Fin m` (= {1..m}² shifted by one); the circuit
  uses exactly those variables. In the VP classes the variables are `ℕ`; a circuit may mention
  variables that do not occur in `f_n`, which cannot help (substitute `0` for them: same size).
* PERM_m: sum over all `Equiv.Perm (Fin m)`. HC_m: sum over `σ` with `σ.IsCycleOn Set.univ`
  (`Set.BijOn` + any two points in the same cycle) = one cycle through all m points; for m ≥ 2
  this is the same as `IsCycle σ ∧ support = univ`; for m = 1 it keeps the identity, matching the
  count (m-1)! = 1 (`IsCycle` would exclude it). Only m ≥ m₀ matters and m₀ is existential, so
  small m cannot make the claims easier in any case.
* Field and characteristic: `∀ (k : Type u) [Field k] [CharP k p]`, `p : ℕ` with `p = 0 ∨ p.Prime`
  (`CharP k 0` = characteristic zero). Order of quantifiers as in the text: one absolute `c > 0`,
  then per p one `m₀`, uniform in all fields of characteristic p and all `m ≥ m₀` (not a "for all
  large m" per field). The field lives in an arbitrary universe `u` (the theorems are universe
  polymorphic), so no restriction to one universe; `m₀` cannot depend on `k`.
* Bound: `(m:ℝ) ^ (c * (Real.logb 2 m) ^ (1/3 : ℝ)) < s` with `log = log₂`. Junk values: for m = 0,
  `logb 2 0 = 0`, `0 ^ (1/3) = 0`, so the bound is `0 ^ 0 = 1`; for m = 1, `logb 2 1 = 0`, bound
  `1 ^ 0 = 1`. These only occur for m ≤ 1, which the prover can exclude by choosing m₀ ≥ 2; for
  m ≥ 2 `logb 2 m ≥ 1 > 0`, the real powers are of positive bases, so the bound is the genuine
  `m^{c (log₂ m)^{1/3}}`. No ℕ subtraction appears in the claims. (`i - v` in `substE` is used
  only under `¬ i < v`, so it is the true difference.)
* Families: `f : ℕ → MvPolynomial ℕ k`. "Number of variables of f_n" ≤ poly: `vars (f n) ⊆ range
  (v n)` with `v` polynomially bounded (f_n ∈ k[x_0..x_{v(n)-1}], Valiant's convention). Degree =
  `totalDegree`. "Bounded by a polynomial in n" = `≤ q.eval n` for a `q : Polynomial ℕ` (every
  real polynomial bound is dominated by one with natural coefficients, and conversely).
* VP has all three bounds (vars, degree, circuit size). Dropping the degree bound would change
  the class (it would contain e.g. `x^(2^n)`, computable by n squarings, and then `VP ⊆ VNP` would
  fail); keeping it is the standard definition. VP and VNP use the same notion of family and
  bound, so neither half of `⊂` is made easier by the encoding.
* VNP: `f n = ∑_{e : Fin (r n) → Fin 2} g_n(x, e)` with `g ∈ VP k`, `r` polynomially bounded; e is
  substituted as constants 0/1 into the variables with indices `v n, …, v n + r n - 1` of `g_n`,
  the variables `x_i, i < v n`, stay, and any other variable of `g_n` is set to 0 (a projection,
  under which VNP is closed anyway). The paper does not say "r polynomial"; with `g_n` having
  polynomially many variables, extra summation coordinates only multiply by a power of 2, so the
  bounded r is the standard and equivalent choice; it does not enlarge VNP.
* "proper subset": `VP k ⊂ VNP k`, i.e. `VP k ⊆ VNP k ∧ ¬ VNP k ⊆ VP k` (Mathlib's `⊂` on sets),
  for every field `k : Type u`.
* VP-bar / approximation: `LaurentSeries k = HahnSeries ℤ k` (the field k((ε))); a circuit over
  it in variables `ℕ` (resp. `Fin m × Fin m`) with constants from k((ε)). "computes f + ε g with
  g ∈ k[[ε]][x]" is stated coefficientwise: for every monomial d, the Laurent series
  `coeff d h` has zero coefficient at every negative power of ε and constant coefficient
  `coeff d f`; this is exactly `coeff d h - coeff d f ∈ ε k[[ε]]`, and g is then automatically a
  polynomial (finitely many nonzero coefficients, as h and f are polynomials). VP-bar keeps the
  bounds on the number of variables and degree of `f_n` and asks for polynomially many gates of an
  approximating circuit. Def. 1.3's "VP-bar defined like VP" is read this way.
* Thm 1.4: first sentence = statement of Thm 1.1 with "circuit for" replaced by "circuit over
  k((ε)) that approximates", with its own existential `c` (an exact circuit over k is an
  approximating one, so it implies Thm 1.1). Second sentence: `¬ VNP k ⊆ VPbar k` for every field.
-/

end ReaderVPA
