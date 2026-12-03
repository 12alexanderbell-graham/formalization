import Mathlib

/-!
Blind reading C of target O, family `talagrand`: the expectation-threshold paper
(Talagrand's conjecture, fractional versus integral thresholds) and the discrete
convexity paper. All notions are written from the printed text; the claims are
`sorry`-stated readings.
-/

namespace ReaderC

/-! ### Expectation thresholds (threshold.tex) -/

section Thresholds

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `⟨G⟩` for a generator family `G ⊆ 2^X` (a finite family, since `X` is finite):
all `H ⊆ X` containing some `S ∈ G`. -/
def upcl (G : Finset (Finset X)) : Set (Finset X) :=
  {H | ∃ S ∈ G, S ⊆ H}

/-- `c_p(G) = ∑_{S ∈ G} p^{|S|}`; `p ^ 0 = 1` holds for every real `p`, including `p = 0`. -/
def cost (G : Finset (Finset X)) (p : ℝ) : ℝ :=
  ∑ S ∈ G, p ^ S.card

/-- `F` is `p`-small: some generator family `G` with `F ⊆ ⟨G⟩` and `c_p(G) ≤ 1/2`. -/
def PSmall (p : ℝ) (F : Set (Finset X)) : Prop :=
  ∃ G : Finset (Finset X), F ⊆ upcl G ∧ cost G p ≤ 1 / 2

/-- `⟨g⟩ = {H : ∑_{S ⊆ H} g(S) ≥ 1}` for `g : 2^X → ℝ`. -/
def fupcl (g : Finset X → ℝ) : Set (Finset X) :=
  {H | 1 ≤ ∑ S ∈ Finset.univ.filter (fun S => S ⊆ H), g S}

/-- `w(g,p) = ∑_{S ⊆ X} g(S) p^{|S|}`. -/
def wcost (g : Finset X → ℝ) (p : ℝ) : ℝ :=
  ∑ S : Finset X, g S * p ^ S.card

/-- `g : 2^X → [0,1]`. -/
def IsFracFn (g : Finset X → ℝ) : Prop :=
  ∀ S : Finset X, 0 ≤ g S ∧ g S ≤ 1

/-- The fractional feasibility predicate at parameter `p`:
some `g : 2^X → [0,1]` with `F ⊆ ⟨g⟩` and `w(g,p) ≤ 1/2`. -/
def FracFeas (p : ℝ) (F : Set (Finset X)) : Prop :=
  ∃ g : Finset X → ℝ, IsFracFn g ∧ F ⊆ fupcl g ∧ wcost g p ≤ 1 / 2

/-- Nonempty proper increasing family. "Proper" is read as `F ≠ 2^X`. -/
def NonemptyProperIncr (F : Set (Finset X)) : Prop :=
  F.Nonempty ∧ F ≠ Set.univ ∧ ∀ A B : Finset X, A ∈ F → A ⊆ B → B ∈ F

/-- `q(F) = max {p ∈ [0,1] : F is p-small}`, stated as "`q` is the greatest element of the
feasible set", so that no `sSup` of a junk set is used. -/
def IsIntMax (F : Set (Finset X)) (q : ℝ) : Prop :=
  IsGreatest {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ PSmall p F} q

/-- `q_f(F) = max {p ∈ [0,1] : ∃ g, F ⊆ ⟨g⟩, w(g,p) ≤ 1/2}`, as a greatest element. -/
def IsFracMax (F : Set (Finset X)) (q : ℝ) : Prop :=
  IsGreatest {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ FracFeas p F} q

/-- Theorem thm:main: `q_f(F) ≤ 25 · 512^4 · q(F)`, for every finite nonempty `X` and every
nonempty proper increasing `F ⊆ 2^X`, with the maxima given as hypotheses. -/
theorem reading_thm_main [Nonempty X] (F : Set (Finset X)) (hF : NonemptyProperIncr F)
    (q qf : ℝ) (hq : IsIntMax F q) (hqf : IsFracMax F qf) :
    qf ≤ 25 * 512 ^ 4 * q := by
  sorry

/-- The sentence after thm:main: every fractional cover of cost at most `1/2` at a parameter `r`
gives an integral cover of cost at most `1/2` at `r / (25 · 512^4)`. -/
theorem reading_thm_main_budget [Nonempty X] (F : Set (Finset X)) (hF : NonemptyProperIncr F)
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (g : Finset X → ℝ) (hg : IsFracFn g)
    (hcov : F ⊆ fupcl g) (hcost : wcost g r ≤ 1 / 2) :
    PSmall (r / (25 * 512 ^ 4)) F := by
  sorry

open Classical in
/-- `μ_p(A) = P(X_p ∈ A)` for `X_p` containing each element independently with probability `p`.
On a finite `X` this is the finite sum over `H ∈ A` of `P(X_p = H) = p^{|H|} (1-p)^{|X \ H|}`.
The complement count `(univ \ H).card` is used so that no natural subtraction occurs. -/
noncomputable def muP (p : ℝ) (A : Set (Finset X)) : ℝ :=
  ∑ H ∈ Finset.univ.filter (fun H => H ∈ A), p ^ H.card * (1 - p) ^ (Finset.univ \ H).card

/-- `Bad_2(A) = {S ⊆ X : S ⊄ A_1 ∪ A_2 for all A_1, A_2 ∈ A}`. -/
def Bad2 (A : Set (Finset X)) : Set (Finset X) :=
  {S | ∀ A1 ∈ A, ∀ A2 ∈ A, ¬ S ⊆ A1 ∪ A2}

/-- Corollary cor:two-unions, with `C = 25 · 512^4` and `0 < p < 1`, `μ_p(A) > 1/2`; the cover
`G` with `Bad_2(A) ⊆ ⟨G⟩` and `∑ (p/(2C))^{|S|} ≤ 1/2` is the content of `PSmall`
at parameter `p / (2C)`. -/
theorem reading_cor_two_unions [Nonempty X] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set (Finset X)) (hA : 1 / 2 < muP p A) :
    PSmall (p / (2 * (25 * 512 ^ 4))) (Bad2 A) := by
  sorry

/-- The abstract, read as: there is a universal constant `C` such that, for every finite
nonempty `X` and every nonempty proper increasing `F ⊆ 2^X`, the fractional threshold is at most
`C` times the integral threshold (the same budget `1/2` in both). -/
theorem reading_abstract_thresholds :
    ∃ C : ℝ, ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] (F : Set (Finset Y)),
      NonemptyProperIncr F → ∀ q qf : ℝ, IsIntMax F q → IsFracMax F qf → qf ≤ C * q := by
  sorry

end Thresholds

/-! ### Discrete convexity (convexity.tex); the ground set is `Fin N`, i.e. `[N]` -/

section Convexity

/-- `E_k(D)`: the sets `S ⊆ [N]` with `S ⊄ D_1 ∪ ⋯ ∪ D_k` for all `D_1, …, D_k ∈ D`. A `k`-tuple
is a function `Fin k → Finset`, so repetitions are allowed. -/
def Ek {N : ℕ} (k : ℕ) (D : Set (Finset (Fin N))) : Set (Finset (Fin N)) :=
  {S | ∀ f : Fin k → Finset (Fin N), (∀ i, f i ∈ D) → ¬ S ⊆ Finset.univ.biUnion f}

/-- `G` covers `A`: every `S ∈ A` contains some `I ∈ G`. -/
def Covers {N : ℕ} (G : Finset (Finset (Fin N))) (A : Set (Finset (Fin N))) : Prop :=
  ∀ S ∈ A, ∃ I ∈ G, I ⊆ S

/-- `A` is `p`-small: some cover `G` with `c_p(G) = ∑_{I ∈ G} p^{|I|} ≤ 1/2`. -/
def PSmallC {N : ℕ} (p : ℝ) (A : Set (Finset (Fin N))) : Prop :=
  ∃ G : Finset (Finset (Fin N)), Covers G A ∧ ∑ I ∈ G, p ^ I.card ≤ 1 / 2

/-- Theorem thm:main of the convexity paper, with `k = 2^75`: if `μ_p(D) ≥ 1 - 1/k` then `E_k(D)`
is `p`-small. The family `D` is arbitrary. -/
theorem reading_conv_main (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (D : Set (Finset (Fin N))) (hD : 1 - 1 / ((2 ^ 75 : ℕ) : ℝ) ≤ muP p D) :
    PSmallC p (Ek (2 ^ 75) D) := by
  sorry

/-- The positive-selector consequence (as printed): for nonempty `T ⊆ [0,∞)^N`,
`φ(S) = sup_{t ∈ T} ∑_{i ∈ S} t_i` (in `ℝ≥0∞`), `M = E_{μ_p} φ` (weights
`p^{|D|}(1-p)^{|[N] \ D|}`), and `0 < M < ∞`, the set `{S : φ(S) ≥ k^2 M}` is `p`-small for
`k = 2^75`. -/
theorem reading_conv_selectors (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (T : Set (Fin N → ℝ)) (hTne : T.Nonempty) (hT : ∀ t ∈ T, ∀ i, 0 ≤ t i) :
    let φ : Finset (Fin N) → ENNReal := fun S => ⨆ t ∈ T, ENNReal.ofReal (∑ i ∈ S, t i)
    let M : ENNReal := ∑ D : Finset (Fin N),
      ENNReal.ofReal (p ^ D.card * (1 - p) ^ (Finset.univ \ D).card) * φ D
    0 < M → M < ⊤ → PSmallC p {S | ((2 ^ 75 : ℕ) : ENNReal) ^ 2 * M ≤ φ S} := by
  sorry

/-- The abstract, read as: there is a universal integer `k ≥ 1` such that, for every `N ≥ 1`
and every density `p ∈ (0,1)`, whenever `μ_p(D) ≥ 1 - 1/k`, the sets not contained in a union of
`k` members of `D` form a `p`-small family. -/
theorem reading_conv_abstract :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ D : Set (Finset (Fin N)), 1 - 1 / (k : ℝ) ≤ muP p D → PSmallC p (Ek k D) := by
  sorry

/-- Corollary cor:two-union: there is a universal `C ≥ 1` such that `μ_p(D) > 1/2` implies
`E_2(D)` is `(p/C)`-small. -/
theorem reading_conv_cor_two_union :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ D : Set (Finset (Fin N)), 1 / 2 < muP p D → PSmallC (p / C) (Ek 2 D) := by
  sorry

end Convexity

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, talagrand file)

1. Sets 2^X and 2^[N]: X is a `Fintype` with `DecidableEq`; generator families are
   `Finset (Finset X)` (finite, since 2^X is finite); the families F, A, D are `Set (Finset X)`.
   The convexity part uses `Fin N` for `[N]`, with `N ≥ 1` as printed.

2. Powers: `p ^ S.card` with `p : ℝ` (Monoid power) so `p ^ 0 = 1` for every real `p`, including
   `p = 0`, as printed. Parameters are restricted to `[0,1]` (or `(0,1)`) by the hypotheses.

3. Maxima q(F), q_f(F): read as "greatest element of the feasible set" (`IsGreatest`), not as
   `sSup`. The text proves the maxima exist (feasible sets contain 0 and are closed); our
   theorems take them as hypotheses, so they are vacuous if no maximum existed. That existence is
   not restated as a separate claim.

4. "Nonempty proper increasing family": `F.Nonempty`, `F ≠ Set.univ` (proper = not all of 2^X),
   and upward closed. For nonempty increasing F, properness is equivalent to `∅ ∉ F`, so the
   alternative reading gives the same class.

5. Fractional cover: `g : 2^X → [0,1]` as `Finset X → ℝ` with bounds `IsFracFn`; `⟨g⟩` is
   `{H : ∑_{S ⊆ H} g(S) ≥ 1}` summing over all subsets (including ∅) of H, as printed.
   `w(g,p) = ∑_{S ⊆ X} g(S) p^{|S|}` with the sum over all `S : Finset X`.

6. The "sentence after thm:main" is stated for `r ∈ [0,1]` (the parameter range of the text),
   with conclusion `PSmall (r / (25 · 512^4)) F`, which unfolds to an integral cover `G` with
   `F ⊆ ⟨G⟩` and `c_{r/C}(G) ≤ 1/2`.

7. Corollary cor:two-unions: `μ_p(A) = P(X_p ∈ A)` is the explicit finite sum over H ∈ A of
   `p^{|H|}(1-p)^{|X \ H|}` (product measure on a finite set; the complement count is
   `(univ \ H).card` to avoid natural subtraction). `Bad_2` ranges over all pairs A1, A2 in A
   (not necessarily distinct), as printed. The conclusion `PSmall (p/(2C)) (Bad2 A)` unfolds to
   `Bad_2(A) ⊆ ⟨G⟩` and `∑ (p/(2C))^{|S|} ≤ 1/2`. The text's proof needs `A` nonempty, which
   follows from `μ_p(A) > 1/2`; no monotonicity is assumed (none is in the statement).

8. Abstract (threshold paper): read as an existence of a universal constant `C` with the
   max-form comparison, quantifying over types `Y` with instances inside the `∀`. The printed
   constant is `25 · 512^4`; the abstract does not name it, so the reading is weaker than thm:main
   in form and equal in content.

9. Convexity: `E_k(D)` is defined with `k`-tuples `Fin k → Finset (Fin N)` (repetitions allowed,
   as printed); `D` is a `Set`, arbitrary. The cover notion `Covers` is "every `S ∈ A` contains
   some `I ∈ G`", and `c_ρ(G) = ∑ ρ^{|I|}`. `p`-small for convexity is `PSmallC`, which is
   the same notion as `PSmall` in the threshold part (written separately, as printed).

10. Theorem thm:main (convexity), `k = 2^75`: written with `k` as the natural number `2^75`, and
    `1 - 1/k` as a real with `k` cast from ℕ (k ≥ 1 so no division by zero). The statement
    does not quantify a universal constant: it is the printed one.

11. Positive selectors: `T ⊆ [0,∞)^N` as `Set (Fin N → ℝ)` with nonnegativity. `φ(S) = sup_{t∈T}
    ∑_{i∈S} t_i` is taken in `ENNReal` (`⨆ t ∈ T` over `ENNReal.ofReal` of the sum), so the
    supremum is never a junk real value; coordinates are nonnegative so `ofReal` is exact.
    `M = E_{μ_p} φ` is the finite sum over `D ⊆ [N]` with weight `p^{|D|}(1-p)^{|[N]\D|}`
    (`ofReal` of the product, which is nonnegative for `p ∈ (0,1)`). `0 < M < ∞` is a
    hypothesis, as printed. Product `0 * ⊤ = 0` in ENNReal is used if some weight is zero.
    The conclusion `{S : φ(S) ≥ k^2 M}` is `PSmallC p` on that set (`≥` written as `≤` on the
    left).

12. Corollary cor:two-union (convexity): `C` is existentially quantified with `1 ≤ C` (the
    text's "universal constant C ≥ 1"); the text's proof gives `C = 50 · 512^4` but the printed
    statement only says "there is a universal constant", so the reading keeps the existential.

13. Abstract (convexity): "a universal integer k": read as `∃ k : ℕ, 1 ≤ k`. The density
    quantifier `p ∈ (0,1)` is added (the abstract says "at the same density", which the theorem
    restricts to `(0,1)`); `N ≥ 1` is added as in the theorem. These two restrictions are my
    reading, not printed in the abstract.

14. Module-level junk avoidance: no natural subtraction (complement is a finset count), no
    division by zero (`1/k` with `k ≥ 1`, `p/(2C)` with `C > 0`), no `sSup`/`sInf` (IsGreatest
    and ENNReal `⨆`), no `Real.log`, no `tsum`, no measures or integrals in this file.
-/
