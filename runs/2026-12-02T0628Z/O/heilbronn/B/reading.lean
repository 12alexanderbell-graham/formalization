import Mathlib

namespace ReaderB

open Real

/-- The closed unit square `[0,1]^2` in `ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- `Area(pqr) = 1/2 |det(q - p, r - p)|`, with `det` of the two column vectors written out. -/
noncomputable def area (p q r : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * |(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)|

/-- The set of areas of the triangles determined by a finite point set `P`
(over triples of pairwise distinct points of `P`; the area is symmetric, so ordered
distinct triples give the same set of values as unordered triples). -/
def triangleAreas (P : Finset (ℝ × ℝ)) : Set ℝ :=
  {a | ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ a = area p q r}

/-- `d = Δ(P)`: `d` is the least element of the (nonempty) set of triangle areas.
Relational, so there is no junk value of the minimum when `|P| < 3`:
then the set is empty and no `d` satisfies this. -/
def IsDeltaSet (P : Finset (ℝ × ℝ)) (d : ℝ) : Prop :=
  IsLeast (triangleAreas P) d

/-- `d = Δ(n)`: `d` is the greatest element of the set of values `Δ(P)` over
`P ⊆ [0,1]^2` with `|P| = n`. -/
def IsDeltaNum (n : ℕ) (d : ℝ) : Prop :=
  IsGreatest {x : ℝ | ∃ P : Finset (ℝ × ℝ), (↑P : Set (ℝ × ℝ)) ⊆ unitSquare ∧ P.card = n ∧
    IsDeltaSet P x} d

/-- The "almost `n^{-2}`" formulation (intro:almost): for every `ε > 0` there are
`C_ε` and `n₀(ε)` with `Δ(n) ≤ C_ε n^{-2+ε}` for `n ≥ n₀(ε)`. -/
def AlmostFormulation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℝ, IsDeltaNum n d →
    d ≤ C * (n : ℝ) ^ ((-2 : ℝ) + ε)

/-- The maximum defining `Δ(n)` exists (asserted in the text) for every `n ≥ 3`. -/
theorem reading_delta_exists : ∀ n : ℕ, 3 ≤ n → ∃ d : ℝ, IsDeltaNum n d := sorry

/-- Theorem 1.1. -/
theorem reading_main :
    ∃ η : ℝ, ∃ c₁ : ℝ, 0 < η ∧ 0 < c₁ ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ d : ℝ, IsDeltaNum n d →
        c₁ * (n : ℝ) ^ ((-2 : ℝ) + η) ≤ d := sorry

/-- "In particular, `Δ(n) ≥ n^{-2+η/2}` for every sufficiently large `n`", for the
constants of Theorem 1.1. -/
theorem reading_in_particular (η c₁ : ℝ) (hη : 0 < η) (hc : 0 < c₁) (n₀ : ℕ) (h3 : 3 ≤ n₀)
    (h : ∀ n : ℕ, n₀ ≤ n → ∀ d : ℝ, IsDeltaNum n d →
        c₁ * (n : ℝ) ^ ((-2 : ℝ) + η) ≤ d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℝ, IsDeltaNum n d →
      (n : ℝ) ^ ((-2 : ℝ) + η / 2) ≤ d := sorry

/-- The consequence: the formulation (intro:almost) fails at `ε = η/2` (for the constants of
Theorem 1.1; existence of `Δ(n)` for `n ≥ 3` is used, via `reading_delta_exists`). -/
theorem reading_almost_fails_at_half (η c₁ : ℝ) (hη : 0 < η) (hc : 0 < c₁) (n₀ : ℕ)
    (h3 : 3 ≤ n₀)
    (h : ∀ n : ℕ, n₀ ≤ n → ∀ d : ℝ, IsDeltaNum n d →
        c₁ * (n : ℝ) ^ ((-2 : ℝ) + η) ≤ d) :
    ¬ ∃ C : ℝ, ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ d : ℝ, IsDeltaNum n d →
      d ≤ C * (n : ℝ) ^ ((-2 : ℝ) + η / 2) := sorry

/-- The conclusion of the paper's abstract: the almost `n^{-2}` formulation is false. -/
theorem reading_almost_false : ¬ AlmostFormulation := sorry

/-!
Ambiguities and choices.

* Points are `ℝ × ℝ`; the unit square is `[0,1] × [0,1]`.
* `Area` is exactly the formula in the text (determinant of the vectors q - p, r - p, written out
  as a 2 by 2 determinant).
* `Δ(P)` is the minimum over unordered triples of distinct points. I range over ordered triples of
  pairwise distinct points of `P`; since the area is symmetric under permuting the points, the
  set of values is the same.
* Junk avoidance: neither `Finset.inf'` nor `sInf`/`sSup` is used. `Δ(P)` and `Δ(n)` are
  relations `IsDeltaSet P d` and `IsDeltaNum n d` built from `IsLeast`/`IsGreatest`, so for
  `|P| < 3` (resp. `n < 3`) no `d` is related and the statements quantifying over `d` are
  vacuous there. That the maximum exists for `n ≥ 3` is stated separately
  (`reading_delta_exists`), which makes the quantified statements non-vacuous. The text defines
  `Δ(P)` only for `|P| ≥ 3`; it defines `Δ(n)` implicitly for `n ≥ 3`.
* Uniqueness of `d` with `IsDeltaNum n d` is automatic (`IsGreatest.unique`).
* The powers `n^{-2+ε}` are `Real.rpow` with base `(n : ℝ)`; in all statements where it
  matters, `n ≥ 3` (via `n₀ ≥ 3` or the existence of `d`), so the base is positive. In
  `AlmostFormulation` the base `n` may be small but `IsDeltaNum n d` forces `n ≥ 3`, so no
  `rpow` of a non-positive base is ever evaluated on a non-vacuous instance.
* `C_ε` is a real constant, no sign condition (none is stated); `n₀(ε)` is a natural number.
* Theorem 1.1: "absolute constants η, c₁ > 0 and an integer n₀ ≥ 3" is rendered as
  existential quantification, with `n₀ : ℕ` and `3 ≤ n₀`. `η` is real; no upper bound on `η`
  (none in the text).
* "In particular, Δ(n) ≥ n^{-2+η/2} for every sufficiently large n" is stated for the constants
  provided by the theorem (as hypotheses) and concludes with some `N`. It is true
  because `c₁ n^{η/2} ≥ 1` for large `n`. The text then says the ratio goes to infinity,
  contradicting (intro:almost) at ε = η/2; this is `reading_almost_fails_at_half`, with the
  non-existence of `C, n₁` phrased as the negation of the instance of the formulation at
  `ε = η/2`. `reading_almost_false` is the unconditional form (the abstract's "is false"), which
  is the negation of the formulation for all `ε`; it needs Theorem 1.1 and `reading_delta_exists`.
* The theorem statements for `reading_in_particular` and `reading_almost_fails_at_half` are
  given with hypotheses instead of being derived from `reading_main`, to match the text's
  "for the constants of the theorem".
* The text's remark that a repeated point gives minimum area zero is not needed: `P` is a
  `Finset`, so its elements are distinct, and `|P| = n`.
-/

end ReaderB
