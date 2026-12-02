import Mathlib

/-! Target O, run 2026-12-02T0628Z: readers A, B, C of heilbronn, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0628Z/O/heilbronn/A/reading.lean

/-!
# Reader A: O94, a power improvement in the Heilbronn triangle lower bound

Blind reading of the introduction of the preprint (definitions of `Area`, `Δ(P)`, `Δ(n)`,
the almost `n^{-2}` formulation, the main theorem and its "in particular" consequences).
-/

namespace ReaderA

open Classical

/-- `Area(pqr) = (1/2) |det(q - p, r - p)|` for points of `ℝ²` (modelled as `ℝ × ℝ`). -/
noncomputable def area (p q r : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * |(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)|

/-- The closed unit square `[0,1]²`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Ordered triples of pairwise distinct points of `P`. -/
noncomputable def distinctTriples (P : Finset (ℝ × ℝ)) :
    Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  (P ×ˢ P ×ˢ P).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

theorem distinctTriples_nonempty {P : Finset (ℝ × ℝ)} (h : 3 ≤ P.card) :
    (distinctTriples P).Nonempty := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  exact ⟨(a, b, c), by simp [distinctTriples, ha, hb, hc, hab, hac, hbc]⟩

/-- `Δ(P)`: the minimum area over triples of distinct points of `P`, for `|P| ≥ 3`.
The hypothesis `3 ≤ |P|` is an argument, so the minimum is an honest `Finset.inf'` over a
nonempty finite set (no junk value).  Since `area` is invariant under permuting its three
arguments, the minimum over ordered triples of distinct points equals the minimum over
unordered triples `{p,q,r} ∈ (P choose 3)`. -/
noncomputable def DeltaP (P : Finset (ℝ × ℝ)) (h : 3 ≤ P.card) : ℝ :=
  (distinctTriples P).inf' (distinctTriples_nonempty h) (fun t => area t.1 t.2.1 t.2.2)

/-- The set of values `Δ(P)` over `P ⊆ [0,1]²` with `|P| = n` (empty unless `n ≥ 3`). -/
def deltaValues (n : ℕ) : Set ℝ :=
  {d | ∃ (P : Finset (ℝ × ℝ)) (h : 3 ≤ P.card), (↑P : Set (ℝ × ℝ)) ⊆ unitSquare ∧
    P.card = n ∧ d = DeltaP P h}

/-- `Δ(n) = max_{P ⊆ [0,1]², |P| = n} Δ(P)`, written as `sSup`.  For `n ≥ 3` the set
`deltaValues n` is nonempty and bounded above (all areas in the unit square are at most `1/2`),
so `sSup` is its true supremum, which the text says is attained (see `reading_Delta_max_exists`).
All statements below only use `Delta n` for `n ≥ 3`, so the junk value `sSup ∅ = 0`
(for `n < 3`) never enters. -/
noncomputable def Delta (n : ℕ) : ℝ := sSup (deltaValues n)

/-- The text's remark that the maximum defining `Δ(n)` exists (for `n ≥ 3`). -/
theorem reading_Delta_max_exists (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest (deltaValues n) (Delta n) := sorry

/-- The bound (intro:almost) for a fixed `ε`: there are constants `C_ε` and `n₀(ε)` with
`Δ(n) ≤ C_ε n^{-2+ε}` for `n ≥ n₀(ε)` (we also require `n ≥ 3`; enlarging `n₀` is harmless). -/
def AlmostBoundAt (ε : ℝ) : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), ∀ n : ℕ, 3 ≤ n → n₀ ≤ n → Delta n ≤ C * (n : ℝ) ^ (-2 + ε)

/-- The almost `n^{-2}` formulation (eq. intro:almost): for every `ε > 0` the bound holds. -/
def AlmostFormulation : Prop := ∀ ε : ℝ, 0 < ε → AlmostBoundAt ε

/-- The almost `n^{-2}` formulation as a theorem statement (it is what the paper disproves). -/
theorem reading_almost_formulation : AlmostFormulation := sorry

/-- Theorem 1.1 (intro:main). -/
theorem reading_main :
    ∃ (η c₁ : ℝ), 0 < η ∧ 0 < c₁ ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → c₁ * (n : ℝ) ^ (-2 + η) ≤ Delta n := sorry

/-- "In particular, `Δ(n) ≥ n^{-2+η/2}` for every sufficiently large `n`", with `η` the
exponent of Theorem 1.1. -/
theorem reading_in_particular_lower :
    ∃ (η c₁ : ℝ), 0 < η ∧ 0 < c₁ ∧ (∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → c₁ * (n : ℝ) ^ (-2 + η) ≤ Delta n) ∧
      ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (-2 + η / 2) ≤ Delta n := sorry

/-- The consequence: the bound (intro:almost) fails at `ε = η/2`, with `η` the exponent of
Theorem 1.1. -/
theorem reading_almost_fails_at_half_eta :
    ∃ (η c₁ : ℝ), 0 < η ∧ 0 < c₁ ∧ (∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → c₁ * (n : ℝ) ^ (-2 + η) ≤ Delta n) ∧
      ¬ AlmostBoundAt (η / 2) := sorry

/-- The abstract's "the almost `n^{-2}` upper-bound formulation ... is false". -/
theorem reading_almost_formulation_false : ¬ AlmostFormulation := sorry

end ReaderA

/-
Ambiguities and choices (Reader A).

1. Points of `ℝ²` are `ℝ × ℝ`; `det(q-p, r-p)` is the 2×2 determinant
   `(q₁-p₁)(r₂-p₂) - (q₂-p₂)(r₁-p₁)`.  The unit square is the closed square `[0,1] × [0,1]`.
2. `P` is a `Finset`, so points are automatically distinct and `|P|` is `Finset.card`
   (no `Nat.card`/`ncard` of a possibly infinite set).
3. Δ(P): the text minimises over unordered triples of distinct points.  I minimise over
   ordered triples of pairwise distinct points; `area` is symmetric under permutations, so the
   values agree.  Junk avoidance: `DeltaP` takes the proof `3 ≤ |P|` and uses `Finset.inf'`
   over a set proved nonempty (no `sInf`/`⨅` of an empty set).
4. Δ(n): written as `sSup` of the set of values `Δ(P)`.  Junk avoidance: for `n < 3` the set is
   empty, so every statement only evaluates `Delta n` at `n ≥ 3` (Theorem 1.1 has `n₀ ≥ 3`;
   `AlmostBoundAt` quantifies over `n ≥ 3`; the "in particular" uses `N ≥ 3`).  For `n ≥ 3`
   the set is nonempty and bounded above by `1/2`, so `sSup` is the genuine supremum; the
   text's claim that the maximum is attained is recorded separately as
   `reading_Delta_max_exists` (`IsGreatest`).  The main theorems do not depend on it: a lower
   bound on the supremum and an upper bound on it are meaningful whether or not it is attained.
5. Powers `n^{-2+η}` are `Real.rpow` with base `(n : ℝ) ≥ 3 > 0` in every use, so no negative
   or zero base occurs.
6. (intro:almost): "constants `C_ε` and `n₀(ε)`" — `C` is an arbitrary real (no sign is
   stated; it is forced positive anyway since `Δ(n) > 0` for `n ≥ 3`), `n₀` a natural number.
   The extra requirement `n ≥ 3` only enlarges `n₀`, which is harmless.
7. Theorem 1.1: `η, c₁ > 0` real, `n₀ ≥ 3` an integer (taken as `ℕ` since `n₀ ≥ 3`); `n`
   ranges over integers `≥ n₀`, i.e. naturals.  "Absolute constants" = existential quantifiers
   in front of everything.
8. "In particular": the `η` is the same exponent as in Theorem 1.1, so both "in particular"
   statements are stated as: there exist `η, c₁` witnessing Theorem 1.1 and, for the same `η`,
   the derived claim (eventual `n^{-2+η/2} ≤ Δ(n)`, resp. failure of (intro:almost) at
   `ε = η/2`).  The plain negation `¬ AlmostFormulation` (abstract) is a separate theorem.
   `reading_almost_formulation` states (intro:almost) itself as a theorem, as requested; it is
   the claim the paper refutes, i.e. the paper asserts its negation.
-/

-- ===== reader B: runs/2026-12-02T0628Z/O/heilbronn/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0628Z/O/heilbronn/C/reading.lean

/-!
Blind reading of the Heilbronn triangle lower bound (family heilbronn), written from the
excerpt of the paper alone. Points of the plane are pairs of reals. The claims are stated
as `sorry` theorems. See the comment block at the end for every ambiguity and choice.
-/

namespace ReaderC

/-- Area of the triangle with vertices p, q, r: the absolute value of the determinant of
(q - p, r - p), halved. -/
noncomputable def area (p q r : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * |(q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)|

/-- The closed unit square. -/
def unitSquare : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1}

/-- The set of areas of triangles spanned by three pairwise distinct points of P.
Ordered triples are used; the area is invariant under permuting the three points, so this
is the same set of values as over unordered triples. -/
def triangleAreas (P : Finset (ℝ × ℝ)) : Set ℝ :=
  {a | ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ a = area p q r}

/-- Delta(P) is the minimum area over the triangles of P, written as an infimum.
For a finite P with at least three points the set of values is finite and nonempty, so the
infimum is a minimum and not junk. For fewer than three points the set is empty and the
value is the junk value 0 of `sInf`; this case is never used below. -/
noncomputable def Delta (P : Finset (ℝ × ℝ)) : ℝ :=
  sInf (triangleAreas P)

/-- Delta(n) is the maximum of Delta(P) over the finite sets P in the unit square with
exactly n points, written as a supremum. For n at least three the set of values is nonempty
and bounded above (every triangle in the unit square has area at most one half), so the
supremum is genuine. For n below three every value is the junk value 0 and the result is
the junk value 0; the theorems below only use n at least three. -/
noncomputable def DeltaN (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ P : Finset (ℝ × ℝ), (∀ p ∈ P, p ∈ unitSquare) ∧ P.card = n ∧ x = Delta P}

/-- The almost n^{-2} formulation at a given exponent slack ε: there are constants C and
an integer threshold n₀ (at least three, see the comments) with Delta(n) at most
C times n to the power of minus two plus ε, for every integer n at least n₀. -/
def AlmostAt (ε : ℝ) : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → DeltaN n ≤ C * (n : ℝ) ^ (-2 + ε)

/-- The almost n^{-2} formulation (eq. intro:almost): for every positive ε, AlmostAt ε. -/
def AlmostFormulation : Prop :=
  ∀ ε : ℝ, 0 < ε → AlmostAt ε

/-- Theorem 1.1: there are absolute constants eta and c1, both positive, and an integer
n₀ at least three, such that Delta(n) is at least c1 times n to the power of minus two plus
eta, for every integer n at least n₀. -/
theorem reading_heilbronn_thm_1_1 :
    ∃ η c₁ : ℝ, 0 < η ∧ 0 < c₁ ∧
      ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → c₁ * (n : ℝ) ^ (-2 + η) ≤ DeltaN n :=
  sorry

/-- The "in particular" consequence of Theorem 1.1: Delta(n) is at least n to the power of
minus two plus eta over two, for all sufficiently large n. Here the constants come from the
hypothesis, which is the conclusion of Theorem 1.1 for the given eta and c1. -/
theorem reading_heilbronn_in_particular (η c₁ : ℝ) (hη : 0 < η) (hc : 0 < c₁)
    (h : ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → c₁ * (n : ℝ) ^ (-2 + η) ≤ DeltaN n) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (-2 + η / 2) ≤ DeltaN n :=
  sorry

/-- The almost n^{-2} formulation fails at the exponent slack eta over two: under the
conclusion of Theorem 1.1 for eta and c1, the statement AlmostAt (eta over two) is false. -/
theorem reading_heilbronn_almost_fails (η c₁ : ℝ) (hη : 0 < η) (hc : 0 < c₁)
    (h : ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → c₁ * (n : ℝ) ^ (-2 + η) ≤ DeltaN n) :
    ¬ AlmostAt (η / 2) :=
  sorry

end ReaderC

/-
AMBIGUITIES AND CHOICES (heilbronn)

1. Points. P is a Finset of ℝ × ℝ, with the condition that every point lies in the closed
   unit square. Finset gives finiteness, as the text requires P finite.

2. Area. Written literally as one half times the absolute value of the determinant of
   (q - p, r - p). The determinant is written out in coordinates.

3. Delta(P). Minimum over unordered triples of distinct points. Formalized as the infimum
   over ordered triples of pairwise distinct points of P. Because the area is invariant
   under permutation of the three points (absolute value of a determinant changes only by
   sign under swapping two of its columns), the set of values is the same. The minimum over
   a finite nonempty set is attained; the infimum equals the minimum for |P| at least 3.
   Junk value: for |P| below 3 there are no triangles and sInf of the empty set gives 0.
   The text does not define Delta for |P| below 3; the readings do not use that case.
   A collinear triple gives area 0 and so Delta(P) = 0, as the text says.

4. Delta(n). The text says the maximum exists. Formalized as sSup of the set of Delta(P)
   over finite P in the unit square with card P = n. Junk value: for n below 3 every P gives
   the junk value 0 for Delta, and then DeltaN n = 0. For n at least 3 the set is nonempty
   and bounded above by one half (not formalized; it is a claim about the area bound), so
   sSup is the genuine maximum. Real sSup on an unbounded set would be junk, and the set is
   bounded, so no junk value arises for n at least 3.

5. Real powers. n is a natural number cast to ℝ. The exponent -2 + ε is real, so the power is
   Real.rpow. Since every use has n at least n₀ and n₀ at least three, the base is positive,
   so there is no junk from rpow of a non-positive base.

6. Thresholds n₀. The text writes "an integer n₀ ≥ 3" in Theorem 1.1 and n₀(ε) without a
   stated lower bound in the almost formulation. I required 3 ≤ n₀ in AlmostAt as well.
   Requiring n₀ ≥ 3 changes nothing: any threshold can be increased. This also ensures
   that no small n with junk Delta enters the range.

7. Constants. In AlmostAt the constant C is an arbitrary real (the text says constant C_ε,
   without sign). I did not require positivity. A non-positive C gives a stronger, and here
   false, claim, so the choice does not create a vacuous truth. The almost formulation is
   stated for every ε > 0, following the text's "for every ε > 0".

8. Theorem 1.1. The text says absolute constants η, c1 > 0. Both are required positive.
   The threshold is an integer n₀ ≥ 3 and the inequality holds for every integer n ≥ n₀.

9. "In particular". The text says Δ(n) ≥ n^{-2+η/2} for every sufficiently large n. I stated
   it as a separate theorem with the constants given as hypotheses, so that the consequence
   is visible as following from the theorem. The text's "ratio tends to infinity" argument
   is not formalized; it is only an intermediate step.

10. Failure. The text says the lower bound contradicts (intro:almost) at ε = η/2. Formalized
    as ¬ AlmostAt (η / 2). The hypothesis includes the Theorem 1.1 conclusion for eta and c1.
    AlmostFormulation as a whole is not stated as a theorem; it is def-level, and ¬ AlmostAt
    (η/2) implies ¬ AlmostFormulation by taking ε = η/2 (positive).

11. Not pinned down by the excerpt. The excerpt does not say whether the constants in the
    almost formulation are allowed to depend on anything besides ε; it is read as "C_ε and
    n_0(ε) depend only on ε". The abstract, the Zakharov survey reference, and the other
    background (Roth, Komlos-Pintz-Szemeredi) are not formalized; they are citations.
-/
