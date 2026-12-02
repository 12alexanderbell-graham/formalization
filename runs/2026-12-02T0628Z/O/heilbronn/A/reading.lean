import Mathlib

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
