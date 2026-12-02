import Mathlib

/-!
# Blind reading A of O74: a power saving for planar halving lines

Everything below is written from the excerpt only. Points of the plane are pairs `(x, y)` of
reals, i.e. elements of `ℝ × ℝ`.
-/

namespace ReaderA

open scoped Classical

/-! ## Basic planar notions -/

/-- Orientation: positive iff `r` is strictly to the left of the directed line `p → q`,
negative iff strictly to the right, zero iff `p, q, r` are collinear. For `p ≠ q`, the two open
halfplanes of the line `pq` are `{orient p q · > 0}` and `{orient p q · < 0}`. -/
def orient (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- No three (distinct) points of `P` are collinear. -/
def NoThreeCollinear (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear ℝ ({p, q, r} : Set (ℝ × ℝ))

/-! ## Halving pairs and `h(P)` -/

/-- `{p, q}` is a halving pair of `P` (with `n = |P|` even): `p ≠ q` in `P` and the line `pq`
leaves exactly `(n-2)/2` other points of `P` in each open halfplane. Written as
`2 * count + 2 = n` (no natural subtraction or division). -/
def IsHalvingPair (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  p ∈ P ∧ q ∈ P ∧ p ≠ q ∧
    2 * (P.filter (fun r => 0 < orient p q r)).card + 2 = P.card ∧
    2 * (P.filter (fun r => orient p q r < 0)).card + 2 = P.card

/-- `h(P)`: the number of unordered halving pairs (two-element subsets `{p, q}` of `P`). -/
noncomputable def h (P : Finset (ℝ × ℝ)) : ℕ :=
  ((P.powersetCard 2).filter (fun s => ∃ p q, s = {p, q} ∧ IsHalvingPair P p q)).card

/-- Theorem 1.1. There exist absolute constants `ε > 0`, `C < ∞`, `n₀` such that for every even
`n ≥ n₀` and every `n`-point set `P ⊂ ℝ²` with no three collinear, `h(P) ≤ C n^(4/3 - ε)`. -/
theorem reading_thm_1_1 :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (C : ℝ) (n₀ : ℕ), ∀ P : Finset (ℝ × ℝ),
      Even P.card → n₀ ≤ P.card → NoThreeCollinear P →
        (h P : ℝ) ≤ C * (P.card : ℝ) ^ ((4 : ℝ) / 3 - ε) :=
  sorry

/-! ## Generic configurations, switches, `S_k(P)` -/

/-- A configuration is *generic*: no three points collinear; first coordinates distinct;
determined slopes distinct (the segments of two different unordered pairs never have equal slope;
written by cross-multiplication); no proper intersection of two determined segments (a point
interior to both) lies on a third determined segment. -/
def IsGeneric (P : Finset (ℝ × ℝ)) : Prop :=
  NoThreeCollinear P ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1) ∧
  (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, p ≠ q → r ≠ s →
      ({p, q} : Finset (ℝ × ℝ)) ≠ {r, s} →
      (q.2 - p.2) * (s.1 - r.1) ≠ (s.2 - r.2) * (q.1 - p.1)) ∧
  (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, ∀ t ∈ P, ∀ u ∈ P, p ≠ q → r ≠ s → t ≠ u →
      ({p, q} : Finset (ℝ × ℝ)) ≠ {r, s} → ({p, q} : Finset (ℝ × ℝ)) ≠ {t, u} →
      ({r, s} : Finset (ℝ × ℝ)) ≠ {t, u} →
      ∀ z, z ∈ openSegment ℝ p q → z ∈ openSegment ℝ r s → z ∉ segment ℝ t u)

/-- The slope of the segment `pq`; only used when `p.1 ≠ q.1`. -/
noncomputable def slope (p q : ℝ × ℝ) : ℝ := (q.2 - p.2) / (q.1 - p.1)

/-- The determined slopes of `P` (pairs with equal first coordinates, which do not occur in a
generic configuration, are excluded, so no division by zero occurs). -/
noncomputable def detSlopes (P : Finset (ℝ × ℝ)) : Finset ℝ :=
  (P.offDiag.filter (fun pq => pq.1.1 ≠ pq.2.1)).image (fun pq => slope pq.1 pq.2)

/-- The marked set at slope `s` and rank `k`: the points `p` with fewer than `k` points of `P`
having a strictly smaller value of `y - s x`. When `s` is not a determined slope these values
are pairwise distinct, so this is exactly the set of the `k` points with the smallest values. -/
noncomputable def marked (P : Finset (ℝ × ℝ)) (k : ℕ) (s : ℝ) : Finset (ℝ × ℝ) :=
  P.filter (fun p => (P.filter (fun q => q.2 - s * q.1 < p.2 - s * p.1)).card < k)

/-- A switch occurs at the determined slope `σ`: the marked set just before `σ` differs from the
marked set just after `σ` (sampled at slopes `s₁ < σ < s₂` with no other determined slope in
`[s₁, s₂]`; the marked set is constant between consecutive determined slopes). -/
def IsSwitchAt (P : Finset (ℝ × ℝ)) (k : ℕ) (σ : ℝ) : Prop :=
  ∃ s₁ s₂ : ℝ, s₁ < σ ∧ σ < s₂ ∧ (∀ τ ∈ detSlopes P, τ ≠ σ → τ < s₁ ∨ s₂ < τ) ∧
    marked P k s₁ ≠ marked P k s₂

/-- `S_k(P)`: the total number of switches as the slope ranges from `-∞` to `+∞`. -/
noncomputable def S (P : Finset (ℝ × ℝ)) (k : ℕ) : ℕ :=
  ((detSlopes P).filter (fun σ => IsSwitchAt P k σ)).card

/-- Theorem 1.2 (uniform bound over all ranks). -/
theorem reading_thm_1_2 :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ P : Finset (ℝ × ℝ), P.card = N →
      IsGeneric P → ∀ k : ℕ, k ≤ N →
        (S P k : ℝ) ≤ C * (N : ℝ) ^ ((4 : ℝ) / 3 - ε) :=
  sorry

/-! ## `k`-sets and levels -/

/-- `T` is a `k`-set of `Q`: a `k`-point subset strictly separable from the remaining points by
a line `a x + b y = c` (`(a, b) ≠ 0`). -/
def IsKSet (Q : Finset (ℝ × ℝ)) (k : ℕ) (T : Finset (ℝ × ℝ)) : Prop :=
  T ⊆ Q ∧ T.card = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧ ∀ p ∈ Q \ T, c < a * p.1 + b * p.2

/-- The number of `k`-sets of `Q`. -/
noncomputable def numKSets (Q : Finset (ℝ × ℝ)) (k : ℕ) : ℕ :=
  ((Q.powersetCard k).filter (fun T => IsKSet Q k T)).card

/-- A nonvertical line `y = m x + b` is stored as `(m, b)`; an arrangement is a finite set of them. -/
def OnLine (ℓ : ℝ × ℝ) (z : ℝ × ℝ) : Prop := z.2 = ℓ.1 * z.1 + ℓ.2

/-- The line `ℓ` lies strictly below the point `z`. -/
def LineBelow (ℓ : ℝ × ℝ) (z : ℝ × ℝ) : Prop := ℓ.1 * z.1 + ℓ.2 < z.2

/-- `Λ_k(L)`: the closure of the points on the lines of `L` with exactly `k` lines of `L`
strictly below them. -/
def level (L : Finset (ℝ × ℝ)) (k : ℕ) : Set (ℝ × ℝ) :=
  closure {z | (∃ ℓ ∈ L, OnLine ℓ z) ∧ (L.filter (fun ℓ => LineBelow ℓ z)).card = k}

/-- Vertices of the chain `Λ_k(L)`: its points lying on two distinct lines of `L`. -/
def levelVertices (L : Finset (ℝ × ℝ)) (k : ℕ) : Set (ℝ × ℝ) :=
  {z ∈ level L k | ∃ ℓ₁ ∈ L, ∃ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ ∧ OnLine ℓ₁ z ∧ OnLine ℓ₂ z}

/-- `comp(Λ_k(L))`: the number of vertices plus the number of edge pieces (connected components
of the chain with its vertices removed), as an extended natural number (`⊤` would mean
infinitely many; the corollary asserts a finite value). -/
noncomputable def levelComp (L : Finset (ℝ × ℝ)) (k : ℕ) : ℕ∞ :=
  (levelVertices L k).encard +
    ENat.card (ConnectedComponents ↥(level L k \ levelVertices L k))

/-- The arrangement has no parallel pair and no three concurrent lines. -/
def IsSimpleArrangement (L : Finset (ℝ × ℝ)) : Prop :=
  (∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ℓ₁.1 ≠ ℓ₂.1) ∧
  (∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ∀ ℓ₃ ∈ L, ℓ₁ ≠ ℓ₂ → ℓ₁ ≠ ℓ₃ → ℓ₂ ≠ ℓ₃ →
      ¬ ∃ z, OnLine ℓ₁ z ∧ OnLine ℓ₂ z ∧ OnLine ℓ₃ z)

/-- Corollary (planar `k`-sets and straight-line levels). -/
theorem reading_cor_k_sensitive :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C₀ : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k → 2 * k ≤ n →
      (∀ Q : Finset (ℝ × ℝ), Q.card = n → NoThreeCollinear Q →
        (numKSets Q k : ℝ) ≤ C₀ * n * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3 - ε₀)) ∧
      (∀ L : Finset (ℝ × ℝ), L.card = n → IsSimpleArrangement L →
        ∃ m : ℕ, levelComp L k = m ∧ (m : ℝ) ≤ C₀ * n * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3 - ε₀)) :=
  sorry

end ReaderA

/-
## Ambiguities and choices

* Setting. Points are `ℝ × ℝ`; a configuration is a `Finset`, so its points are distinct and
  `n = |P|`. Collinearity uses Mathlib's `Collinear ℝ {p, q, r}`.
* Halving pair. The two open halfplanes of the line through `p ≠ q` are the sign classes of the
  orientation determinant. "Exactly `(n-2)/2` other points in each open halfplane" is written
  `2 * count + 2 = n` for each halfplane, avoiding natural subtraction and division. Points in an
  open halfplane are automatically different from `p, q`. The condition is symmetric in `p, q`.
  `h(P)` counts two-element subsets `{p, q}` of `P` that are halving pairs (unordered).
* Theorem 1.1. Constants `ε > 0`, `C` (a real number, so `C < ∞`), `n₀ : ℕ`; for every `P` with
  `|P|` even, `|P| ≥ n₀`, no three collinear. The exponent is a real power `n^(4/3 - ε)` with
  nonnegative base `n`, so `Real.rpow` is used only at nonnegative bases (no junk).
* Generic. "Determined slopes are distinct": for different unordered pairs `{p,q} ≠ {r,s}` the
  slopes differ, written cross-multiplied, `(q_y - p_y)(s_x - r_x) ≠ (s_y - r_y)(q_x - p_x)`,
  which (given distinct first coordinates) is equivalent and involves no division. "Proper
  intersection of two determined segments" is read as a common point of the two open segments
  (a crossing at a point interior to both). "Lies on a third determined segment" uses the closed
  segment of a third, different, unordered pair (open vs closed makes no difference given no
  three collinear). The three pairs are required pairwise different as unordered pairs.
* Marked set. "The `k` points with smallest values of `y - s x`" is written as the points with
  fewer than `k` points having a strictly smaller value; for `s` not a determined slope the values
  are pairwise distinct and this is exactly the `k` smallest (for `k ≤ N`). It is only ever
  evaluated at non-determined slopes in `IsSwitchAt`.
* Switch, `S_k(P)`. The marked set can change only when `s` crosses a determined slope, and is
  constant between consecutive ones. A switch at the determined slope `σ` means the marked set
  just below `σ` differs from the one just above `σ`, sampled at `s₁ < σ < s₂` with no other
  determined slope in `[s₁, s₂]` (such `s₁, s₂` are then not determined slopes). In a generic
  configuration each determined slope comes from exactly one pair, so at most one exchange
  happens at a time, and counting slopes at which the marked set changes counts switches.
  `S_k(P)` counts these over all determined slopes (the sweep from `-∞` to `+∞`). The text's
  statement that a change "exchanges one point for another" is a fact about generic
  configurations, not part of the definition. Determined slopes only use pairs with distinct first
  coordinates, so `slope` never divides by zero where it matters (and in a generic configuration
  all pairs qualify). The "activity" parameter is not needed for the statements and is not defined.
* Theorem 1.2. For all `N ≥ 1`, all generic `P` with `|P| = N`, all `0 ≤ k ≤ N` (`k : ℕ`, so
  `0 ≤ k` is automatic): `S_k(P) ≤ C N^(4/3 - ε)`, with `ε > 0` and `C` real.
* `k`-set. A `k`-point subset `T ⊆ Q` with a line `a x + b y = c`, `(a, b) ≠ (0, 0)`, having `T`
  strictly on one side and `Q \ T` strictly on the other. The count ranges over `k`-subsets.
* Levels. A nonvertical line is `y = m x + b`, stored as `(m, b)`; `L` is a `Finset`, so its lines
  are distinct and `|L| = n`. "No parallel pair": distinct slopes. "No three concurrent": no point
  on three distinct lines. "Exactly `k` lines strictly below the point `z`" counts lines `ℓ` with
  `ℓ(z_x) < z_y`. `Λ_k(L)` is the topological closure in `ℝ²` of the set of points on lines of `L`
  with exactly `k` lines strictly below.
* `comp(Λ_k(L))` ("the total number of vertices and edge pieces of this polygonal chain"). This is
  the part with no Mathlib counterpart; my definition: vertices are the points of `Λ_k(L)` lying
  on two distinct lines of `L` (arrangement vertices on the chain; under the simplicity hypotheses
  each of them is a genuine turning point of the chain, since near a vertex only its two lines are
  present and the level passes from one to the other); edge pieces are the connected components
  of `Λ_k(L)` minus its vertices (open segments and two rays). Both counts are taken in `ℕ∞`
  (`Set.encard`, `ENat.card`), so an infinite count is `⊤` rather than a junk `0`; the corollary
  asserts that the total equals a natural number `m` satisfying the bound, which excludes `⊤`.
* Corollary. One pair of constants `ε₀ > 0`, `C₀` serves both statements ("the same bound
  holds"). Range: `n ≥ 2`, `1 ≤ k ≤ n/2`, written `2 k ≤ n` (no division). The `k`-set statement
  quantifies over `Q` with `|Q| = n` and no three collinear; the level statement over simple
  arrangements of `n` nonvertical lines with the same `k`. The power `(k+1)^(1/3 - ε₀)` has a
  positive base.
* Not stated: the claim that at the middle rank halving pairs are exactly the switches, and
  `S_0(P) = S_N(P) = 0` (remarks, not requested).
-/
