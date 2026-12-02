import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of halving, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0028Z/O/halving/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0028Z/O/halving/B/reading.lean

namespace ReaderB

open Finset

/-- Points of the plane are `ℝ × ℝ`. -/
abbrev Pt := ℝ × ℝ

/-- No three distinct points of `P` are collinear (Mathlib's `Collinear`). -/
def NoThreeCollinear (P : Finset Pt) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear ℝ ({p, q, r} : Set Pt)

/-- Signed side of `r` with respect to the line through `p`, `q` (cross product). -/
def side (p q r : Pt) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- `{p,q}` is a halving pair of `P`: exactly `(n-2)/2` other points in each open halfplane,
written `2 * count + 2 = n` (no natural subtraction). -/
def IsHalvingPair (P : Finset Pt) (p q : Pt) : Prop :=
  p ∈ P ∧ q ∈ P ∧ p ≠ q ∧
  2 * (P.filter (fun r => 0 < side p q r)).card + 2 = P.card ∧
  2 * (P.filter (fun r => side p q r < 0)).card + 2 = P.card

open Classical in
/-- The finite set of unordered halving pairs. -/
noncomputable def halvingPairs (P : Finset Pt) : Finset (Sym2 Pt) :=
  P.sym2.filter (fun s => ∃ p q, s = s(p, q) ∧ IsHalvingPair P p q)

/-- `h(P)`. -/
noncomputable def h (P : Finset Pt) : ℕ := (halvingPairs P).card

/-- Theorem 1.1. -/
theorem readingTheorem1_1 :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
      ∀ P : Finset Pt, P.card = n → NoThreeCollinear P →
        (h P : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
  sorry

/-! ### Generic configurations, switches, `S_k(P)` -/

/-- Two determined segments (pairs of distinct points of `P`) have a proper intersection point `x`
(interior to both) that lies on a third determined segment. This is the forbidden situation. -/
def BadTriple (P : Finset Pt) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P, ∃ e ∈ P, ∃ f ∈ P, ∃ x : Pt,
    a ≠ b ∧ c ≠ d ∧ e ≠ f ∧ s(a, b) ≠ s(c, d) ∧ s(e, f) ≠ s(a, b) ∧ s(e, f) ≠ s(c, d) ∧
    x ∈ openSegment ℝ a b ∧ x ∈ openSegment ℝ c d ∧ x ∈ segment ℝ e f

/-- Generic: no three collinear; first coordinates distinct; determined slopes distinct
(slopes compared by cross-multiplication, no division); no proper intersection of two
determined segments lies on a third determined segment. -/
def Generic (P : Finset Pt) : Prop :=
  NoThreeCollinear P ∧
  (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) ∧
  (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ t ∈ P, p ≠ q → r ≠ t →
      (q.2 - p.2) * (t.1 - r.1) = (t.2 - r.2) * (q.1 - p.1) → s(p, q) = s(r, t)) ∧
  ¬ BadTriple P

/-- Value of `y - s x` at a point. -/
def val (s : ℝ) (p : Pt) : ℝ := p.2 - s * p.1

/-- The marked set at slope `s` and rank `k`: points having fewer than `k` points of strictly
smaller `y - s x`. For `s` not a determined slope of a generic `P` the values are pairwise distinct,
so this is exactly the set of the `k` points with smallest values (no sorting, no ties). -/
noncomputable def marked (P : Finset Pt) (k : ℕ) (s : ℝ) : Finset Pt :=
  P.filter (fun p => (P.filter (fun q => val s q < val s p)).card < k)

/-- `s` is the slope of some determined pair of `P` (written without division). -/
def IsDeterminedSlope (P : Finset Pt) (s : ℝ) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ q.2 - p.2 = s * (q.1 - p.1)

/-- The sweep switches at the determined pair `{p,q}` (slope `t = (q.2-p.2)/(q.1-p.1)`, with
`p.1 ≠ q.1` required, so no division by zero) if the marked set just left of `t` differs from the
marked set just right of `t`. -/
def IsSwitch (P : Finset Pt) (k : ℕ) (p q : Pt) : Prop :=
  p ∈ P ∧ q ∈ P ∧ p.1 ≠ q.1 ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ s s' : ℝ,
    (q.2 - p.2) / (q.1 - p.1) - δ < s → s < (q.2 - p.2) / (q.1 - p.1) →
    (q.2 - p.2) / (q.1 - p.1) < s' → s' < (q.2 - p.2) / (q.1 - p.1) + δ →
    ¬ IsDeterminedSlope P s → ¬ IsDeterminedSlope P s' →
    marked P k s ≠ marked P k s'

open Classical in
/-- `S_k(P)`: number of switches as the slope ranges over `ℝ` (unordered pairs, one per
determined slope in a generic configuration). -/
noncomputable def S (P : Finset Pt) (k : ℕ) : ℕ :=
  (P.sym2.filter (fun e => ∃ p q, e = s(p, q) ∧ IsSwitch P k p q)).card

/-- Theorem 1.2 (uniform bound over all ranks). -/
theorem readingTheorem1_2 :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ P : Finset Pt, P.card = N → Generic P →
      ∀ k : ℕ, k ≤ N → (S P k : ℝ) ≤ C * (N : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
  sorry

/-! ### Corollary: `k`-sets and levels -/

/-- `A` is a `k`-set of `Q`: a `k`-point subset strictly separated from `Q \ A` by a line
`{a x + b y = c}`. -/
def IsKSet (Q A : Finset Pt) (k : ℕ) : Prop :=
  A ⊆ Q ∧ A.card = k ∧ ∃ a b c : ℝ,
    (∀ p ∈ A, a * p.1 + b * p.2 < c) ∧ (∀ p ∈ Q \ A, c < a * p.1 + b * p.2)

open Classical in
/-- Number of `k`-sets of `Q`. -/
noncomputable def kSetCount (Q : Finset Pt) (k : ℕ) : ℕ :=
  ((Q.powerset).filter (fun A => IsKSet Q A k)).card

/-- Lines `y = a x + b` as pairs `(a,b)`; nonvertical by construction.
An arrangement: no two parallel (slopes `a` distinct), no three concurrent. -/
def IsGeneralArrangement (L : Finset (ℝ × ℝ)) : Prop :=
  (∀ l ∈ L, ∀ m ∈ L, l.1 = m.1 → l = m) ∧
  ∀ l ∈ L, ∀ m ∈ L, ∀ o ∈ L, l ≠ m → l ≠ o → m ≠ o →
    ¬ ∃ x y : ℝ, y = l.1 * x + l.2 ∧ y = m.1 * x + m.2 ∧ y = o.1 * x + o.2

/-- `Λ_k(L)`: closure of the points lying on some line of `L` with exactly `k` lines of `L`
strictly below them. -/
def level (L : Finset (ℝ × ℝ)) (k : ℕ) : Set (ℝ × ℝ) :=
  closure {z | ∃ l ∈ L, z.2 = l.1 * z.1 + l.2 ∧
    (L.filter (fun m => m.1 * z.1 + m.2 < z.2)).card = k}

/-- Vertices of the chain: points of `Λ_k` where two (distinct) lines of `L` cross. -/
def levelVertices (L : Finset (ℝ × ℝ)) (k : ℕ) : Set (ℝ × ℝ) :=
  {z ∈ level L k | ∃ l ∈ L, ∃ m ∈ L, l ≠ m ∧ z.2 = l.1 * z.1 + l.2 ∧ z.2 = m.1 * z.1 + m.2}

/-- Edge pieces: connected components of the chain with its vertices removed. -/
abbrev levelEdges (L : Finset (ℝ × ℝ)) (k : ℕ) : Type :=
  ConnectedComponents ↥(level L k \ levelVertices L k)

/-- Corollary (planar `k`-sets and straight-line levels). The level bound includes finiteness of
the vertex set and the set of edge pieces, so `Set.ncard`/`Nat.card` cannot silently be `0`. -/
theorem readingCorollary :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C₀ : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k → 2 * k ≤ n →
      (∀ Q : Finset Pt, Q.card = n → NoThreeCollinear Q →
        (kSetCount Q k : ℝ) ≤ C₀ * (n : ℝ) * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3 - ε₀)) ∧
      (∀ L : Finset (ℝ × ℝ), L.card = n → IsGeneralArrangement L →
        (levelVertices L k).Finite ∧ Finite (levelEdges L k) ∧
        ((levelVertices L k).ncard + Nat.card (levelEdges L k) : ℝ) ≤
          C₀ * (n : ℝ) * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3 - ε₀)) := by
  sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES
* Points: ℝ × ℝ (not EuclideanSpace) so cross products are explicit. "No three collinear" uses
  Mathlib's `Collinear ℝ {p,q,r}` for distinct p,q,r in P.
* Halving pair {p,q}: p ≠ q in P, and the number of points of P with positive cross product and with
  negative cross product are each (n-2)/2, written 2*count+2 = n (no ℕ subtraction; n even is implicit
  and also assumed in the theorem). "Open halfplane" = strictly positive / negative cross product.
  Unordered pairs are Sym2 elements; the predicate is symmetric in p,q. h(P) = card of that Finset.
  Classical decidability is used only for the filter.
* Theorem 1.1: ε>0, C real, n₀ natural, for all even n ≥ n₀ and P with card n, no three collinear.
  n^(4/3 - ε) is Real.rpow with positive base n (n ≥ 1 if n₀ ≥ 1; for n = 0 the base 0 is harmless:
  P is empty; the claim at n=0 is 0 ≤ C*0^(..), and 0^x = 0 or 1 -- a possible junk spot only when
  n₀ = 0; the quantifier ∃ n₀ lets one take n₀ ≥ 1, so this does not weaken the claim).
* Generic: (1) no three collinear; (2) first coordinates distinct; (3) determined slopes distinct:
  for pairs (p,q),(r,t) of distinct points with equal slope, the unordered pairs coincide;
  slopes are compared by cross multiplication (no division; division is only used after (2) holds,
  in IsSwitch where p.1 ≠ q.1 is required); (4) "no proper intersection of two determined segments
  lies on a third determined segment": I read "proper intersection" as a point in the open segments
  of both (relative interiors) of two different pairs, and "third segment" as a pair different from both,
  with the closed segment. BadTriple is the negation of this.
* Marked set at slope s, rank k: the k points with smallest y - s x. Defined as points with
  fewer than k strictly smaller values; this equals the k smallest iff values are distinct, which
  holds for s not a determined slope of a generic configuration. No sorting, no sInf.
* Switch: a change of the marked set as s increases, "exchange of one point for another".
  I formalize it as: the marked set on a small interval just left of the determined slope t of a pair
  differs from the one just right of t. In a generic configuration the determined slopes are distinct, so
  each switch is attributed to exactly one pair, and S_k(P) counts those pairs. I do not say that
  exactly one point is exchanged (that is a consequence under genericity). The condition "not a determined
  slope" for s,s' restricts to the sweep's domain; since δ may be shrunk the existential is
  equivalent to the intended local statement.
  The claim "at the middle rank, halving pairs are exactly the switches" is not stated as a theorem.
  Ranks 0 and N: S_k = 0 (not stated). "activity" of an interval is not defined (not used in any
  theorem in the excerpt, only motivating).
* Theorem 1.2: N ≥ 1, generic N-point P, 0 ≤ k ≤ N; bound C N^(4/3-ε).
* Corollary: k-set = k-point subset A of Q strictly separable by a line {a x + b y = c} from Q \ A
  (a,b not both zero is automatic when 1 ≤ k < n: strict inequalities on both sides force it; for the
  range 1≤k≤n/2, n ≥ 2 both sides are nonempty). Count = number of subsets in the powerset of Q.
  1 ≤ k ≤ n/2 written 2k ≤ n. Bound C₀ n (k+1)^(1/3-ε₀), rpow of positive base.
* Level complexity: lines y = a x + b encoded as pairs (a,b) in a Finset (so the n lines are distinct;
  "no parallel pair" = distinct slopes; "no three concurrent" = no common point).
  Λ_k = topological closure in ℝ×ℝ of points on lines with exactly k lines of L strictly below
  (strictly below meaning smaller y at the same x). comp = number of vertices + number of edge pieces:
  vertices = points of Λ_k where two lines of L cross (in general position these are exactly the bends);
  edge pieces = connected components of Λ_k minus its vertices (including unbounded rays).
  This vertex/edge definition is my reading of "vertices and edge pieces of this polygonal chain" -- the text
  does not define them further. To avoid Nat.card/ncard = 0 for infinite sets I assert Finite in the conclusion.
* Not written: nothing is omitted; the shallow-cutting remark and the final sentence about pseudolines
  and segments are non-claims / commentary and are not formalized.
-/

-- ===== reader C: runs/2026-12-02T0028Z/O/halving/C/reading.lean

namespace ReaderC

open Finset Filter Classical

/-!
Blind reading C of the planar halving excerpt (target O74).
Points of the plane are ℝ × ℝ. Finite point sets are Finset (ℝ × ℝ).
-/

/-- No three collinear: for distinct p, q, r of P the orientation determinant is nonzero. -/
def NoThreeCollinear (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
    (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ≠ 0

/-- Signed side of r relative to the directed line from p to q; positive means left. -/
def side (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Number of points of P (other than p, q) in the left open halfplane of line pq. -/
noncomputable def leftCount (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : ℕ :=
  (P.filter (fun r => r ≠ p ∧ r ≠ q ∧ 0 < side p q r)).card

/-- Number of points of P (other than p, q) in the right open halfplane of line pq. -/
noncomputable def rightCount (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : ℕ :=
  (P.filter (fun r => r ≠ p ∧ r ≠ q ∧ side p q r < 0)).card

/-- p q is a halving pair of P: each open halfplane contains exactly (n-2)/2 points,
written without subtraction or division as 2 * count + 2 = n, where n = |P|. -/
noncomputable def IsHalvingPair (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  2 * leftCount P p q + 2 = P.card ∧ 2 * rightCount P p q + 2 = P.card

/-- h(P): the number of unordered halving pairs, counted as 2-element subsets T of P
containing two distinct points p, q with IsHalvingPair P p q. -/
noncomputable def halvingCount (P : Finset (ℝ × ℝ)) : ℕ :=
  ((P.powersetCard 2).filter
    (fun T => ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ IsHalvingPair P p q)).card

/-- Theorem 1.1: there are absolute constants eps > 0, C, n0 such that for every even n ≥ n0
and every n-point P in the plane with no three collinear, h(P) ≤ C n^(4/3 - eps). -/
theorem reading_O74_thm11 :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
      ∀ P : Finset (ℝ × ℝ), P.card = n → NoThreeCollinear P →
        (halvingCount P : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
  sorry

/-- Generic configuration: no three collinear; distinct first coordinates; distinct slopes
of determined segments; and no proper intersection of two determined segments (open
segments) lying on a third determined segment (closed segment). "Determined segment" is a
segment between two distinct points of P; pairs are compared as unordered pairs. -/
def IsGeneric (P : Finset (ℝ × ℝ)) : Prop :=
  NoThreeCollinear P ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1) ∧
  (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, p.1 < q.1 → r.1 < s.1 →
      ¬ ((p = r ∧ q = s) ∨ (p = s ∧ q = r)) →
      (q.2 - p.2) * (s.1 - r.1) ≠ (s.2 - r.2) * (q.1 - p.1)) ∧
  (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, ∀ u ∈ P, ∀ v ∈ P,
      p.1 < q.1 → r.1 < s.1 → u.1 < v.1 →
      ¬ ((p = r ∧ q = s) ∨ (p = s ∧ q = r)) →
      ¬ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) →
      ¬ ((u = r ∧ v = s) ∨ (u = s ∧ v = r)) →
      ∀ x : ℝ × ℝ, x ∈ openSegment ℝ p q → x ∈ openSegment ℝ r s → x ∉ segment ℝ u v)

/-- Slope of the segment from p to q (a junk value 0 when p.1 = q.1; only used for
generic P, where all determined segments are non-vertical). -/
noncomputable def slope (p q : ℝ × ℝ) : ℝ := (q.2 - p.2) / (q.1 - p.1)

/-- The marked set at slope s: the k points with smallest values of y - s x. The rank of p is
the number of points with strictly smaller value; for s not a determined slope of a generic
P all values are distinct, so this is exactly the k-smallest set. -/
noncomputable def markedSet (P : Finset (ℝ × ℝ)) (k : ℕ) (s : ℝ) : Finset (ℝ × ℝ) :=
  P.filter (fun p => (P.filter (fun q => q.2 - s * q.1 < p.2 - s * p.1)).card < k)

/-- A switch at slope σ: the marked set is constant on a punctured interval just left of σ,
constant on one just right of σ, and the two constant values differ. -/
noncomputable def IsSwitchAt (P : Finset (ℝ × ℝ)) (k : ℕ) (σ : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∀ s ∈ Set.Ioo (σ - ε) σ, ∀ t ∈ Set.Ioo (σ - ε) σ, markedSet P k s = markedSet P k t) ∧
    (∀ s ∈ Set.Ioo σ (σ + ε), ∀ t ∈ Set.Ioo σ (σ + ε), markedSet P k s = markedSet P k t) ∧
    markedSet P k (σ - ε / 2) ≠ markedSet P k (σ + ε / 2)

/-- S_k(P): the number of switches as the slope ranges over all of ℝ. Each switch happens at
a determined slope, so we count determined 2-subsets {p, q} whose slope is a switch slope. -/
noncomputable def switchCount (P : Finset (ℝ × ℝ)) (k : ℕ) : ℕ :=
  ((P.powersetCard 2).filter
    (fun T => ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ IsSwitchAt P k (slope p q))).card

/-- Theorem 1.2: uniform over all ranks. There are absolute eps > 0 and C such that for every
N ≥ 1, every generic N-point planar P and every 0 ≤ k ≤ N, S_k(P) ≤ C N^(4/3 - eps). -/
theorem reading_O74_thm12 :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∀ P : Finset (ℝ × ℝ), P.card = N → IsGeneric P →
        ∀ k : ℕ, k ≤ N →
          (switchCount P k : ℝ) ≤ C * (N : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
  sorry

/-- The number of k-sets of Q: k-point subsets T ⊂ Q strictly separated from Q \ T by a line
a x + b y + c = 0 (with (a, b) ≠ (0, 0)); the side of T is positive, the rest negative. -/
noncomputable def kSetCount (Q : Finset (ℝ × ℝ)) (k : ℕ) : ℕ :=
  ((Q.powersetCard k).filter
    (fun T => ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (∀ p ∈ T, 0 < a * p.1 + b * p.2 + c) ∧
      (∀ p ∈ Q, p ∉ T → a * p.1 + b * p.2 + c < 0))).card

/-- Lines of an arrangement of nonvertical lines are given as (m, b) for y = m x + b.
Level set: points on some line of L with exactly k lines of L strictly below them. -/
noncomputable def levelSet (L : Finset (ℝ × ℝ)) (k : ℕ) : Set (ℝ × ℝ) :=
  {p | (∃ ℓ ∈ L, p.2 = ℓ.1 * p.1 + ℓ.2) ∧
    (L.filter (fun ℓ => ℓ.1 * p.1 + ℓ.2 < p.2)).card = k}

/-- Vertices of the chain: points of the closure of the level that lie on two distinct lines. -/
noncomputable def levelVertices (L : Finset (ℝ × ℝ)) (k : ℕ) : Set (ℝ × ℝ) :=
  {p | p ∈ closure (levelSet L k) ∧
    ∃ ℓ1 ∈ L, ∃ ℓ2 ∈ L, ℓ1 ≠ ℓ2 ∧ p.2 = ℓ1.1 * p.1 + ℓ1.2 ∧ p.2 = ℓ2.1 * p.1 + ℓ2.2}

/-- comp(Λ_k(L)): number of vertices plus number of connected components of the remaining
part (edge pieces). Junk: Set.ncard and Nat.card give 0 on infinite sets. -/
noncomputable def levelComp (L : Finset (ℝ × ℝ)) (k : ℕ) : ℕ :=
  (levelVertices L k).ncard +
    Nat.card (ConnectedComponents
      (↥(closure (levelSet L k) \ levelVertices L k : Set (ℝ × ℝ))))

/-- No parallel pair: distinct lines have distinct slopes. -/
def NoParallel (L : Finset (ℝ × ℝ)) : Prop :=
  ∀ ℓ1 ∈ L, ∀ ℓ2 ∈ L, ℓ1 ≠ ℓ2 → ℓ1.1 ≠ ℓ2.1

/-- No three concurrent: no point lies on three distinct lines of L. -/
def NoThreeConcurrent (L : Finset (ℝ × ℝ)) : Prop :=
  ∀ p : ℝ × ℝ, ∀ ℓ1 ∈ L, ∀ ℓ2 ∈ L, ∀ ℓ3 ∈ L, ℓ1 ≠ ℓ2 → ℓ1 ≠ ℓ3 → ℓ2 ≠ ℓ3 →
    ¬ (p.2 = ℓ1.1 * p.1 + ℓ1.2 ∧ p.2 = ℓ2.1 * p.1 + ℓ2.2 ∧ p.2 = ℓ3.1 * p.1 + ℓ3.2)

/-- Corollary: for 2 ≤ n, 1 ≤ k ≤ n/2 (written 2k ≤ n), the k-sets of an n-point no-three-
collinear Q number at most C0 n (k+1)^(1/3 - eps0), and the same bound holds for comp of the
level of any arrangement of n nonvertical lines with no parallel pair and no three concurrent. -/
theorem reading_O74_cor :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ C0 : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k → 2 * k ≤ n →
      (∀ Q : Finset (ℝ × ℝ), Q.card = n → NoThreeCollinear Q →
        (kSetCount Q k : ℝ) ≤ C0 * (n : ℝ) * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3 - ε0)) ∧
      (∀ L : Finset (ℝ × ℝ), L.card = n → NoParallel L → NoThreeConcurrent L →
        (levelComp L k : ℝ) ≤ C0 * (n : ℝ) * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3 - ε0)) := by
  sorry

/-
Comment block: ambiguities, choices, and what could not be written (reading C, O74).

1. Points: ℝ × ℝ; sets are Finset (ℝ × ℝ). "No three collinear" is the nonvanishing of the
   orientation determinant for distinct triples.
2. Halving pair: "exactly (n-2)/2 other points in each open halfplane". I wrote this as
   2 * count + 2 = n for each side (n = |P|), avoiding ℕ subtraction and division. Points on
   the line are excluded from both counts; with no three collinear there are none.
3. h(P): unordered pairs are 2-element subsets T of P with a halving pair inside. The
   excerpt says "distinct pairs determine distinct lines", so this counts halving lines too.
   Junk: none; Finset.card is exact.
4. Theorem 1.1: "absolute constants eps > 0, C < ∞, n0": I use ∃ eps > 0, ∃ C : ℝ (no
   positivity forced on C), ∃ n0 : ℕ. The real exponent 4/3 - eps is applied to n : ℝ ≥ 0,
   with n = 0 giving 0 ^ x = 0 and h = 0, so there is no junk. Even n is Even.
5. Generic configuration. Excerpt: no three collinear; distinct first coordinates; distinct
   determined slopes; no proper intersection of two determined segments on a third
   determined segment. I wrote:
   - "determined segment" = segment between two distinct points of P, compared as unordered
     pairs, so p.1 < q.1 orients each pair uniquely (no separate orientation check needed);
   - "distinct slopes": compared by cross-multiplication, valid since first coordinates are
     distinct (so the division in `slope` is never by zero for generic P);
   - "proper intersection": the two segments meet at a point of their open segments; the
     third segment is the closed segment `segment ℝ u v`; the third must differ from both.
   Note: the excerpt's "proper intersection" is my reading; a shared endpoint is not a
   proper intersection under this reading.
6. Rank and marked set: the marked set at slope s is the k points with smallest y - s x.
   I wrote it as {p : fewer than k points have strictly smaller value}. For generic P and s
   not a determined slope, values are distinct, so this is exactly k points. k = 0 gives
   the empty set; k = N gives P.
7. Switch: the excerpt says "switch" is an exchange when the marked set changes as the slope
   increases, and S_k(P) counts all switches over slopes in (-infinity, +infinity). I encode
   a switch at σ as: there is ε > 0 such that the marked set is constant on the left punctured
   interval and constant on the right punctured interval, and the two values differ.
   This is an interpretation: the excerpt does not define "switch" exactly as a change
   at a single slope. For generic P, switches occur only at determined slopes, and I
   count each determined 2-subset whose slope is a switch slope once. The excerpt's
   "one point for another" exchange is not separately encoded; for generic P at a single
   determined slope only one pair swaps, so the set change is an exchange.
8. S_k(P) uses a real slope ranging over all of ℝ. The excerpt says the marked set is
   taken for slopes s distinct from determined slopes; my switch definition only evaluates
   marked sets at slopes within small punctured intervals, avoiding determined slopes
   for small ε, so this agrees.
9. Theorem 1.2: "for every integer N ≥ 1, every generic N-point configuration, every k with
   0 ≤ k ≤ N". I quantify over N ≥ 1, P with card N, IsGeneric P, and k ≤ N. The exponent
   4/3 - eps is applied to N : ℝ ≥ 1, so no junk. Uniform over all ranks as in the text.
10. Corollary, k-sets: "1 ≤ k ≤ n/2" is 2k ≤ n. A k-set is a k-point subset T of Q strictly
    separated from Q \ T by a line a x + b y + c = 0 with (a,b) ≠ (0,0); I take T on the positive
    side (the negative side is covered by replacing (a,b,c) by its negative). The bound is
    C0 n (k+1)^(1/3 - eps0) with n as a real factor.
11. Corollary, levels: I could write the level set Λ_k(L) as the closure of points lying on
    a line of L with exactly k lines of L strictly below. Lines are (m, b) for y = m x + b;
    since they are nonvertical, every line has this form. The "vertices and edge pieces"
    count is my choice: vertices are points of Λ_k lying on two distinct lines, and edge pieces
    are the connected components of Λ_k minus its vertices. I believe this matches the
    polygonal-chain count, but the excerpt does not define the count precisely, so this is a
    reading. Set.ncard and Nat.card are 0 on infinite sets (junk not reached for finite L).
12. The corollary's "for every integer n ≥ 2" and "1 ≤ k ≤ n/2" are used for both statements.
    The comp statement's hypotheses: L of card n, no parallel pair, no three concurrent. The
    excerpt says "no parallel pair and no three concurrent" for the arrangement; I encoded these
    as NoParallel and NoThreeConcurrent.
13. Nothing in the reading theorems is left unwritten, except that the constant C0, eps0 and
    the level-count definition rely on my choice of vertex and edge-piece notion described in 11.
14. Real powers: (k+1) and n are positive reals in every use, so no rpow of a negative base.
15. Decidability: `open Classical` is used so that filters over Prop-valued conditions on reals
    and existentials elaborate; this does not change any meaning.
-/

end ReaderC
