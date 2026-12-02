import Mathlib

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
