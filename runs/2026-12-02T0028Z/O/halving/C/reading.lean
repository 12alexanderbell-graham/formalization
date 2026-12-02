import Mathlib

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
