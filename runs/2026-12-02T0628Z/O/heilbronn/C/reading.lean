import Mathlib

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
