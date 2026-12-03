import Mathlib

namespace ReaderB

open Polynomial

section Coxeter

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Bruhat order as the reflexive-transitive closure of the relation `x → t * x`
for a reflection `t` with `ℓ x < ℓ (t * x)` (left multiplication, as in the text). -/
def bruhatLE (cs : CoxeterSystem M W) : W → W → Prop :=
  Relation.ReflTransGen (fun x y => ∃ t, cs.IsReflection t ∧ y = t * x ∧ cs.length x < cs.length y)

/-- The Bruhat interval `[u, b]` as a type. -/
def Interval (cs : CoxeterSystem M W) (u b : W) : Type _ :=
  {x : W // bruhatLE cs u x ∧ bruhatLE cs x b}

/-- The order relation on the interval, induced from Bruhat order. -/
def Interval.le (cs : CoxeterSystem M W) (u b : W) : Interval cs u b → Interval cs u b → Prop :=
  fun x y => bruhatLE cs x.1 y.1

/-- A family `(P, R)` of polynomials indexed by pairs of elements satisfying the conventions
of the text: `P x x = R x x = 1`, both zero when `x ≰ y`, degree bound for `x < y`,
the `R`-recursion for every `s` with `s y < y`, and the reciprocity identity for `x ≤ y`
(the sum over the interval is stated for any finset enumerating the interval, so it is
vacuous rather than junk if the interval were infinite). -/
def IsKLFamily (cs : CoxeterSystem M W) (P R : W → W → ℤ[X]) : Prop :=
  (∀ x, P x x = 1 ∧ R x x = 1) ∧
  (∀ x y, ¬ bruhatLE cs x y → P x y = 0 ∧ R x y = 0) ∧
  (∀ x y, bruhatLE cs x y → x ≠ y →
      ∀ n : ℕ, (P x y).coeff n ≠ 0 → 2 * n + cs.length x < cs.length y) ∧
  (∀ (s : B) (x y : W), cs.length (cs.simple s * y) < cs.length y →
      R x y =
        if cs.length (cs.simple s * x) < cs.length x then R (cs.simple s * x) (cs.simple s * y)
        else (X - 1) * R x (cs.simple s * y) + X * R (cs.simple s * x) (cs.simple s * y)) ∧
  (∀ x y, bruhatLE cs x y → ∀ S : Finset W, (∀ z, z ∈ S ↔ bruhatLE cs x z ∧ bruhatLE cs z y) →
      Polynomial.reflect (cs.length y - cs.length x) (P x y) = ∑ z ∈ S, R x z * P z y)

/-- Extra sanity claim (not asked): the conventions determine `(P, R)` uniquely. -/
theorem readingKLFamily_existsUnique {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : ∃! PR : (W → W → ℤ[X]) × (W → W → ℤ[X]), IsKLFamily cs PR.1 PR.2 :=
  sorry

/-- Theorem 1.1. -/
theorem readingTheorem1_1
    {B B' : Type*} {W W' : Type*} [Group W] [Group W'] {M : CoxeterMatrix B}
    {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    (u b : W) (u' b' : W') (hub : bruhatLE cs u b) (hub' : bruhatLE cs' u' b')
    (ι : RelIso (Interval.le cs u b) (Interval.le cs' u' b'))
    (P R : W → W → ℤ[X]) (P' R' : W' → W' → ℤ[X])
    (hKL : IsKLFamily cs P R) (hKL' : IsKLFamily cs' P' R') :
    P u b = P' u' b' :=
  sorry

/-- Corollary `cor:all-subintervals`: `P` and `R` are preserved on all subintervals. -/
theorem readingCorollaryAllSubintervals
    {B B' : Type*} {W W' : Type*} [Group W] [Group W'] {M : CoxeterMatrix B}
    {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    (u b : W) (u' b' : W') (hub : bruhatLE cs u b) (hub' : bruhatLE cs' u' b')
    (ι : RelIso (Interval.le cs u b) (Interval.le cs' u' b'))
    (P R : W → W → ℤ[X]) (P' R' : W' → W' → ℤ[X])
    (hKL : IsKLFamily cs P R) (hKL' : IsKLFamily cs' P' R')
    (x y : Interval cs u b) (hxy : Interval.le cs u b x y) :
    P x.1 y.1 = P' (ι x).1 (ι y).1 ∧ R x.1 y.1 = R' (ι x).1 (ι y).1 :=
  sorry

end Coxeter

/-
AMBIGUITIES AND CHOICES

* Coxeter systems: Mathlib's `CoxeterSystem M W` with `M : CoxeterMatrix B`, B an arbitrary type
  (`Type*`), W an arbitrary group. So infinite W and infinite S are covered (every Coxeter system is
  of this form). `B` and `B'` and `W`, `W'` are independent, possibly different universes.
* Length: `cs.length` (Mathlib). Reflections: `cs.IsReflection` (Mathlib, conjugates of simples).
* Bruhat order: my own def, reflexive-transitive closure of x -> t*x for reflections t with
  length x < length (t*x). Left multiplication used; for Coxeter groups left and right give the
  same order, and the relation is only a preorder a priori in Lean (antisymmetry is a theorem).
* Interval: subtype of W; its order is `Interval.le`; an isomorphism is `RelIso` (bijection
  preserving and reflecting the order, no labels). Hypotheses u <= b are given as `bruhatLE`.
* Polynomials: ℤ[X], per the brief (the text says over ℝ; KL polynomials have integer
  coefficients and ℤ → ℝ is injective, so equality is unaffected; R polynomials too).
* P is not defined as a function: the theorems quantify over ALL families (P, R) satisfying
  `IsKLFamily` (the conventions in the text). No `Classical.choose`, hence no junk value. If no such
  family existed the theorems would be vacuous; if several existed they would assert more than the
  text. To exclude both, `readingKLFamily_existsUnique` states existence and uniqueness
  (an extra claim, true by Kazhdan-Lusztig; the text relies on it).
* Degree condition: stated on coefficients, `2n + ℓ x < ℓ y` whenever coeff n ≠ 0, i.e.
  deg P < (ℓ y - ℓ x)/2, without ℕ-subtraction, division or natDegree of 0. Only for x < y.
* Reciprocity: q^d P(q^{-1}) is `Polynomial.reflect d P` with d = ℓ y - ℓ x (ℕ-subtraction, but
  ℓ x ≤ ℓ y when x ≤ y, so it is the true difference; it is only used under bruhatLE x y).
  Since deg P < d/2 <= d, reflect d is exactly q^d P(1/q). The sum over x ≤ z ≤ y is over any
  Finset S enumerating the interval (finite in truth).
* R-recursion: stated for ALL x y (also x ≰ y) and every s with s y < y, as the text does not
  restrict; this is consistent with R = 0 off the order by the lifting property. Hypothesis is
  `ℓ (s * y) < ℓ y`.
* R polynomial identity "Together with the degree condition ... fixes P": I include the reciprocity
  as part of the family and the R-recursion; R_{x,y} normalization R_{x,x}=1.
* Corollary: for x ≤ y in the interval (via the interval order), P and R agree under ι.
* Not covered: nothing on equal-parameter vs unequal; Mathlib has no Bruhat order, so mine is
  unverified against the standard one (e.g. subword property).
-/

end ReaderB
