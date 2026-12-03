import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Reader A: combinatorial invariance of Kazhdan–Lusztig polynomials (O129)

Coxeter systems are Mathlib's `CoxeterSystem M W` for a `CoxeterMatrix B` over an arbitrary
index type `B` (so infinite `S` and infinite `W` are allowed, and the entry `0` encodes
`m = ∞`). Bruhat order, intervals, the R- and KL-polynomials are defined below from the text.
-/

open Polynomial LaurentPolynomial

namespace ReaderA

universe uB uW uB' uW'

variable {B : Type uB} {W : Type uW} [Group W] {M : CoxeterMatrix B}

/-- One upward Bruhat edge `x → t x`: `t` a reflection and `ℓ(x) < ℓ(t x)`. -/
def bruhatStep (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ y = t * x ∧ cs.length x < cs.length y

/-- Strict Bruhat order: transitive closure of upward Bruhat edges. -/
def bruhatLT (cs : CoxeterSystem M W) (x y : W) : Prop :=
  Relation.TransGen (bruhatStep cs) x y

/-- Bruhat order `x ≤ y`: reflexive–transitive closure of upward Bruhat edges. -/
def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  Relation.ReflTransGen (bruhatStep cs) x y

/-- The Bruhat interval `[u,b] = {x ∈ W : u ≤ x ≤ b}` as a type. -/
def BruhatInterval (cs : CoxeterSystem M W) (u b : W) : Type uW :=
  {x : W // bruhatLE cs u x ∧ bruhatLE cs x b}

/-- The interval carries the restriction of Bruhat order (no labels). -/
instance (cs : CoxeterSystem M W) (u b : W) : LE (BruhatInterval cs u b) :=
  ⟨fun x y => bruhatLE cs x.1 y.1⟩

/-- The predicate saying that `(R, P)` is the family of equal-parameter R-polynomials and
Kazhdan–Lusztig polynomials of `cs`, with exactly the normalizations of the Conventions
subsection. The family is pinned down by these conditions; existence and uniqueness are
stated separately (`reading_KL_exists_unique`). -/
structure IsKLFamily (cs : CoxeterSystem M W) (R P : W → W → ℤ[X]) : Prop where
  /-- `P_{x,x} = R_{x,x} = 1`. -/
  R_self : ∀ x, R x x = 1
  P_self : ∀ x, P x x = 1
  /-- Both polynomials vanish when `x ≰ y`. -/
  R_zero : ∀ x y, ¬ bruhatLE cs x y → R x y = 0
  P_zero : ∀ x y, ¬ bruhatLE cs x y → P x y = 0
  /-- `deg P_{x,y} < d(x,y)/2` for `x < y`, written coefficientwise without division:
  every nonzero coefficient sits in a degree `k` with `2k < ℓ(y) - ℓ(x)`. -/
  P_deg : ∀ x y, bruhatLT cs x y → ∀ k : ℕ, (P x y).coeff k ≠ 0 →
    2 * k + cs.length x < cs.length y
  /-- The R-recursion, for `s ∈ S` with `s y < y`. -/
  R_rec_down : ∀ (x y : W) (i : B), bruhatLT cs (cs.simple i * y) y →
    bruhatLT cs (cs.simple i * x) x →
    R x y = R (cs.simple i * x) (cs.simple i * y)
  R_rec_up : ∀ (x y : W) (i : B), bruhatLT cs (cs.simple i * y) y →
    bruhatLT cs x (cs.simple i * x) →
    R x y = (X - 1) * R x (cs.simple i * y) + X * R (cs.simple i * x) (cs.simple i * y)
  /-- Reciprocity `q^{d(x,y)} P_{x,y}(q⁻¹) = ∑_{x ≤ z ≤ y} R_{x,z}(q) P_{z,y}(q)`, in Laurent
  polynomials, with the sum over an explicit finite set equal to the interval. -/
  reciprocity : ∀ x y, bruhatLE cs x y →
    ∃ F : Finset W, (∀ z, z ∈ F ↔ bruhatLE cs x z ∧ bruhatLE cs z y) ∧
      T ((cs.length y : ℤ) - (cs.length x : ℤ)) * invert (toLaurent (P x y)) =
        toLaurent (∑ z ∈ F, R x z * P z y)

/-- Background (KL79, not claimed by the excerpt): the family exists and is unique.
Stated so that the main theorems below are not vacuous. -/
theorem reading_KL_exists_unique (cs : CoxeterSystem M W) :
    (∃ R P : W → W → ℤ[X], IsKLFamily cs R P) ∧
    ∀ R P R₁ P₁ : W → W → ℤ[X], IsKLFamily cs R P → IsKLFamily cs R₁ P₁ →
      R = R₁ ∧ P = P₁ := sorry

variable {B' : Type uB'} {W' : Type uW'} [Group W'] {M' : CoxeterMatrix B'}

/-- Theorem 1.1 (combinatorial invariance). Arbitrary Coxeter systems `(W,S)`, `(W',S')`,
`u ≤ b`, `u' ≤ b'`, an order isomorphism `[u,b] ≃o [u',b']`; then `P_{u,b} = P'_{u',b'}`,
for the (unique) KL families of the two systems. -/
theorem reading_main (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    (u b : W) (u' b' : W') (_hub : bruhatLE cs u b) (_hub' : bruhatLE cs' u' b')
    (_ι : BruhatInterval cs u b ≃o BruhatInterval cs' u' b')
    (R P : W → W → ℤ[X]) (R' P' : W' → W' → ℤ[X])
    (_hKL : IsKLFamily cs R P) (_hKL' : IsKLFamily cs' R' P') :
    P u b = P' u' b' := sorry

/-- Corollary `cor:all-subintervals`: the isomorphism preserves `P_{x,y}` for all
`u ≤ x ≤ y ≤ b`, and also the corresponding R-polynomials. -/
theorem reading_cor_all_subintervals (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    (u b : W) (u' b' : W')
    (ι : BruhatInterval cs u b ≃o BruhatInterval cs' u' b')
    (R P : W → W → ℤ[X]) (R' P' : W' → W' → ℤ[X])
    (_hKL : IsKLFamily cs R P) (_hKL' : IsKLFamily cs' R' P') :
    ∀ x y : BruhatInterval cs u b, x ≤ y →
      P x.1 y.1 = P' (ι x).1 (ι y).1 ∧ R x.1 y.1 = R' (ι x).1 (ι y).1 := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES (Reader A)

1. Coxeter systems. I use Mathlib's `CoxeterSystem M W` with `M : CoxeterMatrix B` for an
   arbitrary type `B` (S = range of `cs.simple`). `B` may be infinite and `W` may be infinite;
   `M i j = 0` encodes `m_{ij} = ∞` (the relation `(s_i s_j)^0 = 1` is empty). So "arbitrary
   Coxeter systems" are covered. The two systems live in independent universes.
2. Length: Mathlib's `cs.length`. Reflections: Mathlib's `cs.IsReflection` (conjugates of
   simple reflections).
3. Bruhat order: defined as the reflexive–transitive closure of upward edges `x → t x` with `t`
   a reflection and `ℓ(x) < ℓ(t x)` (the excerpt's "upward Bruhat edge x → tx, tx > x", with
   "tx > x" read as the length increase; reflections multiply on the left as in the text).
   Not the subword property. Strict order = transitive closure; for a step the length strictly
   increases, so strict order is irreflexive.
4. In the R-recursion the text writes `sy < y`, `sx < x`, `sx > x` in Bruhat order; I use my
   Bruhat order literally (for simple `s` this coincides with comparing lengths). The text
   states the recursion without the hypothesis `x ≤ y`; I impose it for all `x` (with
   `R = 0` off `x ≤ y`), which is the standard form. The case `sx = x` cannot occur.
5. Degree condition `deg P < d(x,y)/2` written as: every nonzero coefficient index `k`
   satisfies `2k + ℓ(x) < ℓ(y)`; no ℕ subtraction, no division, no `natDegree` of 0, no
   `degree = ⊥` issue.
6. `q^{d} P(q⁻¹)`: computed in `LaurentPolynomial ℤ` via `T d * invert (toLaurent P)`, with
   `d = (ℓ y : ℤ) - ℓ x` in ℤ (no truncated subtraction, no `Polynomial.reflect` junk).
7. The reciprocity sum `∑_{x≤z≤y}` is over a `Finset` required to equal the interval; this
   builds finiteness of intervals into the predicate instead of a `finsum` that would be 0 on
   infinite support.
8. Defining P: not by `Classical.choose`. P (and R) are arbitrary functions satisfying the
   predicate `IsKLFamily`; the theorems quantify over all such families. To keep this from
   being vacuous, `reading_KL_exists_unique` states existence and uniqueness (a classical
   result of Kazhdan–Lusztig, referenced but not claimed in the excerpt).
9. Coefficients: the KL/R polynomials are taken in `ℤ[q]` (they are integral). The excerpt's
   remark "Polynomial rings are over ℝ" concerns the root-label polynomial rings used in the
   proof; equality in ℤ[q] is equivalent to equality in ℝ[q].
10. Interval isomorphism: an `OrderIso` between the subtypes `[u,b]`, `[u',b']` with the
   restricted Bruhat order (bijection preserving and reflecting order, no labels or roots).
   The hypotheses `u ≤ b`, `u' ≤ b'` are kept in Theorem 1.1 though the conclusion is
   meaningful without them.
11. The corollary is stated for `x ≤ y` in `[u,b]`; I quantify over interval elements, so
   `u ≤ x ≤ y ≤ b` is automatic. "Preserves the corresponding R-polynomials" is read as
   `R_{x,y} = R'_{ι x, ι y}` on the same pairs.
12. The excerpt's claim that `[u,b]` is a finite graded poset of rank `ℓ(b) - ℓ(u)` is not
   stated as a theorem (it is background, not one of the listed claims).
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading C of the excerpt `klinvariance.tex` (combinatorial invariance of
equal-parameter Kazhdan-Lusztig polynomials). Coxeter systems are Mathlib's
`CoxeterSystem`; Bruhat order, intervals, order isomorphisms and the
KL/R-polynomial conventions are written here from the excerpt.
-/

namespace ReaderC

open Polynomial

section Defs

variable {B : Type} {W : Type} [Group W]

/-- Upward Bruhat edge x → t * x: t a reflection with ℓ(x) < ℓ(t x).
The excerpt writes the edge as x → t x (left multiplication). -/
def BruhatEdge (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ y = t * x ∧ cs.length x < cs.length y

/-- Bruhat order: the reflexive-transitive closure of the upward Bruhat edges. -/
def BruhatLE (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (x y : W) : Prop :=
  Relation.ReflTransGen (BruhatEdge M cs) x y

/-- The interval [u, b] = {x ∈ W : u ≤ x ≤ b}, as a type (its poset structure is
the restriction of `BruhatLE`). -/
def BruhatInterval (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (u b : W) : Type :=
  {x : W // BruhatLE M cs u x ∧ BruhatLE M cs x b}

/-- `e` is an isomorphism of interval posets: a bijection that preserves and reflects
the order (no labels). -/
def IsIntervalOrderIso {B' W' : Type} [Group W'] {M : CoxeterMatrix B}
    {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    {u b : W} {u' b' : W'}
    (e : BruhatInterval M cs u b ≃ BruhatInterval M' cs' u' b') : Prop :=
  ∀ x y : BruhatInterval M cs u b, BruhatLE M cs x.1 y.1 ↔ BruhatLE M' cs' (e x).1 (e y).1

/-- The pair (P, R) of ℤ[q]-valued families on W satisfying the excerpt's conventions:
P_{x,x} = R_{x,x} = 1; both vanish when x ≰ y; for x < y, deg P_{x,y} < d(x,y)/2
(written as: the coefficient of q^i vanishes whenever d ≤ 2i); the R-recursion for
every s ∈ S with sy < y; and reciprocity q^d P_{x,y}(q^{-1}) = Σ_{x ≤ z ≤ y} R_{x,z} P_{z,y}
(written with `Polynomial.reflect d`, and with the finiteness of [x, y] stated
explicitly). Existence and uniqueness of such a pair are NOT proved here. -/
def IsKLPair (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (P R : W → W → ℤ[X]) : Prop :=
  (∀ x : W, P x x = 1 ∧ R x x = 1) ∧
  (∀ x y : W, ¬ BruhatLE M cs x y → P x y = 0 ∧ R x y = 0) ∧
  (∀ x y : W, BruhatLE M cs x y → x ≠ y →
      ∀ i : ℕ, cs.length y - cs.length x ≤ 2 * i → (P x y).coeff i = 0) ∧
  (∀ (i : B) (x y : W), cs.length (cs.simple i * y) < cs.length y →
      R x y = if cs.length (cs.simple i * x) < cs.length x
        then R (cs.simple i * x) (cs.simple i * y)
        else (X - 1) * R x (cs.simple i * y) + X * R (cs.simple i * x) (cs.simple i * y)) ∧
  (∀ x y : W, BruhatLE M cs x y →
      Set.Finite {z : W | BruhatLE M cs x z ∧ BruhatLE M cs z y} ∧
      reflect (cs.length y - cs.length x) (P x y) =
        ∑ᶠ z ∈ {z : W | BruhatLE M cs x z ∧ BruhatLE M cs z y}, R x z * P z y)

end Defs

/-- Theorem 1.1 (combinatorial invariance). Two Coxeter systems (possibly different,
possibly infinite, with arbitrary index types), intervals [u, b] and [u', b'] with
u ≤ b and u' ≤ b', an order isomorphism between them, and any KL pairs (P, R) on
each system: P_{u,b} = P'_{u',b'}. -/
theorem reading_thm_1_1 {B B' W W' : Type} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    (u b : W) (u' b' : W')
    (hub : BruhatLE M cs u b) (hub' : BruhatLE M' cs' u' b')
    (P R : W → W → ℤ[X]) (hPR : IsKLPair M cs P R)
    (P' R' : W' → W' → ℤ[X]) (hPR' : IsKLPair M' cs' P' R')
    (hiso : ∃ e : BruhatInterval M cs u b ≃ BruhatInterval M' cs' u' b',
      IsIntervalOrderIso cs cs' e) :
    P u b = P' u' b' := sorry

/-- Corollary (cor:all-subintervals): every order isomorphism [u, b] → [u', b']
preserves P and R on every subinterval: for x ≤ y in [u, b],
P_{x,y} = P'_{ι x, ι y} and R_{x,y} = R'_{ι x, ι y}. -/
theorem reading_cor_all_subintervals {B B' W W' : Type} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    (u b : W) (u' b' : W')
    (P R : W → W → ℤ[X]) (hPR : IsKLPair M cs P R)
    (P' R' : W' → W' → ℤ[X]) (hPR' : IsKLPair M' cs' P' R')
    (e : BruhatInterval M cs u b ≃ BruhatInterval M' cs' u' b')
    (he : IsIntervalOrderIso cs cs' e)
    (x y : BruhatInterval M cs u b) (hxy : BruhatLE M cs x.1 y.1) :
    P x.1 y.1 = P' (e x).1 (e y).1 ∧ R x.1 y.1 = R' (e x).1 (e y).1 := sorry

end ReaderC

/-!
## Ambiguities and choices (reader C, klinvariance)

1. Coxeter systems. I use Mathlib's `CoxeterSystem M W` with `M : CoxeterMatrix B`
   (`W` a group, `B` the index set of simple reflections). This covers arbitrary
   Coxeter systems in the usual sense, including infinite W and infinite B, since
   Mathlib's `CoxeterMatrix B` places no finiteness on B. Restriction: all types are
   in universe `Type` (not `Type u` for arbitrary u). Simple reflections are `cs.simple i`,
   reflections are `cs.IsReflection` (conjugates of simple reflections), length is
   `cs.length` (Mathlib's, defined via words in simple reflections).

2. Bruhat order. Mathlib has no Bruhat order here, so I define it as the reflexive-
   transitive closure of the upward edges x → t * x (t a reflection, ℓ(x) < ℓ(t x)).
   The excerpt writes x → t x (left multiplication); the two choices give the same
   order because reflections are closed under conjugation (t x = x (x⁻¹ t x) and
   x⁻¹ t x is a reflection), so I used the left form as written. The subword-property
   characterization is not used. I do not prove that it is a partial order; the
   theorems do not need that. Since each edge strictly increases ℓ, BruhatLE x y
   implies ℓ x ≤ ℓ y, so the ℕ-subtraction `cs.length y - cs.length x` is not junk
   under the hypotheses that use it.

3. Intervals and isomorphisms. [u, b] is the subtype {x // u ≤ x ∧ x ≤ b}, with the
   order given by the restriction of BruhatLE. An isomorphism of interval posets is an
   `Equiv` e with x ≤ y ↔ e x ≤ e y for all x, y (`IsIntervalOrderIso`). No labels, no
   root data. The excerpt's "finite graded poset" claim is not encoded here.

4. KL polynomials. P and R are not defined as functions by a recursion. Instead,
   `IsKLPair M cs P R` is the predicate "P and R satisfy the excerpt's conventions":
   normalization P_{x,x} = R_{x,x} = 1; vanishing for x ≰ y (both P and R); the degree
   bound deg P_{x,y} < d(x,y)/2 for x < y, written as "coefficient of q^i is zero for
   all i with d ≤ 2i" (equivalent to deg < d/2, and it avoids real division); the
   R-recursion stated for every s ∈ S (index i : B) with sy < y; and reciprocity
   written with `Polynomial.reflect d`, which equals q^d P(q^{-1}) when deg P ≤ d.
   Coefficients are in ℤ (the brief asks for ℤ[q]; the excerpt's "polynomial rings over
   ℝ" sentence is about its general conventions, not the KL polynomials, and the
   KL/R coefficients are integers in the standard theory). Theorems quantify over all
   pairs (P, R) satisfying `IsKLPair`.

5. Junk-value avoidance. Existence and uniqueness of an `IsKLPair` are not proved, so
   the theorems are conditional: if no such pair existed, they would be vacuously true.
   That is a real risk for the reading; it is the cost of not defining P by recursion.
   Finiteness of [x, y] is required explicitly inside the reciprocity clause, because
   `finsum` over an infinite set would silently return 0. `Polynomial.reflect` is applied
   with d = ℓ(y) - ℓ(x) (ℕ, exact under BruhatLE by the length monotonicity above).

6. The R-recursion uses `if ℓ(s x) < ℓ(x)` for "sx < x" and the `else` branch for
   "sx > x". For group elements sx ≠ x always, so the else-branch is exactly sx > x.

7. Theorem 1.1 is stated with an existential isomorphism (`hiso`) between two possibly
   different Coxeter systems (B, W) and (B', W'). The corollary takes a given isomorphism
   e and conclusions for all x ≤ y in [u, b] (x, y as elements of the interval subtype,
   with P and R evaluated at their underlying elements of W and the primed images).

8. Not encoded: the introduction's statements that the interval is finite and graded,
   and the claim that "every polynomial on the interval is determined" beyond the
   corollary; the "Conventions" remark that labels live on the left; the reciprocity
   from the R-recursion (it is stated as a clause of the predicate instead).
-/

end WrapC
