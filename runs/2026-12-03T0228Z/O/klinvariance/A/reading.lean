import Mathlib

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
