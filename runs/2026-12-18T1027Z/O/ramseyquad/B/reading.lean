import Mathlib

namespace ReaderQB

open MvPolynomial

/-- `A` is spherical: all its points lie on one sphere (center `c`, radius `ρ`) of the ambient space. -/
def IsSpherical {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), ∀ a ∈ A, dist a c = ρ

/-- Ramsey (lines 3-8): for every r ≥ 2 there is D ≥ 1 such that every colouring
`ℝ^D → Fin r` (arbitrary function) is constant on a congruent copy of `A`, i.e. there is
`f : ℝ^d → ℝ^D` preserving all pairwise distances on `A` with `c ∘ f` constant on `A`. -/
def IsRamsey {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
    ∀ c : EuclideanSpace ℝ (Fin D) → Fin r,
      ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D),
        (∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y) ∧
        ∃ k : Fin r, ∀ x ∈ A, c (f x) = k

/-- The space of quadratic polynomials: real polynomials in `d` variables of total degree ≤ 2. -/
noncomputable abbrev QuadSpace (d : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin d) ℝ 2

/-- Evaluation at `x`, as a linear functional on the quadratic polynomials. -/
noncomputable def evalFun {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : QuadSpace d →ₗ[ℝ] ℝ :=
  ((MvPolynomial.aeval (R := ℝ) (fun i => x i)).toLinearMap).comp (QuadSpace d).subtype

/-- Claim (lines 109-111): a finite nonempty spherical set whose evaluation functionals on the
quadratic polynomials are linearly independent is Ramsey. -/
theorem reading_quadratic {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hne : A.Nonempty) (hsph : IsSpherical (A : Set (EuclideanSpace ℝ (Fin d))))
    (hind : LinearIndependent ℝ (fun a : A => evalFun (a : EuclideanSpace ℝ (Fin d)))) :
    IsRamsey (A : Set (EuclideanSpace ℝ (Fin d))) := sorry

/-
Choices and ambiguities.
* Space: "quadratic polynomials" = degree at most 2 (inhomogeneous: constants, linear, quadratic
  terms), real coefficients, `MvPolynomial.restrictTotalDegree (Fin d) ℝ 2` (a Submodule; it is
  {p | p.totalDegree ≤ 2}, zero polynomial included). Reason: homogeneous degree 2 would not
  contain constants, and the sphere equation (line 101) uses constant and linear terms.
* Independence = linear independence in Dual(QuadSpace) of the family a ↦ (p ↦ p(a)),
  indexed by the subtype `A` of the Finset (so distinct points; injectivity is automatic, since
  equal points would give a repeated functional).
* Set given as a `Finset (EuclideanSpace ℝ (Fin d))`; Ramsey/spherical are stated for `Set`
  and coerced. Nonemptiness required as `hne` (source says "finite nonempty" in line 3 and 111);
  it is in fact harmless/needed only to match the Ramsey definition. d may be 0 (no d ≥ 1
  assumed); then A is a singleton, trivially fine.
* Spherical: exists centre c and radius ρ (real) with dist a c = ρ for all a ∈ A. Centre in the
  same space ℝ^d, not an extended ambient space; ρ = 0 allowed (singleton). A set spherical in a
  larger space but not in ℝ^d (affine span smaller) is still spherical in ℝ^d (intersect the
  sphere with the affine span), so no loss for this ambient d. Independent functionals on
  a sphere-embedded set in ℝ^d: note the set A lives in ℝ^d for arbitrary d, not forced to
  have affine span ℝ^d.
* Ramsey: r : ℕ with 2 ≤ r, colours `Fin r`, D : ℕ with 1 ≤ D, colourings arbitrary functions on
  `EuclideanSpace ℝ (Fin D)`. Congruent copy = image under f : ℝ^d → ℝ^D with
  dist (f x) (f y) = dist x y for x, y ∈ A (f arbitrary function off A, which is equivalent to
  an isometric embedding of A; extension to a global isometry is not required, matching
  "preservation of every pairwise distance"). Constant means all colours of f(A) equal some k.
* Junk values: none used (no ℕ subtraction, no division, no sSup, no ncard).
* Consequence on at most five points on a circle (lines 111-112): not formalized. It would be
  a special case if one proves the evaluation functionals of ≤ 5 concyclic points on a circle
  in ℝ^2 are independent on quadratics (dim 6), but here ambient d is general.
-/

end ReaderQB
