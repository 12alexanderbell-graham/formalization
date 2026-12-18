import Mathlib

/-!
# Blind reading A (run 2026-12-18T1027Z, target O, family O21)

Source: introduction, lines 109-111:
"Another sufficient condition is that evaluation at the points of a spherical set gives
independent functionals on the space of quadratic polynomials."

Modelling choices (details in the comment block at the end of the file):
* Euclidean space: `EuclideanSpace ℝ (Fin d)`, any `d : ℕ` (no `d ≥ 1` needed).
* Sets: `Finset (EuclideanSpace ℝ (Fin d))` (finite by construction; points distinct by construction).
* Ramsey (lines 3-8): nonempty, and for every `r ≥ 2` there is `D ≥ 1` such that every function
  `c : EuclideanSpace ℝ (Fin D) → Fin r` (arbitrary, no regularity) is constant on the image of some
  map `f : A → ℝ^D` preserving every pairwise distance.
* Spherical: all points of `A` at one common distance from some centre in the same `ℝ^d`.
* "The space of quadratic polynomials": real polynomials in the `d` coordinates of total degree
  at most two, i.e. the submodule `MvPolynomial.restrictTotalDegree (Fin d) ℝ 2` of
  `MvPolynomial (Fin d) ℝ` (dimension `1 + d + d(d+1)/2`).
* "Evaluation at the points gives independent functionals": the family indexed by the points
  `a ∈ A` of the linear functionals `p ↦ p(a)` on that submodule is `LinearIndependent ℝ` in
  `Module.Dual ℝ (restrictTotalDegree (Fin d) ℝ 2)`.
-/

namespace ReaderQA

open MvPolynomial

/-- Ramsey (lines 3-8). A finite nonempty set `A ⊂ ℝ^d` is Ramsey if for every integer `r ≥ 2`
there is an integer `D ≥ 1` such that every map `c : ℝ^D → {1,…,r}` (modelled as `Fin r`) is
constant on a congruent copy of `A`. A congruent copy is the image of a map `f : A → ℝ^D`
preserving every pairwise distance at the original scale. -/
def IsRamsey {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  A.Nonempty ∧
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
    ∀ c : EuclideanSpace ℝ (Fin D) → Fin r,
      ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D),
        (∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y) ∧
        ∃ k : Fin r, ∀ x ∈ A, c (f x) = k

/-- Spherical: all points of `A` lie on one sphere, i.e. at a common distance `ρ` from a centre
`z` of the ambient space `ℝ^d`. (A radius-0 sphere is allowed; for a set with at least two points
it is forced to be positive anyway.) -/
def IsSpherical {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ z : EuclideanSpace ℝ (Fin d), ∃ ρ : ℝ, ∀ a ∈ A, dist a z = ρ

/-- The space of quadratic polynomials on `ℝ^d`: real polynomials in the `d` coordinates of total
degree at most two (constants, linear and quadratic terms). -/
noncomputable abbrev QuadPoly (d : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin d) ℝ 2

/-- The evaluation functional at a point `a ∈ ℝ^d`, restricted to the quadratic polynomials:
`p ↦ p(a₁,…,a_d)`. -/
noncomputable def evalQuad {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) : Module.Dual ℝ (QuadPoly d) :=
  (MvPolynomial.aeval (R := ℝ) (fun i : Fin d => a i)).toLinearMap.comp (QuadPoly d).subtype

/-- "Evaluation at the points of `A` gives independent functionals on the space of quadratic
polynomials": the family `(evalQuad a)_{a ∈ A}`, indexed by the points of `A` (so distinct points
are distinct indices), is linearly independent in the dual of `QuadPoly d`. -/
def QuadEvalIndependent {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  LinearIndependent ℝ (fun a : A => evalQuad (a : EuclideanSpace ℝ (Fin d)))

/-- Lines 109-111: a finite nonempty spherical set whose evaluation functionals on the quadratic
polynomials are linearly independent is Ramsey. -/
theorem reading_quadratic {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hne : A.Nonempty) (hsph : IsSpherical A) (hind : QuadEvalIndependent A) :
    IsRamsey A := sorry

end ReaderQA

/-!
## Ambiguities and choices

1. "Quadratic polynomials": read as polynomials of degree AT MOST two (not homogeneous of degree
   two). Reasons: (a) the sphere equation of lines 98-102, `‖a‖² + ℓ·a + c = 0`, is an
   inhomogeneous quadratic, and the tensor condition (lines 80-84) pairs `p_i = (1, a_i)` on both
   sides, i.e. it is about the bilinear expressions `p_iᵀ P p_i`, which span exactly the
   polynomials of degree ≤ 2 in `a_i`; (b) the consequence at lines 111-112 (every ≤ 5 points on a
   circle) works for degree ≤ 2 in `d = 2` (dimension 6; ≤ 5 concyclic points impose independent
   conditions on conics since a conic meets a circle in ≤ 4 points unless it contains the circle),
   whereas homogeneous quadratics in 2 variables have dimension 3 and cannot have 4 or 5
   independent evaluations. Real coefficients, `d` variables = the coordinates of the ambient
   `ℝ^d`. Modelled by Mathlib's `MvPolynomial.restrictTotalDegree (Fin d) ℝ 2`, the submodule of
   `MvPolynomial (Fin d) ℝ` of polynomials with `totalDegree ≤ 2` (membership is by support degrees,
   so no junk value).

2. "Independent functionals": linear independence over ℝ of the family of evaluation maps
   `p ↦ eval a p`, restricted to the quadratic space, as elements of `Module.Dual ℝ (QuadPoly d)`.
   Equivalently, the interpolation map `QuadPoly d → (A → ℝ)` is surjective. Indexed by the
   subtype `↥A` of the Finset, so a repeated point can't occur (a Finset has no duplicates).

3. Ambient dimension: the source states the classification for a representative of full affine
   span `ℝ^d` (lines 56-58), but the sentence at 109-111 doesn't restrict the ambient space. I
   allow any ambient `ℝ^d`. This doesn't change the condition: polynomials of degree ≤ 2 restrict
   to polynomials of degree ≤ 2 on any affine subspace, and every polynomial of degree ≤ 2 on the
   affine span extends to `ℝ^d` (compose with an affine projection), so independence on
   `ℝ^d`-quadratics ⇔ independence on quadratics of the affine span. Both Ramsey and spherical are
   also invariant under isometric re-embedding. No `d ≥ 1` hypothesis: for `d = 0` the only nonempty
   set is a singleton, which is Ramsey (line 56), so the statement remains true there.

4. Set representation: `Finset (EuclideanSpace ℝ (Fin d))` — finite by construction, distinct
   points. Nonemptiness: the Ramsey definition (line 3) requires "finite nonempty", so `IsRamsey`
   includes `A.Nonempty` and the theorem assumes `hne : A.Nonempty` (otherwise the conclusion would
   be false for `A = ∅`, which is vacuously spherical and has an independent empty family).

5. Spherical: "∃ centre z, ∃ radius ρ, every point at distance ρ from z". I don't require `ρ > 0`
   (a singleton is spherical with radius 0; for ≥ 2 points ρ > 0 is automatic). The centre lies in
   the ambient `ℝ^d`; for a set in a lower-dimensional affine subspace, a sphere in the ambient
   space through the points exists iff one exists in the affine span (project the centre).
   Note: sphericity is NOT implied by independence: three distinct collinear points have
   independent evaluations on quadratics (already in ℝ^1, a fortiori in any ℝ^d) but lie on no
   sphere, so the spherical hypothesis is a genuine extra assumption.

6. Ramsey (lines 3-8): `∀ r ≥ 2, ∃ D ≥ 1, ∀ c : ℝ^D → Fin r, ∃ f, (f preserves all pairwise
   distances on A) ∧ c ∘ f constant on A`. `{1,…,r}` modelled as `Fin r` (same cardinality). The
   colouring `c` is an arbitrary function (no measurability). The congruent copy is the image of a
   map `f : ℝ^d → ℝ^D` whose restriction to A preserves distances; only values on A matter, so
   this equals quantifying over maps `A → ℝ^D`. Distances are the Euclidean ones (`dist` on
   `EuclideanSpace`), "at the original scale" (no scaling factor). No requirement that the copy be
   the image of a global isometry of ℝ^D; for finite sets distance-preserving maps into ℝ^D with
   `D` large enough extend to isometries anyway, but D is chosen by ∃ so a large D can be taken.

7. Junk values: none used. No ℕ subtraction, division, sSup, or ncard. `restrictTotalDegree`
   is defined by the degrees of monomials in the support (zero polynomial included).

8. Consequence (lines 111-112, not formalized): every nonempty set of ≤ 5 points on a circle in
   ℝ^2 satisfies `IsSpherical` and `QuadEvalIndependent` in `d = 2`, so it is a special case of
   `reading_quadratic`; circles in higher `ℝ^d` are covered via point 3.
-/
