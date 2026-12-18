import Mathlib

/-! Blind readings QA, QB, QC of O21's quadratic-independence claim (code unchanged; only `import Mathlib` hoisted). -/

-- ===== reader A =====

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

-- ===== reader B =====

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

-- ===== reader C =====

/-!
Blind reading C of `sources/introduction_lines1-116.tex`, lines 109-111:

  "Another sufficient condition is that evaluation at the points of a spherical
   set gives independent functionals on the space of quadratic polynomials."

Modelling choices (all written from the source, not from any formalization):

* Ambient space: `EuclideanSpace ℝ (Fin d)` for `d : ℕ`. No `d ≥ 1` is imposed;
  `d = 0` is allowed and gives a one-point space, for which the claim is trivially
  consistent (a singleton is Ramsey by the source, line 56).

* Finite sets: a `Finset (EuclideanSpace ℝ (Fin d))`. Nonemptiness is an explicit
  hypothesis `hne`, as the claim says "nonempty". Using `Finset` avoids the
  infinite-set cases of `Set.ncard`/`sSup`; a `Finset` is automatically finite and
  has no duplicate points, so "the points of A" are distinct.

* Spherical (source line 109, and "sphere" in line 101): there exist a centre `p`
  and a radius `R : ℝ` with every point of `A` at distance `R` from `p`. We do not
  demand `R > 0`; the only sets where this matters are singletons (R = 0), which
  are spherical and Ramsey anyway. `R` may be any real, but for a nonempty set
  distances are ≥ 0, so `R` is forced to be ≥ 0.

* "Space of quadratic polynomials" (source line 110): the real polynomials on ℝ^d
  of total degree ≤ 2, i.e. the inhomogeneous quadratics (the sphere equation
  `‖a‖² + ℓ·a + c = 0` on line 101 uses exactly this space, with a constant term).
  Modelled as `MvPolynomial.restrictTotalDegree (Fin d) ℝ 2 : Submodule ℝ (MvPolynomial (Fin d) ℝ)`.
  Homogeneous quadratics or degree-≤2 polynomials of other types were not chosen;
  the source does not say "homogeneous", and line 101 contains a linear and a constant term.

* Evaluation functional at a point `a`: the ℝ-linear map from that submodule to ℝ,
  `p ↦ eval a p`, built as `MvPolynomial.aeval` composed with the subtype inclusion.
  Real coefficients throughout.

* "Independent functionals": `LinearIndependent ℝ` of the family
  `a ↦ evalQ a.1` indexed by the subtype `↥A`. Independence therefore requires the
  evaluations at distinct points to be linearly independent as functionals on the
  quadratic space (a family indexed by the points of A, not merely a set of
  functionals).

* Ramsey (source lines 3-5): for every integer `r ≥ 2` there is an integer `D ≥ 1`
  such that every colouring `c : ℝ^D → Fin r` (arbitrary, no regularity) is constant
  on a congruent copy of A. A congruent copy is the image `φ '' A` of a map
  `φ : ℝ^d → ℝ^D` preserving every pairwise distance on A (`dist (φ x) (φ y) = dist x y`
  for `x, y ∈ A`). Such a φ restricted to A is exactly an isometric embedding of A, so
  this is the same as "a congruent copy at the original scale". Colours are `Fin r`,
  i.e. `{1,…,r}` shifted to start at 0. Since the colouring must be constant on φ(A),
  we state it as `∃ k, ∀ x ∈ A, c (φ x) = k`.

* The source's "at the original scale" means distances are not rescaled; we use
  `dist` directly, so no scaling is allowed.

* Bad cases checked: no `ℕ` subtraction, no division, no `sSup`, no `Set.ncard`.
  The only numeric side conditions are `2 ≤ r` and `1 ≤ D`, both stated explicitly.

* Consequence (lines 111-112, "every nonempty set of at most five points on a circle")
  is NOT formalized here, as instructed. The statement below is general: for any
  nonempty finite spherical A satisfying the independence hypothesis, A is Ramsey.
  A set of at most five points on a circle is a special case once one checks that
  such a set is spherical (lies on that circle) and satisfies the independence
  hypothesis; this check is not part of this file.
-/

namespace ReaderQC

/-- The Euclidean space `ℝ^n`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Finite set `A ⊂ ℝ^d` is Ramsey (source lines 3-5). Colourings take values in `Fin r`
and `D ≥ 1`; congruent copies are images of A under maps preserving all distances on A. -/
def IsRamsey {d : ℕ} (A : Finset (E d)) : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    ∃ D : ℕ, 1 ≤ D ∧
      ∀ c : E D → Fin r,
        ∃ φ : E d → E D,
          (∀ x ∈ A, ∀ y ∈ A, dist (φ x) (φ y) = dist x y) ∧
          ∃ k : Fin r, ∀ x ∈ A, c (φ x) = k

/-- `A` lies on a sphere: some centre `p` and radius `R` with every point of `A` at distance `R`. -/
def IsSpherical {d : ℕ} (A : Finset (E d)) : Prop :=
  ∃ (p : E d) (R : ℝ), ∀ a ∈ A, dist a p = R

/-- Real polynomials on `ℝ^d` of total degree at most 2, as a submodule of `MvPolynomial`. -/
noncomputable def QuadPoly (d : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin d) ℝ 2

/-- Evaluation at the point `a`, as a linear functional on the quadratic polynomials. -/
noncomputable def evalQ {d : ℕ} (a : E d) : QuadPoly d →ₗ[ℝ] ℝ :=
  (MvPolynomial.aeval (fun i : Fin d => a i) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ).toLinearMap ∘ₗ
    (QuadPoly d).subtype

/-- The evaluation functionals at the points of `A` are linearly independent on the
quadratic polynomials. The family is indexed by the points of `A` (subtype `↥A`). -/
def QuadIndep {d : ℕ} (A : Finset (E d)) : Prop :=
  LinearIndependent ℝ (fun a : A => evalQ a.1)

/-- Source lines 109-111: a nonempty finite spherical set with independent quadratic
evaluations is Ramsey. -/
theorem reading_quadratic {d : ℕ} (A : Finset (E d)) (hne : A.Nonempty)
    (hsph : IsSpherical A) (hind : QuadIndep A) : IsRamsey A := by
  sorry

end ReaderQC
