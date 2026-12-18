import Mathlib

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
