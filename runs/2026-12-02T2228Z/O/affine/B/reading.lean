import Mathlib

/-!
Reader B, family affine: the affine Bernstein theorem in dimensions three through nine.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace ReaderB

/-- The space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Basis vector `e_i`. -/
noncomputable def e {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i 1

/-- Hessian matrix `(u_{ij}(x))` of `u` at `x`, from the second Fréchet derivative. -/
noncomputable def hess {n : ℕ} (u : E n → ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ u) x (e i) (e j)

/-- `U^{ij} = det(D²u) (D²u)⁻¹_{ij}`. -/
noncomputable def cofac {n : ℕ} (u : E n → ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  (hess u x).det • (hess u x)⁻¹

/-- `w = (det D²u)^{-(n+1)/(n+2)}` (real power; the base is positive on `Ω` where the Hessian is
positive definite). -/
noncomputable def wfun {n : ℕ} (u : E n → ℝ) (x : E n) : ℝ :=
  (hess u x).det ^ (-((n : ℝ) + 1) / ((n : ℝ) + 2))

/-- Smoothness `C^∞` on `Ω`: `ContDiffOn ℝ ∞ u Ω` (finite-order smooth to every order). -/
def IsSmoothOn {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Prop :=
  ContDiffOn ℝ ∞ u Ω

/-- Positive definite Hessian on `Ω`. -/
def PosDefHess {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Prop :=
  ∀ x ∈ Ω, (hess u x).PosDef

/-- The affine maximal equation `U^{ij} w_{ij} = 0` on `Ω`. -/
def AffineMaximal {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Prop :=
  ∀ x ∈ Ω, ∑ i, ∑ j, cofac u x i j * fderiv ℝ (fderiv ℝ (wfun u)) x (e i) (e j) = 0

/-- Length, for the induced metric `g_{ij} = δ_{ij} + u_i u_j`, of a curve `γ` on `(0,1)`:
`∫ sqrt(|γ'|² + (du(γ)·γ')²)`, as an extended-real lintegral. -/
noncomputable def glength {n : ℕ} (u : E n → ℝ) (γ : ℝ → E n) : ENNReal :=
  ∫⁻ t in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal (Real.sqrt (‖deriv γ t‖ ^ 2 + (fderiv ℝ u (γ t) (deriv γ t)) ^ 2))

/-- Completeness of the graph for the induced metric: every `C¹` curve in `Ω` of finite `g`-length
converges, as `t → 1`, to a point of `Ω` (no finite-length curve escapes to the boundary of `Ω`). -/
def GraphComplete {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Prop :=
  ∀ γ : ℝ → E n, ContDiffOn ℝ 1 γ (Set.Ioo 0 1) → (∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ Ω) →
    glength u γ < ⊤ → ∃ p ∈ Ω, Tendsto γ (𝓝[<] 1) (𝓝 p)

/-- The quadratic `½ xᵀAx + b·x + c`. -/
noncomputable def quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : E n) (c : ℝ) (x : E n) : ℝ :=
  (∑ i, ∑ j, x i * A i j * x j) / 2 + ∑ i, b i * x i + c

/-- Graph of `u` over `Ω` in `ℝⁿ × ℝ`. -/
def graph {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Set (E n × ℝ) :=
  {p | p.1 ∈ Ω ∧ p.2 = u p.1}

/-- Standard elliptic paraboloid `{(y, ½|y|²)}`. -/
def paraboloid (n : ℕ) : Set (E n × ℝ) := {p | p.2 = ‖p.1‖ ^ 2 / 2}

/-- Common hypotheses. -/
def Hyp {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ) : Prop :=
  Ω.Nonempty ∧ IsOpen Ω ∧ Convex ℝ Ω ∧ IsSmoothOn u Ω ∧ PosDefHess u Ω ∧ AffineMaximal u Ω ∧
    GraphComplete u Ω

/-- Main theorem: `Ω = ℝⁿ` and `u` is a positive definite quadratic polynomial. -/
theorem readingMain : ∀ n : ℕ, 3 ≤ n → n ≤ 9 → ∀ (Ω : Set (E n)) (u : E n → ℝ), Hyp Ω u →
    Ω = Set.univ ∧ ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧ ∃ (b : E n) (c : ℝ),
      ∀ x, u x = quad A b c x := sorry

/-- "In particular": the graph is an invertible affine image of the standard paraboloid. -/
theorem readingInParticular : ∀ n : ℕ, 3 ≤ n → n ≤ 9 → ∀ (Ω : Set (E n)) (u : E n → ℝ), Hyp Ω u →
    ∃ T : (E n × ℝ) ≃ᵃ[ℝ] (E n × ℝ), T '' paraboloid n = graph u Ω := sorry

/-!
Ambiguities and choices.
* Smoothness: `ContDiffOn ℝ ∞ u Ω`, i.e. `C^∞` (all finite orders). Not `ω` (analytic),
  which is stronger and not what the text says; in this Mathlib `⊤ : ℕ∞ω` is `ω`, so `∞` is used.
* Hessian via `fderiv` of `fderiv`; `Ω` open and `u` smooth there, so these are the true derivatives on
  `Ω` (no junk). Positive definiteness `Matrix.PosDef` (symmetric, positive on nonzero vectors) on `Ω`
  gives `det > 0`, so `(hess)⁻¹` is a genuine inverse and the real power in `wfun` has positive base.
  `wfun` is defined on all of `E n` by the same formula; only its second derivatives at points of `Ω`
  are used, where it is smooth, so `fderiv` is not junk there. `U^{ij}` is `det • inverse`, as in text.
* Completeness: intrinsic notion: (by Hopf-Rinow-type equivalence) the graph with induced metric is
  complete iff every finite-length `C¹` curve `(0,1) → Ω` has a limit in `Ω` at `t → 1`. The length is the
  integral of `sqrt(|γ'|² + (du·γ')²)` (the graph's length, since `g = δ + du ⊗ du`); this is the
  intrinsic length metric, not extrinsic Euclidean distance. Only `C¹` (not piecewise) curves are
  used, and finite-length curves only at the end `t → 1`; both are equivalent by reparametrisation.
  Lintegral in `ENNReal` avoids Bochner junk.
* `deriv γ t` is junk only at non-differentiable points, but `γ` is `C¹` on the open interval.
* "Standard paraboloid": `{(y, |y|²/2)} ⊂ ℝⁿ × ℝ`. "Invertible affine image": image under an
  `AffineEquiv` of `ℝⁿ × ℝ`.
* The abstract's second sentence (connected smooth open affine-complete locally uniformly convex
  classically affine maximal immersed hypersurfaces, no graph assumption, with affine completeness of
  the affine metric) is not stated: it needs immersed hypersurfaces and the affine metric, not set up.
-/

end ReaderB
