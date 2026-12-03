import Mathlib

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace ReaderB

/-!
Reader B, O140.  The space is `Fin 3 → ℝ` (Lebesgue measure is the product measure).
Sobolev spaces are defined by weak derivatives; boundary data are represented by
H1 extensions, with equality of traces meaning difference in the closure of test functions.
-/

abbrev X := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Smooth boundary by local flattening charts: near each boundary point there is a
`C^∞` diffeomorphism between open sets carrying `Ω` to the lower half-space and
`∂Ω` to the hyperplane `y₀ = 0`.  This is the usual notion of a `C^∞` domain. -/
def SmoothBoundary (Ω : Set X) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
    ∃ φ ψ : X → X, ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ ψ V ∧
      φ '' U = V ∧ LeftInvOn ψ φ U ∧
      φ '' (Ω ∩ U) = V ∩ {y | y 0 < 0} ∧
      φ '' (frontier Ω ∩ U) = V ∩ {y | y 0 = 0}

/-- Bounded connected domain with `C^∞` boundary. -/
def GoodDomain (Ω : Set X) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ SmoothBoundary Ω

/-- Smooth up to the boundary: restriction to `Ω̄` of a smooth function on the whole space. -/
def SmoothUp (Ω : Set X) (f : X → ℝ) : Prop :=
  ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ closure Ω, g x = f x

/-- Admissible Lamé moduli: smooth up to the boundary, `μ > 0`, `3λ + 2μ > 0` on `Ω̄`. -/
def Admissible (Ω : Set X) (lam mu : X → ℝ) : Prop :=
  SmoothUp Ω lam ∧ SmoothUp Ω mu ∧ ∀ x ∈ closure Ω, 0 < mu x ∧ 0 < 3 * lam x + 2 * mu x

/-- Smooth test function with compact support in `Ω`. -/
def TestFn (Ω : Set X) (φ : X → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Partial derivative `∂_j φ`. -/
noncomputable def pdv (φ : X → ℝ) (j : Fin 3) (x : X) : ℝ := fderiv ℝ φ x (Pi.single j 1)

/-- An element of `H¹(Ω; ℝ³)`: an `L²` field with an `L²` weak gradient `G i j = ∂_j u_i`. -/
structure H1Elt (Ω : Set X) where
  u : X → (Fin 3 → ℝ)
  G : X → Mat
  u_L2 : ∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)
  G_L2 : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict Ω)
  weak : ∀ φ, TestFn Ω φ → ∀ i j,
    ∫ x in Ω, u x i * pdv φ j x = - ∫ x in Ω, G x i j * φ x

/-- Trace of a matrix (the divergence of the field, from its gradient). -/
def divG (G : Mat) : ℝ := ∑ i, G i i

/-- Strain `e = (G + Gᵀ)/2`. -/
noncomputable def strain (G : Mat) (i j : Fin 3) : ℝ := (G i j + G j i) / 2

/-- The energy pairing `∫ λ div u div v + 2 μ e(u):e(v)`. -/
noncomputable def Bform (Ω : Set X) (lam mu : X → ℝ) (a b : H1Elt Ω) : ℝ :=
  ∫ x in Ω, (lam x * divG (a.G x) * divG (b.G x) +
    2 * mu x * ∑ i, ∑ j, strain (a.G x) i j * strain (b.G x) i j)

/-- `(a, A)` lies in the `H¹`-closure of smooth compactly supported fields (`H¹₀`). -/
def ClosureTest (Ω : Set X) (a : X → (Fin 3 → ℝ)) (A : X → Mat) : Prop :=
  ∃ φ : ℕ → X → (Fin 3 → ℝ), (∀ n i, TestFn Ω (fun x => φ n x i)) ∧
    (∀ i, Tendsto (fun n => ∫⁻ x in Ω, ENNReal.ofReal ((φ n x i - a x i) ^ 2))
      atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => ∫⁻ x in Ω,
      ENNReal.ofReal ((pdv (fun y => φ n y i) j x - A x i j) ^ 2)) atTop (𝓝 0))

/-- `u` is the weak solution with boundary datum represented by `w`:
`u - w ∈ H¹₀` and `B(u, v) = 0` for every `v ∈ H¹₀`. -/
def IsWeakSol (Ω : Set X) (lam mu : X → ℝ) (w u : H1Elt Ω) : Prop :=
  ClosureTest Ω (fun x => u.u x - w.u x) (fun x => u.G x - w.G x) ∧
  ∀ v : H1Elt Ω, ClosureTest Ω v.u v.G → Bform Ω lam mu u v = 0

/-- Equality of displacement-to-traction maps, eq:physical-dn, for given representatives:
for all data `w`, `g` and all weak solutions, the pairings agree. -/
def DNEqual (Ω : Set X) (l₁ m₁ l₂ m₂ : X → ℝ) : Prop :=
  ∀ w g u₁ u₂ : H1Elt Ω, IsWeakSol Ω l₁ m₁ w u₁ → IsWeakSol Ω l₂ m₂ w u₂ →
    Bform Ω l₁ m₁ u₁ g = Bform Ω l₂ m₂ u₂ g

/-- `L` is the bilinear pairing of the map `Λ_{λ,μ}` on representatives. -/
def IsDNOperator (Ω : Set X) (lam mu : X → ℝ) (L : H1Elt Ω → H1Elt Ω → ℝ) : Prop :=
  ∀ w g u, IsWeakSol Ω lam mu w u → L w g = Bform Ω lam mu u g

/-- Theorem thm:main. -/
theorem readingMain (Ω : Set X) (hΩ : GoodDomain Ω) (l₁ m₁ l₂ m₂ : X → ℝ)
    (h₁ : Admissible Ω l₁ m₁) (h₂ : Admissible Ω l₂ m₂)
    (hDN : DNEqual Ω l₁ m₁ l₂ m₂) : (∀ x ∈ Ω, l₁ x = l₂ x) ∧ ∀ x ∈ Ω, m₁ x = m₂ x := sorry

/-- Existence and uniqueness of `u_f` (a.e. uniqueness of `u` and its gradient). -/
theorem readingExistsUnique (Ω : Set X) (hΩ : GoodDomain Ω) (lam mu : X → ℝ)
    (h : Admissible Ω lam mu) (w : H1Elt Ω) :
    (∃ u, IsWeakSol Ω lam mu w u) ∧
      ∀ u u', IsWeakSol Ω lam mu w u → IsWeakSol Ω lam mu w u' →
        u.u =ᵐ[volume.restrict Ω] u'.u ∧ u.G =ᵐ[volume.restrict Ω] u'.G := sorry

/-- Abstract: the full displacement-to-traction map determines both moduli: two admissible
pairs with a common pairing `L` coincide on `Ω`. -/
theorem readingAbstract :
    ∀ Ω : Set X, GoodDomain Ω → ∀ l₁ m₁ l₂ m₂ : X → ℝ,
      Admissible Ω l₁ m₁ → Admissible Ω l₂ m₂ →
      ∀ L : H1Elt Ω → H1Elt Ω → ℝ, IsDNOperator Ω l₁ m₁ L → IsDNOperator Ω l₂ m₂ L →
        (∀ x ∈ Ω, l₁ x = l₂ x) ∧ ∀ x ∈ Ω, m₁ x = m₂ x := sorry

/-
AMBIGUITIES AND CHOICES.
* Space `Fin 3 → ℝ` with product Lebesgue measure (not EuclideanSpace; same topology and measure class).
* Domain: open, bounded, connected, with smooth boundary via flattening charts
  (U, V open, phi a C-infinity diffeo U to V, Omega ∩ U to lower half, frontier to hyperplane).
  Standard: it says Omega is locally on one side of a C-infinity hypersurface.
* Coefficients: restrictions to the closure of Omega of global smooth functions (an
  extension is assumed to exist, valid for smooth domains by Whitney/Seeley).
  Conclusion lam1 = lam2 only on Omega (hence on the closure by continuity).
* H1: fields with L2 components and L2 weak gradient (record `H1Elt`, tested against smooth
  compactly supported functions; the integrals involve only L2 times bounded-derivative
  functions on a bounded set, so are integrable, no Bochner junk in the weak identity).
  Elements are functions, not a.e. classes, so equality of elements is finer than in H1.
* Trace and H^{1/2}(boundary): NOT defined.  Boundary data f is represented by an H1 extension
  `w` (every H^{1/2} datum has one), "u has trace f" means `u - w` lies in the H1-closure of
  smooth compactly supported fields (H10).  Lost: the H^{1/2} norm and a genuine map from
  boundary functions; different `w` with the same trace are different inputs,
  but give the same solution class and pairing (this independence is not stated).
* Lambda: not a function.  Given as a relation: `IsWeakSol` for u_f, and `DNEqual` quantifies
  over all solutions (all weak solutions are a.e. equal by readingExistsUnique, so no choice of an
  unproved existence is used; DNEqual would be vacuous only if solutions did not exist, and
  existence is the separate theorem).  The pairing uses v_g = g (any extension g in H1Elt);
  extension independence is the weak equation.
* Bform integral: integrable since lam, mu are bounded on the compact closure and gradients are L2,
  so no junk; Lebesgue integrals over Omega.
* The ClosureTest limits use lintegral in ENNReal of squares, no norm junk.
* Strain, divergence: from the weak gradient matrix G i j = d_j u_i; trace is div.
* The abstract sentence is stated via a common pairing L: two admissible pairs with the same pairing
  coincide (equivalent to main given existence).
* mu and 3 lam + 2 mu positivity on the closure; no uniform bound needed (compact).
-/

end ReaderB
