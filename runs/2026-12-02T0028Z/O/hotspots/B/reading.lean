import Mathlib

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace ReaderB

/-- The plane `ℝ²`. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- Smooth test functions with compact support inside `Ω`. -/
def IsTestFn (Ω : Set P) (φ : P → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `(u, g)` is an `H¹(Ω)` pair: `u ∈ L²(Ω)` and `g : Ω → ℝ²` is its weak gradient, with
components in `L²(Ω)`; i.e. `∫_Ω u ∂ᵢφ = -∫_Ω gᵢ φ` for every smooth compactly supported `φ`. -/
def IsH1Pair (Ω : Set P) (u : P → ℝ) (g : P → P) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ (∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω)) ∧
  ∀ φ, IsTestFn Ω φ → ∀ i : Fin 2,
    ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x in Ω, g x i * φ x

/-- `u ∈ H¹(Ω)` (as a function, not a class). -/
def InH1 (Ω : Set P) (u : P → ℝ) : Prop := ∃ g, IsH1Pair Ω u g

/-- The set of Rayleigh quotients of eq. (1): `u ∈ H¹`, `u ≠ 0` in `L²`, `∫u = 0`. -/
def rayleighSet (Ω : Set P) : Set ℝ :=
  {r | ∃ (u : P → ℝ) (g : P → P), IsH1Pair Ω u g ∧ ∫ x in Ω, u x = 0 ∧ 0 < ∫ x in Ω, (u x)^2 ∧
    r = (∫ x in Ω, ‖g x‖^2) / (∫ x in Ω, (u x)^2)}

/-- `μ₁(Ω)` of eq. (1), the infimum.  (Used only through `IsGLB (rayleighSet Ω) μ`, below,
so that no `sInf` junk can occur.) -/
noncomputable def mu (Ω : Set P) : ℝ := sInf (rayleighSet Ω)

/-- The real Neumann eigenspace for `μ`: `u ∈ H¹` with
`∫ ∇u·∇v = μ ∫ u v` for all `v ∈ H¹`. -/
def NeumannEigenspace (Ω : Set P) (μ : ℝ) : Set (P → ℝ) :=
  {u | ∃ g, IsH1Pair Ω u g ∧ ∀ (v : P → ℝ) (h : P → P), IsH1Pair Ω v h →
    ∫ x in Ω, ⟪g x, h x⟫ = μ * ∫ x in Ω, u x * v x}

/-- `C^∞` boundary: locally `Ω` is the sublevel set `{φ < 0}` of a smooth function with
nowhere-vanishing differential. -/
def SmoothBoundary (Ω : Set P) : Prop :=
  ∀ p ∈ frontier Ω, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ ∃ φ : P → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ x ∈ U, fderiv ℝ φ x ≠ 0) ∧ ∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)

/-- Theorem 1.1, both displays.  The eigenfunction `u` (an `H¹` class) has a representative `f`
smooth in `Ω` and continuous on `closure Ω`; for it, `∇f ≠ 0` in `Ω` and strict inequalities
between boundary min and max. -/
theorem readingHotSpots (Ω : Set P) (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) (hsm : SmoothBoundary Ω)
    (μ : ℝ) (hμ : IsGLB (rayleighSet Ω) μ)
    (u : P → ℝ) (hu : u ∈ NeumannEigenspace Ω μ) (hu0 : 0 < ∫ x in Ω, (u x)^2) :
    ∃ f : P → ℝ, ContDiffOn ℝ ∞ f Ω ∧ ContinuousOn f (closure Ω) ∧
      f =ᵐ[volume.restrict Ω] u ∧
      (∀ x ∈ Ω, fderiv ℝ f x ≠ 0) ∧
      ∃ yMin ∈ frontier Ω, ∃ yMax ∈ frontier Ω,
        (∀ y ∈ frontier Ω, f yMin ≤ f y ∧ f y ≤ f yMax) ∧
        ∀ x ∈ Ω, f yMin < f x ∧ f x < f yMax := sorry

end ReaderB

/-!
Comments (reader B, hotspots).

Mathlib has no usable Sobolev space `H¹(Ω)` on a domain, nor Neumann eigenfunctions, so I defined
them from the text.
* `H¹(Ω)`: `IsH1Pair Ω u g`: `u` and the components of `g` in `L²(Ω)` (`MemLp … 2` for the restricted
  Lebesgue measure) and the weak-gradient identity against all `C_c^∞(Ω)` test functions
  (`ContDiff ℝ ∞`, compact support, `tsupport ⊆ Ω`). `g` is the weak gradient (unique a.e.). Functions
  are not quotiented by a.e. equality; the quantities used are all invariant under it.
* Eq. (1): the Rayleigh quotient set `rayleighSet Ω`, with the side conditions of the text:
  `∫u = 0` (integrable since `u ∈ L²` on a bounded set, so no junk integral) and `u ≠ 0` expressed
  as `0 < ∫u²` (hence the quotient never divides by 0; all integrands are `L¹` by the `L²` membership).
  `mu Ω := sInf …` is the text's `μ`, but the theorem uses `IsGLB (rayleighSet Ω) μ` instead, so
  there is no `sInf` of empty/unbounded set junk (the set is bounded below by 0, and nonempty for a
  nonempty domain, but I did not need to prove that). `mu` is thus a convenience definition only
  (where the set is nonempty & bounded below, `IsGLB (rayleighSet Ω) (mu Ω)`).
* Eigenspace `V`: all `u ∈ H¹` (including 0) with `∫∇u·∇v = μ∫uv` for all `v ∈ H¹`: the weak (variational)
  Neumann formulation, real-valued. Nonzero means `0 < ∫u²`.
* Simply connected: Mathlib's `SimplyConnectedSpace` of the subtype `Ω` (path connected + trivial
  fundamental groupoid), which includes connectedness, as the text says.
* Smooth boundary: my own local-defining-function definition (`SmoothBoundary`): near each boundary
  point there is a smooth `φ` with nonvanishing derivative and `Ω ∩ U = {φ < 0} ∩ U`.
  This is the usual meaning of a `C^∞` boundary; the text does not define it.
* Pointwise statements: `∇u(x)` and `u(y)` for `y ∈ ∂Ω` need a representative. By elliptic regularity
  an eigenfunction has a representative smooth in `Ω` and continuous up to the boundary; I state that
  as part of the conclusion (`∃ f`, smooth on `Ω`, continuous on `closure Ω`, a.e. equal to `u`), so
  this is not assumed. (Such `f` is unique on `closure Ω`.) The gradient is `fderiv ℝ f x`, which is
  the true derivative since `f` is smooth on the open set `Ω` (no non-differentiability junk).
* The min and max over `∂Ω`: stated by existence of points `yMin, yMax ∈ frontier Ω` realising them,
  not with `sInf`/`sSup`. Then `f yMin < f x < f yMax` is display (2). The frontier is nonempty and
  compact for bounded nonempty open `Ω`, so the claim is meaningful.
* The theorem fixes `μ` with `IsGLB (rayleighSet Ω) μ` (unique), the first positive Neumann eigenvalue.
  Whether `μ` is attained or positive is not assumed.
* The ambient plane is `EuclideanSpace ℝ (Fin 2)`; `|∇v|²` is `‖g x‖^2`; test-function derivatives
  are `fderiv` along the standard basis vectors.
-/
