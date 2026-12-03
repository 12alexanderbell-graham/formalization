import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Reader A: O140, global uniqueness for the smooth isotropic elasticity inverse problem

Blind reading of `elasticity/sources/elasticity.tex`.

Functions on the domain are functions on all of `ℝ³` (`EuclideanSpace ℝ (Fin 3)`) of which only
the values on `Ω` (or its closure) matter. Sobolev functions are pairs (function, weak Jacobian);
`H¹₀` is the closure of compactly supported smooth fields in the `H¹` norm; boundary data in
the trace space are represented by any `H¹` extension, two extensions giving the same datum when their
difference is in `H¹₀`. The displacement-to-traction map enters only through its weak pairing,
quantified over all weak solutions, so no solution operator is chosen.
-/

namespace ReaderA

open MeasureTheory
open scoped ContDiff Matrix

/-- `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Real `3 × 3` matrices; `A i j` is row `i`, column `j`. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-! ## Domains with smooth boundary -/

/-- `Ω` has `C^∞` boundary: near each boundary point `p`, after a rigid change of coordinates
`x ↦ R (x - p)`, `Ω` is the region strictly below the graph of a `C^∞` function of the first two
coordinates. -/
def HasSmoothBoundary (Ω : Set E3) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (r : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (g : ℝ × ℝ → ℝ),
    0 < r ∧ ContDiff ℝ ∞ g ∧
      ∀ x ∈ Metric.ball p r, (x ∈ Ω ↔ R (x - p) 2 < g (R (x - p) 0, R (x - p) 1))

/-- A bounded connected domain (open, connected) in `ℝ³` with `C^∞` boundary. -/
def IsSmoothDomain (Ω : Set E3) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ HasSmoothBoundary Ω

/-- Admissible Lamé moduli `λ, μ ∈ C^∞(Ω̄)` with `μ > 0`, `3λ + 2μ > 0` on `Ω̄`
(eq:energy-positivity); `C^∞(Ω̄)` is read as restrictions of `C^∞` functions on `ℝ³`. -/
def Admissible (Ω : Set E3) (lam mu : E3 → ℝ) : Prop :=
  ContDiff ℝ ∞ lam ∧ ContDiff ℝ ∞ mu ∧
    ∀ x ∈ closure Ω, 0 < mu x ∧ 0 < 3 * lam x + 2 * mu x

/-! ## Test functions, Sobolev spaces, traces -/

/-- The `j`-th partial derivative of a differentiable scalar function. -/
noncomputable def pd (φ : E3 → ℝ) (j : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- The Jacobian `∇φ` of a differentiable vector field: `(∇φ) i j = ∂_j φ_i`. -/
noncomputable def jac (φ : E3 → E3) (x : E3) : M3 :=
  Matrix.of fun i j => fderiv ℝ φ x (EuclideanSpace.single j 1) i

/-- Scalar test functions `C_c^∞(Ω)`. -/
def IsTestFn (Ω : Set E3) (φ : E3 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Vector test fields `C_c^∞(Ω; ℝ³)`. -/
def IsTestField (Ω : Set E3) (φ : E3 → E3) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `u ∈ H¹(Ω; ℝ³)` with weak Jacobian `Du` (`Du i j = ∂_j u_i`): all components of `u` and `Du`
are in `L²(Ω)`, and `∫_Ω u_i ∂_j φ = - ∫_Ω (Du)_{ij} φ` for every test function `φ`. -/
def IsH1 (Ω : Set E3) (u : E3 → E3) (Du : E3 → M3) : Prop :=
  (∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) ∧
    (∀ i j, MemLp (fun x => Du x i j) 2 (volume.restrict Ω)) ∧
    ∀ (i j : Fin 3) (φ : E3 → ℝ), IsTestFn Ω φ →
      ∫ x in Ω, u x i * pd φ j x = - ∫ x in Ω, Du x i j * φ x

/-- The squared `H¹(Ω)` distance between `(w, Dw)` and a smooth field `φ`, in `ℝ≥0∞`. -/
noncomputable def h1DistSq (Ω : Set E3) (w : E3 → E3) (Dw : E3 → M3) (φ : E3 → E3) :
    ENNReal :=
  ∫⁻ x in Ω, ENNReal.ofReal (‖w x - φ x‖ ^ 2 + ∑ i, ∑ j, (Dw x i j - jac φ x i j) ^ 2)

/-- `w ∈ H¹₀(Ω; ℝ³)`: `w ∈ H¹` and `w` is an `H¹`-limit of `C_c^∞(Ω; ℝ³)` fields. -/
def IsH10 (Ω : Set E3) (w : E3 → E3) (Dw : E3 → M3) : Prop :=
  IsH1 Ω w Dw ∧ ∀ ε : ENNReal, 0 < ε → ∃ φ, IsTestField Ω φ ∧ h1DistSq Ω w Dw φ < ε

/-- `u` has the same trace on `∂Ω` as `F`, i.e. trace `f` where `f ∈ H^{1/2}(∂Ω; ℝ³)` is the
datum represented by the extension `F ∈ H¹` (`H^{1/2} = H¹ / H¹₀`): `u - F ∈ H¹₀`. -/
def SameTrace (Ω : Set E3) (u : E3 → E3) (Du : E3 → M3) (F : E3 → E3) (DF : E3 → M3) : Prop :=
  IsH10 Ω (u - F) (Du - DF)

/-! ## Strain, stress, the elasticity operator, the displacement-to-traction map -/

/-- Strain `e(u) = (∇u + (∇u)ᵀ)/2`, as a function of the Jacobian. -/
noncomputable def strain (A : M3) : M3 := (1 / 2 : ℝ) • (A + Aᵀ)

/-- `div u = tr ∇u`. -/
def divergence (A : M3) : ℝ := Matrix.trace A

/-- `A : B = tr(Aᵀ B)`. -/
def frob (A B : M3) : ℝ := Matrix.trace (Aᵀ * B)

/-- Stress `σ_{λ,μ}(u) = λ (div u) I + 2 μ e(u)` at a point with moduli values `l, m`. -/
noncomputable def stress (l m : ℝ) (A : M3) : M3 := (l * divergence A) • (1 : M3) + (2 * m) • strain A

/-- `u` is a weak solution of `L_{λ,μ} u = div σ_{λ,μ}(u) = 0` in `Ω`: `u ∈ H¹` and
`∫_Ω σ_{λ,μ}(u) : ∇φ = 0` for all `φ ∈ C_c^∞(Ω; ℝ³)`. -/
def IsWeakSol (Ω : Set E3) (lam mu : E3 → ℝ) (u : E3 → E3) (Du : E3 → M3) : Prop :=
  IsH1 Ω u Du ∧ ∀ φ : E3 → E3, IsTestField Ω φ →
    ∫ x in Ω, frob (stress (lam x) (mu x) (Du x)) (jac φ x) = 0

/-- `u = u_f`: the weak solution with trace `f`, `f` represented by the extension `F`. -/
def IsSolFor (Ω : Set E3) (lam mu : E3 → ℝ) (F : E3 → E3) (DF : E3 → M3)
    (u : E3 → E3) (Du : E3 → M3) : Prop :=
  IsWeakSol Ω lam mu u Du ∧ SameTrace Ω u Du F DF

/-- The energy pairing of eq:physical-dn:
`∫_Ω [λ (div u)(div v) + 2 μ e(u) : e(v)] dx`, from the Jacobians of `u` and `v`. -/
noncomputable def energyPairing (Ω : Set E3) (lam mu : E3 → ℝ) (Du Dv : E3 → M3) : ℝ :=
  ∫ x in Ω, (lam x * divergence (Du x) * divergence (Dv x) +
    2 * mu x * frob (strain (Du x)) (strain (Dv x)))

/-- `Λ_{λ₁,μ₁} = Λ_{λ₂,μ₂}` as maps `H^{1/2} → H^{-1/2}`: for all data `f, g` (represented by
extensions `F, G ∈ H¹`), `⟨Λ₁ f, g⟩ = ⟨Λ₂ f, g⟩`, where `⟨Λ_k f, g⟩` is the energy pairing of the
solution `u_f` for `(λ_k, μ_k)` with the extension `v_g = G`. -/
def DNMapEq (Ω : Set E3) (lam₁ mu₁ lam₂ mu₂ : E3 → ℝ) : Prop :=
  ∀ (F : E3 → E3) (DF : E3 → M3) (G : E3 → E3) (DG : E3 → M3)
    (u₁ : E3 → E3) (Du₁ : E3 → M3) (u₂ : E3 → E3) (Du₂ : E3 → M3),
    IsH1 Ω F DF → IsH1 Ω G DG →
    IsSolFor Ω lam₁ mu₁ F DF u₁ Du₁ → IsSolFor Ω lam₂ mu₂ F DF u₂ Du₂ →
      energyPairing Ω lam₁ mu₁ Du₁ DG = energyPairing Ω lam₂ mu₂ Du₂ DG

/-! ## Claims -/

/-- The excerpt: under eq:energy-positivity, for each `f ∈ H^{1/2}(∂Ω; ℝ³)` (given by any
extension `F ∈ H¹`) there is a unique `u_f ∈ H¹(Ω; ℝ³)` with `L_{λ,μ} u_f = 0` and trace `f`
(unique as an element of `H¹`: equal a.e. on `Ω` together with its weak Jacobian). -/
theorem reading_exists_unique_solution (Ω : Set E3) (hΩ : IsSmoothDomain Ω) (lam mu : E3 → ℝ)
    (h : Admissible Ω lam mu) (F : E3 → E3) (DF : E3 → M3) (hF : IsH1 Ω F DF) :
    (∃ u Du, IsSolFor Ω lam mu F DF u Du) ∧
      ∀ u Du u' Du', IsSolFor Ω lam mu F DF u Du → IsSolFor Ω lam mu F DF u' Du' →
        u =ᵐ[volume.restrict Ω] u' ∧ Du =ᵐ[volume.restrict Ω] Du' := sorry

/-- The excerpt: the pairing does not depend on the extension `v_g` of `g`. -/
theorem reading_pairing_indep_extension (Ω : Set E3) (hΩ : IsSmoothDomain Ω) (lam mu : E3 → ℝ)
    (h : Admissible Ω lam mu) (F : E3 → E3) (DF : E3 → M3) (u : E3 → E3) (Du : E3 → M3)
    (hu : IsSolFor Ω lam mu F DF u Du) (G : E3 → E3) (DG : E3 → M3) (G' : E3 → E3)
    (DG' : E3 → M3) (hG : IsH1 Ω G DG) (hG' : IsH1 Ω G' DG') (hGG' : SameTrace Ω G DG G' DG') :
    energyPairing Ω lam mu Du DG = energyPairing Ω lam mu Du DG' := sorry

/-- Theorem thm:main. -/
theorem reading_thm_main (Ω : Set E3) (hΩ : IsSmoothDomain Ω) (lam₁ mu₁ lam₂ mu₂ : E3 → ℝ)
    (h₁ : Admissible Ω lam₁ mu₁) (h₂ : Admissible Ω lam₂ mu₂)
    (hΛ : DNMapEq Ω lam₁ mu₁ lam₂ mu₂) :
    ∀ x ∈ Ω, lam₁ x = lam₂ x ∧ mu₁ x = mu₂ x := sorry

/-- Abstract: on every bounded connected smooth domain in `ℝ³`, the displacement-to-traction map
uniquely determines both smooth Lamé moduli (as elements of `C^∞(Ω̄)`, i.e. on `Ω̄`), provided
`μ > 0` and `3λ + 2μ > 0` on the closure. -/
theorem reading_abstract (Ω : Set E3) (hΩ : IsSmoothDomain Ω) :
    ∀ lam₁ mu₁ lam₂ mu₂ : E3 → ℝ, Admissible Ω lam₁ mu₁ → Admissible Ω lam₂ mu₂ →
      DNMapEq Ω lam₁ mu₁ lam₂ mu₂ →
        Set.EqOn lam₁ lam₂ (closure Ω) ∧ Set.EqOn mu₁ mu₂ (closure Ω) := sorry

end ReaderA

/-
Ambiguities and choices (Reader A).

1. Domain. "Bounded connected domain" = open, connected (`IsConnected`, hence nonempty) and
   bounded subset of `ℝ³ = EuclideanSpace ℝ (Fin 3)`.

2. Smooth boundary (Mathlib has none). `HasSmoothBoundary Ω`: for each `p ∈ ∂Ω` there are
   `r > 0`, a linear isometry `R` of `ℝ³` and a `C^∞` function `g : ℝ² → ℝ` with
   `Ω ∩ B(p, r) = {x ∈ B(p, r) | y₃ < g(y₁, y₂)}` where `y = R(x - p)`. This is the standard
   definition of a `C^k` boundary (e.g. Evans, Section 5.1) with `k = ∞`: locally, after a rigid
   motion, `Ω` lies on one side of the graph of a smooth function; it is equivalent to the existence
   of local `C^∞` charts flattening `∂Ω` (via `(y', y₃) ↦ (y', y₃ - g(y'))`). I used "below the
   graph" (`<`) instead of Evans's "above"; this is a choice of orientation of `R` and changes
   nothing. Smoothness is `ContDiff ℝ ∞` (the `∞` of `ℕ∞`, not the analytic `ω`).

3. `λ, μ ∈ C^∞(Ω̄)` are read as restrictions to `Ω̄` of functions `ℝ³ → ℝ` that are `C^∞` on all
   of `ℝ³`. For a bounded smooth domain this is equivalent to the usual definition (all
   derivatives on `Ω` extend continuously to `Ω̄`) by Seeley/Whitney extension. Positivity
   `μ > 0`, `3λ + 2μ > 0` is required at every point of `closure Ω`. Values off `Ω̄` play no role.
   `λ` is a Lean keyword, so the moduli are named `lam`, `mu`.

4. `H¹(Ω; ℝ³)` (Mathlib has none) is defined by weak derivatives: `u` and a matrix field `Du`
   with all components in `L²(Ω)` (`MemLp _ 2 (volume.restrict Ω)`, which includes a.e.-strong
   measurability) and `∫_Ω u_i ∂_j φ = - ∫_Ω (Du)_{ij} φ` for all `φ ∈ C_c^∞(Ω)`. This is the
   standard `W^{1,2}` definition (equal to the closure of smooth jets by Meyers–Serrin). The
   integrals are genuine Bochner integrals: `u_i ∈ L²(Ω) ⊂ L¹(Ω)` since `Ω` has finite measure, and
   `∂_j φ`, `φ` are bounded, continuous and compactly supported. Elements are representatives;
   the weak Jacobian is unique a.e., and uniqueness of `u_f` is stated a.e.

5. `H¹₀`: `H¹` fields that are limits of `C_c^∞(Ω; ℝ³)` fields in the `H¹` norm, with the squared
   norm written as a lower integral in `ℝ≥0∞` (`∫⁻ ofReal(|w - φ|² + Σ_{ij} (Dw - ∇φ)_{ij}²)`),
   which avoids Bochner junk.

6. `H^{1/2}(∂Ω; ℝ³)` (Mathlib has none) is represented as `H¹ / H¹₀`: a datum `f` is given by an
   extension `F ∈ H¹`, and "`u` has trace `f`" is `u - F ∈ H¹₀`. For bounded `C^∞` (even
   Lipschitz) domains, the trace map `H¹ → H^{1/2}(∂Ω)` is onto with kernel `H¹₀`, so this is
   isomorphic to the trace space. Lost: the intrinsic description of `H^{1/2}(∂Ω)` (Slobodeckij
   norm on the surface), the space `H^{-1/2}` itself, and the identification of `Λ f` with the
   traction `σ(u_f) n` for smooth data; none of these enters the statements.

7. Strain, stress, divergence are written on Jacobian matrices: `e = (A + Aᵀ)/2` (real scalar
   `1/2`, no junk), `div = tr A`, `σ = λ tr(A) I + 2 μ e(A)`, `A : B = tr(Aᵀ B)`. `L_{λ,μ} u = 0` is
   taken weakly: `∫_Ω σ_{λ,μ}(u) : ∇φ = 0` for all `φ ∈ C_c^∞(Ω; ℝ³)` (the distributional
   meaning of `div σ = 0` for `u ∈ H¹`). The integrand is integrable (`λ, μ` bounded on the
   compact `Ω̄`, `Du ∈ L²`, `∇φ` bounded with compact support in the finite-measure `Ω`).

8. `Λ_{λ,μ}` and `u_f`. No solution operator is chosen (no `Classical.choose`). `IsSolFor` says
   `u` is a weak solution with the trace of `F`. `DNMapEq` says: for all data `F, G ∈ H¹` and all
   solutions `u₁, u₂` for `(λ₁, μ₁)`, `(λ₂, μ₂)` with trace of `F`,
   `∫ [λ₁ div u₁ div G + 2 μ₁ e(u₁):e(G)] = ∫ [λ₂ div u₂ div G + 2 μ₂ e(u₂):e(G)]`.
   The extension `v_g` is taken to be the representative `G` itself; since `G` ranges over all of
   `H¹`, every `g` and every extension is covered, so equality of the operators into
   `H^{-1/2} = (H^{1/2})'` is equality of all these pairings. The integrands are integrable (bounded
   coefficients times products of `L²` functions). Existence and a.e.-uniqueness of `u_f` are
   stated separately (`reading_exists_unique_solution`) as the excerpt claims ("for each `f`
   there is a unique `u_f`"); independence of the extension is `reading_pairing_indep_extension`.
   If solutions did not exist, `DNMapEq` would hold trivially and `reading_thm_main` would be
   false, so the "for all solutions" formulation cannot make the main theorem vacuous.

9. Conclusion of thm:main: `λ₁ = λ₂` and `μ₁ = μ₂` at every point of `Ω` (pointwise, since the
   moduli are continuous representatives). The abstract's "uniquely determines both real smooth
   Lamé moduli" is stated as equality on `Ω̄` (the moduli are elements of `C^∞(Ω̄)`); by continuity
   this is equivalent to equality on `Ω`. "Full static" map = the whole map on all of
   `H^{1/2}(∂Ω; ℝ³)` at zero frequency, as encoded by `DNMapEq`.

10. Junk values avoided: `fderiv` only of `C^∞` test fields (`pd`, `jac` are applied only to test
   functions; weak derivatives of Sobolev fields are data, not `fderiv`), Bochner integrals only of
   integrable functions (see 4, 7, 8), the `H¹` distance as a lower integral, no division other than
   the real constant `1/2`, no `Classical.choose`.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading C of O140: global uniqueness for the smooth isotropic elasticity inverse problem.

Space: `E3 = EuclideanSpace ℝ (Fin 3)`, coefficients `λ μ : E3 → ℝ`, vector fields `VecField = Fin 3 → E3 → ℝ`.
Sobolev and trace notions are defined below from scratch (Mathlib has none of them here). All integrals
are over `Ω` with `volume`; integrands are integrable under the stated hypotheses (see comments).
Choices and ambiguities are listed in the comment block after the code.
-/

namespace ReaderC

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A (real) vector field on `ℝ³`, as its three component functions. -/
abbrev VecField := Fin 3 → E3 → ℝ

/-- A bounded connected open set with smooth boundary: at every boundary point there is a neighbourhood
`U` and a `C^∞` function `g` on `ℝ³` whose derivative does not vanish on `U`, with `Ω ∩ U = {g < 0} ∩ U`.
This is the local defining-function form of the smooth boundary, equivalent to local flattening of the boundary
by the implicit function theorem. -/
def SmoothBdd (Ω : Set E3) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∀ p ∈ frontier Ω, ∃ U ∈ 𝓝 p, ∃ g : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x ∈ U, fderiv ℝ g x ≠ 0) ∧ ∀ x ∈ U, (x ∈ Ω ↔ g x < 0)

/-- `λ` is the restriction to `closure Ω` of a `C^∞` function on `ℝ³` (one of the choices in the excerpt's `C^∞(Ω̄)`). -/
def SmoothOnClosure (Ω : Set E3) (f : E3 → ℝ) : Prop :=
  ∃ F : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ x ∈ closure Ω, f x = F x

/-- Admissible moduli: smooth on `Ω̄`, `μ > 0` and `3λ + 2μ > 0` on `Ω̄` (eq:energy-positivity). -/
def Admissible (Ω : Set E3) (lam mu : E3 → ℝ) : Prop :=
  SmoothOnClosure Ω lam ∧ SmoothOnClosure Ω mu ∧
    (∀ x ∈ closure Ω, 0 < mu x) ∧ (∀ x ∈ closure Ω, 0 < 3 * lam x + 2 * mu x)

/-- Partial derivative `∂_i φ(x)` of a scalar function (classical `fderiv`; junk only where `φ` is not differentiable,
which never happens for the smooth test functions used here). -/
noncomputable def partialD (i : Fin 3) (φ : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- `G` is a weak gradient of `u` on `Ω`: each `G k i` is in `L²(Ω)` and, for every smooth compactly supported `φ`
on `ℝ³`, `∫_Ω u_k ∂_i φ = - ∫_Ω G_{k,i} φ`. Here `G k i = ∂_i u_k` in the weak sense. -/
def HasWeakGrad (Ω : Set E3) (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ) : Prop :=
  (∀ k, MemLp (u k) 2 (volume.restrict Ω)) ∧
    (∀ k i, MemLp (G k i) 2 (volume.restrict Ω)) ∧
    ∀ (k i : Fin 3) (φ : E3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x in Ω, u k x * partialD i φ x = -∫ x in Ω, G k i x * φ x

/-- `H¹(Ω; ℝ³)`: vector fields with a weak gradient (the weak-derivative definition, equivalent to the
closure of smooth jets in the H¹ norm for smooth bounded `Ω`). Membership is `∃ G`, and the weak gradient
itself is never chosen: all statements quantify over `G`. -/
def H1 (Ω : Set E3) : Set VecField :=
  {u | ∃ G : Fin 3 → Fin 3 → E3 → ℝ, HasWeakGrad Ω u G}

/-- The symmetric gradient `e(u)_{ij} = (G_{ij} + G_{ji}) / 2` of the weak gradient matrix `G`. -/
noncomputable def strainG (G : Fin 3 → Fin 3 → E3 → ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  (G i j x + G j i x) / 2

/-- `div u = Σ_k ∂_k u_k`. -/
noncomputable def divG (G : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) : ℝ :=
  ∑ k, G k k x

/-- The integrand of the energy pairing, `λ div u div v + 2μ e(u):e(v)` with `A:B = tr(Aᵀ B) = Σ A_{ij} B_{ij}`. -/
noncomputable def bil (lam mu : E3 → ℝ) (Gu Gv : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) : ℝ :=
  lam x * divG Gu x * divG Gv x +
    2 * mu x * ∑ i, ∑ j, strainG Gu i j x * strainG Gv i j x

/-- Test fields: smooth, compactly supported in `Ω`. -/
def TestVec (Ω : Set E3) (φ : VecField) : Prop :=
  ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ Ω

/-- Gradient matrix of a smooth vector field: `(∇φ)_{k,i} = ∂_i φ_k`. -/
noncomputable def gradOf (φ : VecField) : Fin 3 → Fin 3 → E3 → ℝ :=
  fun k i => partialD i (φ k)

/-- `u` is a weak solution of `L_{λ,μ} u = 0` in `Ω` with weak gradient `G`:
`u ∈ H¹` with gradient `G`, and `∫_Ω [λ div u div φ + 2μ e(u):e(φ)] = 0` for all test fields `φ` in `Ω`. -/
def IsWeakSol (Ω : Set E3) (lam mu : E3 → ℝ) (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ) : Prop :=
  HasWeakGrad Ω u G ∧
    ∀ φ : VecField, TestVec Ω φ → ∫ x in Ω, bil lam mu G (gradOf φ) x = 0

/-- `f` is the trace of `u` (with weak gradient `G`) on `∂Ω`: there are `C^∞` fields `w n` on `ℝ³` with
`w n → u` in `H¹(Ω)` and `w n|∂Ω → f` in `L²(∂Ω)`, where `∂Ω` is measured by the surface measure
`Measure.hausdorffMeasure 2` (for smooth boundaries this is the surface measure). This is the standard
density definition of the trace; it is single-valued by the trace theorem (not proved here). -/
def IsTrace (Ω : Set E3) (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ) (f : E3 → Fin 3 → ℝ) : Prop :=
  ∃ w : ℕ → VecField,
    (∀ n k, ContDiff ℝ (⊤ : ℕ∞) (w n k)) ∧
    Tendsto (fun n => ∫⁻ x in Ω, ∑ k, (edist (w n k x) (u k x) ^ 2 +
        ∑ i, edist (partialD i (w n k) x) (G k i x) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ x in frontier Ω, (∑ k, edist (w n k x) (f x k) ^ 2)
        ∂(Measure.hausdorffMeasure 2)) atTop (𝓝 0)

/-- `H^{1/2}(∂Ω; ℝ³)`, the trace space: boundary data that are traces of some `H¹` field.
This is `H¹` modulo `H¹₀ = {u : IsTrace u 0}`, identified through the trace. -/
def TraceSpace (Ω : Set E3) : Set (E3 → Fin 3 → ℝ) :=
  {f | ∃ (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ), HasWeakGrad Ω u G ∧ IsTrace Ω u G f}

/-- The displacement-to-traction relation of eq:physical-dn, relationally: `r = ⟨Λ f, g⟩` holds when there is a
weak solution `u` with trace `f` and, for every `H¹` field `v` with trace `g`, the energy pairing of `u` and `v`
equals `r`. No `Classical.choose` is used; `Λ` is a relation with values in `ℝ`. -/
def DNRel (Ω : Set E3) (lam mu : E3 → ℝ) (f g : E3 → Fin 3 → ℝ) (r : ℝ) : Prop :=
  ∃ (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ), IsWeakSol Ω lam mu u G ∧ IsTrace Ω u G f ∧
    ∀ (v : VecField) (Gv : Fin 3 → Fin 3 → E3 → ℝ), HasWeakGrad Ω v Gv → IsTrace Ω v Gv g →
      r = ∫ x in Ω, bil lam mu G Gv x

/-- Theorem thm:main: if the displacement-to-traction maps agree, `Λ_{λ₁,μ₁} = Λ_{λ₂,μ₂}`, as bilinear forms
on `H^{1/2} × H^{1/2}` (equivalently as maps into the dual), then `λ₁ = λ₂` and `μ₁ = μ₂` throughout `Ω`. -/
theorem reading_main (Ω : Set E3) (hΩ : SmoothBdd Ω)
    (lam₁ mu₁ lam₂ mu₂ : E3 → ℝ)
    (h₁ : Admissible Ω lam₁ mu₁) (h₂ : Admissible Ω lam₂ mu₂)
    (hΛ : ∀ f ∈ TraceSpace Ω, ∀ g ∈ TraceSpace Ω, ∀ r : ℝ,
      DNRel Ω lam₁ mu₁ f g r ↔ DNRel Ω lam₂ mu₂ f g r) :
    ∀ x ∈ Ω, lam₁ x = lam₂ x ∧ mu₁ x = mu₂ x := sorry

/-- For each boundary datum `f` in the trace space there is a unique weak solution `u_f` with trace `f`,
in the sense that solutions agree almost everywhere. Read as the excerpt's claim under eq:energy-positivity. -/
theorem reading_unique_solution (Ω : Set E3) (hΩ : SmoothBdd Ω)
    (lam mu : E3 → ℝ) (h : Admissible Ω lam mu) (f : E3 → Fin 3 → ℝ) (hf : f ∈ TraceSpace Ω) :
    ∃ u : VecField, (∃ G : Fin 3 → Fin 3 → E3 → ℝ, IsWeakSol Ω lam mu u G ∧ IsTrace Ω u G f) ∧
      ∀ v : VecField, (∃ G : Fin 3 → Fin 3 → E3 → ℝ, IsWeakSol Ω lam mu v G ∧ IsTrace Ω v G f) →
        ∀ k, v k =ᵐ[volume.restrict Ω] u k := sorry

/-- The abstract's sentence: both real smooth Lamé moduli are determined by the full static displacement-to-traction
map on every bounded connected smooth domain in `ℝ³`, provided `μ > 0` and `3λ + 2μ > 0` on the closure. -/
theorem reading_abstract :
    ∀ Ω : Set E3, SmoothBdd Ω →
      ∀ lam₁ mu₁ lam₂ mu₂ : E3 → ℝ, Admissible Ω lam₁ mu₁ → Admissible Ω lam₂ mu₂ →
        (∀ f ∈ TraceSpace Ω, ∀ g ∈ TraceSpace Ω, ∀ r : ℝ,
          DNRel Ω lam₁ mu₁ f g r ↔ DNRel Ω lam₂ mu₂ f g r) →
        ∀ x ∈ Ω, lam₁ x = lam₂ x ∧ mu₁ x = mu₂ x := sorry

/-
Ambiguities and choices (reading C, O140):
1. Domain: `Ω` is an open, bounded, connected subset of `ℝ³` with smooth boundary. Mathlib has no smooth-boundary
   predicate, so `SmoothBdd` uses local defining functions: at each boundary point `p` a neighbourhood `U` and a
   `C^∞` function `g` on `ℝ³` with nonvanishing derivative on `U` and `Ω ∩ U = {g < 0} ∩ U`. This is the usual
   notion (equivalent to flattening charts by the implicit function theorem). Connectedness is `IsConnected Ω`.
2. Coefficients: `SmoothOnClosure Ω f` means `f` agrees on `closure Ω` with a `C^∞` function on `ℝ³`
   (restrictions of smooth functions on a neighbourhood of Ω̄, the first choice offered). Values of `λ, μ` off
   `closure Ω` are irrelevant. Positivity `μ > 0`, `3λ + 2μ > 0` is on `closure Ω`.
3. Sobolev space: `H1 Ω` is the set of vector fields `u` with a weak gradient `G`, where `HasWeakGrad` requires
   `u_k, G_{k,i}` in `L²(Ω)` and the weak derivative identity for all smooth compactly supported scalar test
   functions. The integrals are integrable: `u_k, G_{ki}` are `L²`, hence `L¹`, on bounded `Ω`, and the test
   functions are bounded. The weak gradient is never chosen: `H1` is an `∃ G` predicate and the statements quantify over `G`.
   This is the weak-derivative definition, not the closure of smooth jets. The two are equivalent for smooth bounded Ω;
   the equivalence is not proved here.
4. Trace: `IsTrace Ω u G f` is the density definition: smooth fields `w n` on `ℝ³` converge to `u` in `H¹(Ω)` and their
   boundary restrictions converge to `f` in `L²(∂Ω)` for the surface measure `Measure.hausdorffMeasure 2` restricted to
   `frontier Ω`. Surface measure is the 2-dimensional Hausdorff measure, which equals the surface measure for smooth
   boundaries. The trace is not a function defined on `H¹` in Lean: the relation `IsTrace` is the graph of the
   trace, and its single-valuedness is a theorem of the trace theory that is not asserted here.
5. H^{1/2}: `TraceSpace Ω = {f | ∃ u ∈ H¹ with trace f}`, the image of the trace. `H¹₀` is `{u | IsTrace u 0}`, not
   used in the statements. `H^{-1/2}` is not defined; the Dirichlet-to-Neumann map is the relation `DNRel`, which
   takes values in `ℝ` through the energy pairing, i.e. as a bilinear form on `H^{1/2} × H^{1/2}`.
   Equality `Λ₁ = Λ₂` is read as equality of these forms, `DNRel₁ f g r ↔ DNRel₂ f g r` for all `f, g` and `r`.
   Pairing with all `g` determines the functional `⟨Λ f, ·⟩`, which is how the dual element is identified.
6. Strain, stress, div: `strainG G i j x = (G i j x + G j i x)/2` is `e(u)`, `divG G x = Σ_k G k k x`,
   and the stress `σ(u) = λ div u I + 2μ e(u)` enters the weak form through `bil`, which is `σ(u):∇φ` with
   `A:B = Σ A_{ij} B_{ij}`. The weak equation `div σ(u) = 0` is tested against compactly supported smooth fields
   in `Ω` (the H¹₀ closure is handled by density, which is not formalised here).
7. Weak solution and existence/uniqueness: `IsWeakSol` is a predicate, so no `Classical.choose` of an unproved
   existence is used. `DNRel` uses `∃ u` for the solution, and `reading_unique_solution` is the excerpt's claim
   that for each `f` there is a unique solution, stated as existence plus a.e. uniqueness. It is a claim to be read,
   with no proof assumed in the statements.
8. Pairing: `DNRel`'s value is `∫_Ω bil λ μ G Gv` (eq:physical-dn). Integrability follows from `L²` gradients and
   bounded coefficients on the compact `closure Ω`, so the Bochner integral is not junk.
9. `reading_main` takes `Ω` as a parameter with `SmoothBdd Ω`; `reading_abstract` is the universal form over all
   smooth bounded connected `Ω`, which is the abstract's sentence. Conclusions are read on `Ω` (the open set),
   which is the text's "throughout Ω".
10. Universe and field: everything is over `ℝ`, with `E3 = EuclideanSpace ℝ (Fin 3)`.
-/

end ReaderC

end WrapC
