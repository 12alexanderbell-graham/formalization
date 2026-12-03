import Mathlib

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
