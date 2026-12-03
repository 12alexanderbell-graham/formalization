import Mathlib

namespace ReaderB

open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

/-! Joint metric/conductivity nonuniqueness: reading of the statements (scalar Calderon problem). -/

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ## Domains -/

/-- A bounded connected Lipschitz domain: bounded, open, connected, and near every boundary
point `p` there are a unit vector `ν`, a radius `r > 0`, a Lipschitz function `h : E n → ℝ`
(only its values on the hyperplane `ν⊥` matter) such that in the ball `B(p, r)`,
`x ∈ Ω ↔ ⟪x - p, ν⟫ < h (x - ⟪x - p, ν⟫ ν)` (a Lipschitz subgraph in direction `ν`). -/
def IsLipschitzDomain (Ω : Set (E n)) : Prop :=
  Bornology.IsBounded Ω ∧ IsOpen Ω ∧ IsConnected Ω ∧
    ∀ p ∈ frontier Ω, ∃ (ν : E n) (r : ℝ) (K : NNReal) (h : E n → ℝ),
      ‖ν‖ = 1 ∧ 0 < r ∧ LipschitzWith K h ∧
        ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ ⟪x - p, ν⟫ < h (x - p - ⟪x - p, ν⟫ • ν)

/-! ## Weak Sobolev notions, with weak derivatives and no trace operator -/

/-- Smooth test functions with compact support inside `Ω`. -/
def IsTest (Ω : Set (E n)) (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `u ∈ H¹(Ω)` with weak gradient `g`: `u` and `g` are `L²(Ω)` and
`∫_Ω u ∂_w φ = - ∫_Ω ⟪g, w⟫ φ` for every test function `φ` and every direction `w`.
(All integrals are of integrable functions: `L²` times a bounded compactly supported one.) -/
def IsH1 (Ω : Set (E n)) (u : E n → ℝ) (g : E n → E n) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
    ∀ φ, IsTest Ω φ → ∀ w : E n,
      ∫ x in Ω, u x * fderiv ℝ φ x w = - ∫ x in Ω, ⟪g x, w⟫ * φ x

/-- `u ∈ H¹₀(Ω)` with weak gradient `g`: `u ∈ H¹(Ω)` and `u` is the `H¹(Ω)`-limit of test
functions: `φₖ → u` in `L²` and `∇φₖ → g` in `L²` (`∇φ x` is `gradient φ x`). -/
def IsH10 (Ω : Set (E n)) (u : E n → ℝ) (g : E n → E n) : Prop :=
  IsH1 Ω u g ∧ ∃ φ : ℕ → E n → ℝ, (∀ k, IsTest Ω (φ k)) ∧
    Tendsto (fun k => ∫ x in Ω, (φ k x - u x) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ x in Ω, ‖gradient (φ k) x - g x‖ ^ 2) atTop (𝓝 0)

/-- Admissible conductivities: a.e. measurable on `Ω` with `c ≤ γ ≤ C` almost everywhere. -/
def IsAdmissible (Ω : Set (E n)) (c C : ℝ) (γ : E n → ℝ) : Prop :=
  0 < c ∧ c < C ∧ AEStronglyMeasurable γ (volume.restrict Ω) ∧
    ∀ᵐ x ∂(volume.restrict Ω), c ≤ γ x ∧ γ x ≤ C

/-- `u` (with weak gradient `g`) is a weak solution of `div(γ ∇u) = 0` in `Ω`:
`∫ γ ∇u · ∇φ = 0` for every `φ ∈ H¹₀(Ω)` with weak gradient `h`. -/
def IsWeakSolution (Ω : Set (E n)) (γ : E n → ℝ) (u : E n → ℝ) (g : E n → E n) : Prop :=
  IsH1 Ω u g ∧ ∀ φ h, IsH10 Ω φ h → ∫ x in Ω, γ x * ⟪g x, h x⟫ = 0

/-- `Λ_{γ₀} = Λ_{γ₁}`, stated without traces. Two `H¹` functions have the same trace iff their
difference is in `H¹₀` (for Lipschitz `Ω`); `⟨Λ_γ f, g⟩ = ∫ γ ∇u_f · ∇v` for any `v` of trace
`g`. So: for all weak solutions `u₀` (for `γ₀`) and `u₁` (for `γ₁`) with `u₀ - u₁ ∈ H¹₀`
(same boundary value `f`) and all `v ∈ H¹`, `∫ γ₀ ∇u₀ · ∇v = ∫ γ₁ ∇u₁ · ∇v`. -/
def SameDN (Ω : Set (E n)) (γ₀ γ₁ : E n → ℝ) : Prop :=
  ∀ (u₀ u₁ v : E n → ℝ) (g₀ g₁ gv : E n → E n),
    IsWeakSolution Ω γ₀ u₀ g₀ → IsWeakSolution Ω γ₁ u₁ g₁ →
    IsH10 Ω (fun x => u₀ x - u₁ x) (fun x => g₀ x - g₁ x) →
    IsH1 Ω v gv →
    ∫ x in Ω, γ₀ x * ⟪g₀ x, gv x⟫ = ∫ x in Ω, γ₁ x * ⟪g₁ x, gv x⟫

/-- "Equals `1` in a neighbourhood of the boundary": an open set `U ⊇ ∂Ω` such that
`γ = 1` almost everywhere on `Ω ∩ U`. -/
def OneNearBoundary (Ω : Set (E n)) (γ : E n → ℝ) : Prop :=
  ∃ U : Set (E n), IsOpen U ∧ frontier Ω ⊆ U ∧ ∀ᵐ x ∂(volume.restrict (Ω ∩ U)), γ x = 1

/-- The set where the two conductivities differ (inside `Ω`) has positive Lebesgue measure. -/
def DifferOnPositive (Ω : Set (E n)) (γ₀ γ₁ : E n → ℝ) : Prop :=
  0 < volume {x | x ∈ Ω ∧ γ₀ x ≠ γ₁ x}

/-- The ball `B(0, 3) ⊂ ℝ³`. -/
def ball3 : Set (E 3) := Metric.ball 0 3

/-- The conclusion of Theorem 1.1 for given constants `c, C`: functions `γ₀, γ₁` with
(i) bounds, (ii) equal `1` near the boundary, (iii) differing on a set of positive measure,
(iv) the same Dirichlet-to-Neumann operator. -/
def Thm11At (c C : ℝ) : Prop :=
  ∃ γ₀ γ₁ : E 3 → ℝ,
    IsAdmissible ball3 c C γ₀ ∧ IsAdmissible ball3 c C γ₁ ∧
    OneNearBoundary ball3 γ₀ ∧ OneNearBoundary ball3 γ₁ ∧
    DifferOnPositive ball3 γ₀ γ₁ ∧ SameDN ball3 γ₀ γ₁

/-- Theorem 1.1, the whole statement: there are constants `0 < c < C < ∞` and `γ₀, γ₁`
with items (i)-(iv). -/
theorem reading_thm11 : ∃ c C : ℝ, 0 < c ∧ c < C ∧ Thm11At c C := by
  sorry

/-- Theorem 1.1, item (i): `c ≤ γⱼ ≤ C` a.e., `j = 0, 1`, separately. -/
theorem reading_thm11_i : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ γ₀ γ₁ : E 3 → ℝ,
    IsAdmissible ball3 c C γ₀ ∧ IsAdmissible ball3 c C γ₁ := by
  sorry

/-- Theorem 1.1, items (i)-(ii) together with the others are the single statement
`reading_thm11`; the four items as the separate conjuncts of one existential. -/
theorem reading_thm11_items : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ γ₀ γ₁ : E 3 → ℝ,
    (IsAdmissible ball3 c C γ₀ ∧ IsAdmissible ball3 c C γ₁) ∧
    (OneNearBoundary ball3 γ₀ ∧ OneNearBoundary ball3 γ₁) ∧
    DifferOnPositive ball3 γ₀ γ₁ ∧ SameDN ball3 γ₀ γ₁ := by
  sorry

/-- The scalar Calderon uniqueness assertion in dimension `n`, with only bounded
measurability and uniform positivity: for every bounded connected Lipschitz domain and every
`0 < c < C` and admissible `γ₀, γ₁` with the same Dirichlet-to-Neumann operator, `γ₀ = γ₁`
almost everywhere in `Ω`. -/
def CalderonUniqueness (n : ℕ) : Prop :=
  ∀ (Ω : Set (E n)) (c C : ℝ) (γ₀ γ₁ : E n → ℝ), IsLipschitzDomain Ω →
    IsAdmissible Ω c C γ₀ → IsAdmissible Ω c C γ₁ → SameDN Ω γ₀ γ₁ →
    ∀ᵐ x ∂(volume.restrict Ω), γ₀ x = γ₁ x

/-- "The assertion quantified over every `n ≥ 3` is false." -/
theorem reading_not_uniqueness_all_n : ¬ ∀ n : ℕ, 3 ≤ n → CalderonUniqueness n := by
  sorry

/-- Corollary 1.2. Let `c, C` be constants for which Theorem 1.1 holds (`Thm11At c C`).
For every bounded connected Lipschitz domain `Ω ⊂ ℝ³` and every `m ≥ 1` and pairwise disjoint
balls `B(xᵢ, rᵢ) ⋐ Ω` there are conductivities `γ_ε`, `ε ∈ {0,1}^m`, with bounds
`c ≤ γ_ε ≤ C`, `γ_ε = 1` on `Ω ∖ ⋃ Bᵢ`, all with the same Dirichlet-to-Neumann operator, and
distinct ones differing on a set of positive measure (hence pairwise distinct). -/
theorem reading_cor12 :
    ∀ c C : ℝ, Thm11At c C →
    ∀ Ω : Set (E 3), IsLipschitzDomain Ω →
    ∀ (m : ℕ), 1 ≤ m → ∀ (x : Fin m → E 3) (r : Fin m → ℝ),
      (∀ i, 0 < r i) → (∀ i, Metric.closedBall (x i) (r i) ⊆ Ω) →
      (Pairwise fun i j => Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j) (r j))) →
    ∃ γ : (Fin m → Bool) → E 3 → ℝ,
      (∀ ε, IsAdmissible Ω c C (γ ε)) ∧
      (∀ ε, ∀ y ∈ Ω \ ⋃ i, Metric.ball (x i) (r i), γ ε y = 1) ∧
      (∀ ε ε', SameDN Ω (γ ε) (γ ε')) ∧
      (∀ ε ε', ε ≠ ε' → DifferOnPositive Ω (γ ε) (γ ε')) := by
  sorry

/-!
Ambiguities and choices.

* No trace spaces. `H¹(Ω)` is `IsH1`: `u, g ∈ L²(Ω)` with the weak-gradient identity against
  smooth compactly supported test functions (`ContDiff ℝ ∞`, compact support, `tsupport ⊆ Ω`),
  derivative `fderiv ℝ φ x w` of a smooth `φ` (never junk). `H¹₀(Ω)` is the closure of test
  functions in the `H¹` norm, as `L²` convergence of function and gradient (the gradient of a
  smooth function is `gradient`). All integrals are of integrable functions, so no Bochner junk
  value: `L²` times bounded with compact support (test), `L²` times `L²` (energies; `γ` bounded
  in the admissible case). `SameDN` and `IsWeakSolution` are only meant for admissible `γ`.
* Functions are genuine functions `E n → ℝ` (a.e. classes are handled by `∀ᵐ` and by measure
  restricted to `Ω`), not `Lp` elements: `γ` is only controlled a.e., `OneNearBoundary` is
  a.e. on `Ω ∩ U`, and "differ" is positive measure, not pointwise.
* Trace and `H^{±1/2}`. "Same trace" is replaced by "difference in `H¹₀`", the standard
  characterization on a Lipschitz domain. `Λ_γ f` for `f = Tr u₀` is paired with `g = Tr v`
  by `∫ γ ∇u_f · ∇v`; independence of `v` is the weak equation, so the operator equality
  `Λ_{γ₀} = Λ_{γ₁}` is exactly `SameDN`: for all solutions with equal boundary values
  and all `H¹` functions `v`. What this loses: it does not assert existence/uniqueness of
  solutions `u_f` for each `f ∈ H^{1/2}` (Lax-Milgram) nor surjectivity of the trace; if it
  failed, `SameDN` would be vacuous, but both hold for Lipschitz domains, so `SameDN` is
  equivalent to the paper's operator equality. Boundedness `H^{1/2} → H^{-1/2}` is not stated.
* "Lipschitz domain": `IsLipschitzDomain`: bounded, open, connected, boundary locally the
  graph of a Lipschitz function (in direction a unit vector, in a ball around each boundary
  point). The Lipschitz function is defined on all of `ℝⁿ` (only its values on the
  hyperplane are used; any Lipschitz function on the hyperplane extends). The ball `B(0,3)`
  is not proved here to satisfy this.
* `L^∞` with `c ≤ γ ≤ C`: `AEStronglyMeasurable` on `Ω` plus a.e. bounds, with `0 < c < C`.
  `C < ∞` automatic as real.
* "Equals 1 in a neighbourhood of the boundary": open `U ⊇ ∂Ω`, `γ = 1` a.e. on `Ω ∩ U`.
* `|{γ₀ ≠ γ₁}| > 0`: `volume {x ∈ Ω | γ₀ x ≠ γ₁ x}` (ENNReal) `> 0`; `Ω` bounded so no `⊤` issue.
* "Assertion quantified over every `n ≥ 3` is false": `¬ ∀ n ≥ 3, CalderonUniqueness n`, where
  `CalderonUniqueness n` is the uniqueness for every bounded connected Lipschitz domain and
  constants (my reading of "scalar Calderon uniqueness assertion with only bounded
  measurability and uniform positivity"); the paper's text gives no exact formula.
* Corollary 1.2: `c, C` are "the constants in Theorem 1.1": rendered as any constants for which
  `Thm11At c C` holds. Balls: open `B(xᵢ, rᵢ)` with `rᵢ > 0`, pairwise disjoint, closed ball
  `⊆ Ω` (so compactly inside `Ω`, `B ⋐ Ω`). "`γ_ε = 1` on `Ω ∖ ⋃ Bᵢ`" pointwise, which is
  equivalent to a.e. up to changing representatives. "Pairwise distinct" is implied by
  positive measure of the difference (stated), and `Fin m → Bool` indexes `{0,1}^m`.
-/

end ReaderB
