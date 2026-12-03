import Mathlib

/-!
Blind reading of the scalar-conductivity nonuniqueness paper (O125), written from the excerpt
only. Ambient spaces are `Rn n := EuclideanSpace ℝ (Fin n)` (Lebesgue measure and Euclidean
balls). Sobolev spaces are not in Mathlib, so `H¹` is written with weak derivatives tested
against smooth compactly supported functions, and the Dirichlet-to-Neumann equality is written
as equality of energy pairings with every `H¹` function (no trace spaces).
-/

open MeasureTheory Metric Filter Topology
open scoped ContDiff

namespace ReaderC

noncomputable section

/-- Euclidean space `ℝ^n`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Test functions on `U`: smooth, compactly supported, with support inside `U`. -/
def IsTestFn {n : ℕ} (U : Set (Rn n)) (ψ : Rn n → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U

/-- The gradient of a function at `x`, as its `n` partial derivatives. -/
def gradOf {n : ℕ} (ψ : Rn n → ℝ) (x : Rn n) : Fin n → ℝ :=
  fun j => fderiv ℝ ψ x (EuclideanSpace.single j 1)

/-- `g` is the weak gradient of `u` on `U`: for every test function `ψ` on `U`,
`∫ u ∂_j ψ = -∫ g_j ψ` for each coordinate `j`. -/
def HasWeakGrad {n : ℕ} (U : Set (Rn n)) (u : Rn n → ℝ) (g : Rn n → Fin n → ℝ) : Prop :=
  ∀ ψ : Rn n → ℝ, IsTestFn U ψ → ∀ j : Fin n,
    ∫ x in U, u x * gradOf ψ x j = -∫ x in U, g x j * ψ x

/-- `u ∈ H¹(U)` with weak gradient `g` (both `u` and `g` in `L²(U)`). -/
def IsH1Grad {n : ℕ} (U : Set (Rn n)) (u : Rn n → ℝ) (g : Rn n → Fin n → ℝ) : Prop :=
  MemLp u 2 (volume.restrict U) ∧ (∀ j : Fin n, MemLp (fun x => g x j) 2 (volume.restrict U)) ∧
    HasWeakGrad U u g

/-- `u ∈ H¹(U)`: some weak gradient exists in `L²`. -/
def IsH1 {n : ℕ} (U : Set (Rn n)) (u : Rn n → ℝ) : Prop :=
  ∃ g : Rn n → Fin n → ℝ, IsH1Grad U u g

/-- `w ∈ H¹₀(U)`: `w ∈ H¹(U)` and `w` is an `H¹`-limit of test functions on `U`. This is the
closure of `C_c^∞(U)` in `H¹(U)`, written as a sequence and with the weak gradient `g`
of `w` in the convergence. -/
def IsH10 {n : ℕ} (U : Set (Rn n)) (w : Rn n → ℝ) : Prop :=
  IsH1 U w ∧ ∃ (φ : ℕ → Rn n → ℝ) (g : Rn n → Fin n → ℝ),
    (∀ k, IsTestFn U (φ k)) ∧ IsH1Grad U w g ∧
    Tendsto (fun k => ∫ x in U, ((φ k x - w x) ^ 2 + ∑ j, (gradOf (φ k) x j - g x j) ^ 2))
      atTop (𝓝 0)

/-- `u` is a weak solution of `∇·(γ∇u) = 0` on `U` with weak gradient `g`:
`∫ γ ∇u · ∇φ = 0` for every test function `φ` on `U`. (Testing against `H¹₀(U)` is the
same as testing against `C_c^∞(U)` for bounded `γ`, by density.) -/
def IsWeakSol {n : ℕ} (γ : Rn n → ℝ) (U : Set (Rn n)) (u : Rn n → ℝ)
    (g : Rn n → Fin n → ℝ) : Prop :=
  IsH1Grad U u g ∧ ∀ φ : Rn n → ℝ, IsTestFn U φ →
    ∫ x in U, γ x * ∑ j, g x j * gradOf φ x j = 0

/-- Equality of the full weak Dirichlet-to-Neumann operators on `U`, written without trace
spaces: for any two weak solutions `u0` (for `γ0`) and `u1` (for `γ1`) with the same boundary
values (`u0 - u1 ∈ H¹₀(U)`), and every `v ∈ H¹(U)` with weak gradient `gv`, the energy pairings
`∫ γ0 ∇u0 · ∇v` and `∫ γ1 ∇u1 · ∇v` agree. Since `∫ γ ∇u · ∇v` depends on `v` only through its
trace, this is the equality of the pairings `⟨Λ_{γ0} f, g⟩ = ⟨Λ_{γ1} f, g⟩` for all `f, g`. -/
def SameDN {n : ℕ} (U : Set (Rn n)) (γ0 γ1 : Rn n → ℝ) : Prop :=
  ∀ (u0 u1 : Rn n → ℝ) (g0 g1 : Rn n → Fin n → ℝ),
    IsWeakSol γ0 U u0 g0 → IsWeakSol γ1 U u1 g1 → IsH10 U (fun x => u0 x - u1 x) →
    ∀ (v : Rn n → ℝ) (gv : Rn n → Fin n → ℝ), IsH1Grad U v gv →
      ∫ x in U, γ0 x * ∑ j, g0 x j * gv x j = ∫ x in U, γ1 x * ∑ j, g1 x j * gv x j

/-- `γ` is measurable, and `c ≤ γ ≤ C` almost everywhere on `U`. -/
def IsBoundedConductivity {n : ℕ} (U : Set (Rn n)) (γ : Rn n → ℝ) (c C : ℝ) : Prop :=
  Measurable γ ∧ ∀ᵐ x ∂(volume.restrict U), c ≤ γ x ∧ γ x ≤ C

/-- A bounded connected Lipschitz domain in `ℝ^n`, written as: open, bounded, connected, and
near each boundary point the domain is, in some orthonormal coordinates (`T`), the region
below a Lipschitz graph `ψ` over the remaining `n - 1` coordinates (`k` is the vertical axis,
and `ψ` does not depend on the coordinate `k`). -/
def IsLipschitzDomain {n : ℕ} (Ω : Set (Rn n)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∀ p ∈ frontier Ω, ∃ (T : Rn n ≃ₗᵢ[ℝ] Rn n) (k : Fin n) (r h : ℝ) (K : NNReal)
      (ψ : Rn n → ℝ),
      0 < r ∧ 0 < h ∧ LipschitzWith K ψ ∧
      (∀ y y' : Rn n, (∀ i, i ≠ k → y i = y' i) → ψ y = ψ y') ∧
      ∀ z : Rn n, (∀ i, i ≠ k → |(T (z - p)) i| < r) → |(T (z - p)) k| < h →
        (z ∈ Ω ↔ (T (z - p)) k < ψ (T (z - p)))

/-- The scalar Calderón uniqueness assertion in dimension `n`: on every bounded connected
Lipschitz domain, two bounded measurable conductivities with uniform bounds `c ≤ γ ≤ C`
(`0 < c ≤ C`) and equal full Dirichlet-to-Neumann operators agree almost everywhere. -/
def CalderonUniqueness (n : ℕ) : Prop :=
  ∀ Ω : Set (Rn n), IsLipschitzDomain Ω → ∀ c C : ℝ, 0 < c → c ≤ C →
    ∀ γ0 γ1 : Rn n → ℝ, IsBoundedConductivity Ω γ0 c C → IsBoundedConductivity Ω γ1 c C →
      SameDN Ω γ0 γ1 → γ0 =ᵐ[volume.restrict Ω] γ1

/-- Theorem 1.1 (all four items). -/
theorem reading_thm1_1 :
    ∃ (γ0 γ1 : Rn 3 → ℝ) (c C : ℝ), 0 < c ∧ c < C ∧
      IsBoundedConductivity (ball (0 : Rn 3) 3) γ0 c C ∧
      IsBoundedConductivity (ball (0 : Rn 3) 3) γ1 c C ∧
      (∃ r : ℝ, 0 ≤ r ∧ r < 3 ∧
        ∀ x ∈ ball (0 : Rn 3) 3, r < ‖x‖ → γ0 x = 1 ∧ γ1 x = 1) ∧
      0 < volume {x : Rn 3 | x ∈ ball (0 : Rn 3) 3 ∧ γ0 x ≠ γ1 x} ∧
      SameDN (ball (0 : Rn 3) 3) γ0 γ1 := sorry

/-- The sentence "the assertion quantified over every `n ≥ 3` is false". -/
theorem reading_not_for_every_n_ge_3 : ¬ ∀ n : ℕ, 3 ≤ n → CalderonUniqueness n := sorry

/-- Corollary 1.2 (localized nonuniqueness). For every bounded connected Lipschitz domain `Ω`
in `ℝ³`, every finite family of pairwise disjoint balls with closures inside `Ω`, there are
`2^m` pairwise distinct conductivities indexed by `Fin m → Fin 2` (that is `{0,1}^m`), with
bounds `c ≤ γ ≤ C`, equal to one off the balls, with equal full DN operators, and distinct
ones differ on a set of positive measure. -/
theorem reading_cor1_2 :
    ∀ Ω : Set (Rn 3), IsLipschitzDomain Ω →
    ∀ m : ℕ, 1 ≤ m → ∀ (z : Fin m → Rn 3) (ρ : Fin m → ℝ),
      (∀ i, 0 < ρ i) →
      Pairwise (fun i j => Disjoint (ball (z i) (ρ i)) (ball (z j) (ρ j))) →
      (∀ i, closure (ball (z i) (ρ i)) ⊆ Ω) →
      ∃ (c C : ℝ), 0 < c ∧ c ≤ C ∧
        ∃ γ : (Fin m → Fin 2) → Rn 3 → ℝ,
          Function.Injective γ ∧
          (∀ ε, IsBoundedConductivity Ω (γ ε) c C ∧
            ∀ x ∈ Ω, (∀ i, x ∉ ball (z i) (ρ i)) → γ ε x = 1) ∧
          (∀ ε ε' : Fin m → Fin 2, ε ≠ ε' →
            0 < volume {x : Rn 3 | x ∈ Ω ∧ γ ε x ≠ γ ε' x}) ∧
          (∀ ε ε' : Fin m → Fin 2, SameDN Ω (γ ε) (γ ε')) := sorry

/-! Comment block: choices and ambiguities.

* Ambient space and measure. `Rn n = EuclideanSpace ℝ (Fin n)`, Lebesgue measure `volume`
  (Mathlib's measure on a finite-dimensional inner product space), and the Euclidean ball
  `ball 0 3` for `B(0, 3) ⊂ ℝ³`.
* Conductivities. `γ` is a genuine function `Rn n → ℝ`, `Measurable`, with `c ≤ γ ≤ C`
  almost everywhere on the domain (`IsBoundedConductivity`). The `L^∞` class is represented
  by such a function. The statements that depend on representatives (`|{γ0 ≠ γ1}| > 0`) are
  existence statements about specific functions, so no Lp-class junk arises. The corollary asks
  for `γ` on all of `ℝ³` but only the values on `Ω` are constrained, which is equivalent to the
  `L^∞(Ω)` statement.
* Test functions and H¹. `IsTestFn U ψ`: `ContDiff ℝ ∞ ψ` (smooth, with `∞` the usual
  notation for `((⊤ : ℕ∞) : WithTop ℕ∞)`), `HasCompactSupport ψ`, `tsupport ψ ⊆ U`.
  The derivative is `fderiv` (defined everywhere for smooth `ψ`), so no `deriv` junk.
* Weak gradient. `HasWeakGrad U u g`: the weak identity `∫ u ∂_j ψ = -∫ g_j ψ` for all test
  `ψ`. `IsH1Grad` also requires `u` and every `g_j` in `L²(U)`. Integrability holds for the
  integrands in the statements, so no Bochner-integral junk (`0` for non-integrable) enters:
  `IsH1Grad` is what makes the integrals well-defined.
* `H¹₀`. `IsH10 U w` is `w ∈ H¹(U)` and `w` is an `H¹`-limit of test functions on `U`
  (closure of `C_c^∞(U)`), written as a sequence `φ_k` with `∫ (φ_k - w)² + |∇φ_k - g|² → 0`.
* Weak solutions. `IsWeakSol γ U u g`: `u` is in `H¹(U)` with weak gradient `g`, and
  `∫ γ ∇u · ∇φ = 0` for all test `φ`. The excerpt states the equation with `φ ∈ H¹₀`, which
  is equivalent by density, because `γ` is bounded and `∇u ∈ L²`. The excerpt's `u_f` (unique
  solution with trace `f`) is not named; the pairs of solutions with equal traces quantify over
  all such solutions, which covers each `u_f`.
* Trace and Λ. Mathlib has no trace spaces, so the DN equality is written with no
  half-order Sobolev trace spaces on the boundary. `SameDN U γ0 γ1` says: for any weak solutions `u0`, `u1` (for `γ0`, `γ1`) whose
  difference lies in `H¹₀(U)` (equal boundary values, i.e. equal traces, which is the
  trace-zero characterization of `H¹₀` for Lipschitz domains), and any `v ∈ H¹(U)`, the energy
  pairings `∫ γ0 ∇u0 · ∇v` and `∫ γ1 ∇u1 · ∇v` agree. Here `∫ γ ∇u · ∇v` depends on `v` only
  through its trace (by the weak equation), so this is `⟨Λ_{γ0} f, g⟩ = ⟨Λ_{γ1} f, g⟩` for
  all `f` and all `g = tr v`, which is the operator equality `Λ_{γ0} = Λ_{γ1}`. This is the
  second option the brief suggests (energy forms on `H¹` modulo `H¹₀`).
* Weak gradients are unique only almost everywhere; the theorems quantify over all weak
  gradients (`g0`, `g1`, `gv`), so the statements do not depend on a choice.
* "Equal to 1 in a neighbourhood of the boundary". In Theorem 1.1 this is
  `∃ r, 0 ≤ r < 3` with `γ = 1` on `{x ∈ B(0,3) : r < |x|}`. The lower bound `0 ≤ r` avoids the
  trivial reading `r < 0` (which would force `γ = 1` on the whole ball).
* `|{γ0 ≠ γ1}| > 0`. `0 < volume {x | x ∈ ball ∧ γ0 x ≠ γ1 x}`, with values in `ℝ≥0∞`
  (no truncation).
* Lipschitz domain. `IsLipschitzDomain` is open, bounded, connected, and for every boundary
  point there are an isometry `T` (orthonormal coordinates), a vertical axis `k`, a cylinder
  of half-widths `r` (horizontal) and `h` (vertical), and a Lipschitz `ψ` independent of `y_k`
  with `Ω ∩ cylinder = {y_k < ψ(y')} ∩ cylinder` in the `T`-coordinates centred at the boundary
  point. This is the standard local graph description, written for dimension `n`. The corollary
  and the theorem only use it for `n = 3`; the uniqueness assertion uses it for every `n`.
  Connectedness is `IsConnected Ω`.
* Corollary 1.2. Balls are given by centres `z i` and radii `ρ i > 0`, pairwise disjoint, with
  `closure (ball) ⊆ Ω` (`B_i ⋐ Ω`, since closed balls are compact in `ℝ³`). The `2^m` conductivities
  are indexed by `Fin m → Fin 2` (`{0,1}^m`). `Function.Injective γ` gives pairwise distinctness;
  the positive-measure clause gives it quantitatively. The bounds are existentially quantified
  `c, C` (the "same bounds" of the paper: a common pair for the whole family; the corollary
  does not fix them to the theorem's numbers, which the excerpt does not name separately).
  The paper's "equal to 1 off the balls" is `γ ε x = 1` for `x ∈ Ω` outside all balls.
* Ill-posed pieces avoided: no `Real.sqrt`, no `Real.log`, no division, no `sInf`, no `ℕ`
  subtraction, no `deriv` of non-differentiable maps (test functions are smooth), no Bochner
  integrals of non-integrable functions in the statements (the `L²` clauses make them
  integrable).
* No decimals or fractions appear in this module doc.
-/

end

end ReaderC
