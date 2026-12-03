import Mathlib

/-!
# Reader A: nonuniqueness for bounded measurable scalar conductivities in three dimensions (O125)

Blind reading of the abstract, the introduction, Theorem 1.1 and Corollary 1.2 of
"Nonuniqueness for Bounded Measurable Scalar Conductivities in Three Dimensions".

Mathlib has no Sobolev or trace spaces. The space `H¹(Ω)` is described by pairs `(u, G)` of a
square-integrable function and a square-integrable vector field which is its weak gradient;
`H¹₀(Ω)` is the closure of the smooth compactly supported functions in the `H¹` norm, expressed
with approximating sequences. Equality of the Dirichlet-to-Neumann operators is stated without
trace spaces, through weak solutions whose difference lies in `H¹₀(Ω)` (same trace) and energy
pairings with every `H¹` test function (every extension of every boundary datum).
-/

namespace ReaderA

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ## Domains -/

/-- `Ω` is a Lipschitz domain: an open set such that near each boundary point `p`, inside some
ball `B(p, r)`, `Ω` is the region below the graph of a Lipschitz function over the hyperplane
orthogonal to a unit vector `ν`. The function `g` is defined on all of `ℝⁿ` but is constant in
the direction `ν`, so it is a Lipschitz function of the orthogonal coordinates. -/
def IsLipschitzDomain (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ ∀ p ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧ ∃ ν : E n, ‖ν‖ = 1 ∧
    ∃ g : E n → ℝ, ∃ K : NNReal, LipschitzWith K g ∧ (∀ x : E n, ∀ t : ℝ, g (x + t • ν) = g x) ∧
      Ω ∩ Metric.ball p r = {x | x ∈ Metric.ball p r ∧ inner ℝ x ν < g x}

/-- A bounded connected Lipschitz domain. -/
def IsBCLDomain (Ω : Set (E n)) : Prop :=
  Bornology.IsBounded Ω ∧ IsConnected Ω ∧ IsLipschitzDomain Ω

/-! ## Sobolev functions without Sobolev spaces -/

/-- Smooth compactly supported functions with support in `Ω`. -/
def IsTestFn (Ω : Set (E n)) (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `G` is a weak gradient of `u` on `Ω`: `∫_Ω u ∂_v φ = - ∫_Ω (G · v) φ` for every test
function `φ` and every direction `v`. -/
def IsWeakGrad (Ω : Set (E n)) (u : E n → ℝ) (G : E n → E n) : Prop :=
  ∀ φ : E n → ℝ, IsTestFn Ω φ → ∀ v : E n,
    ∫ x in Ω, u x * fderiv ℝ φ x v = -∫ x in Ω, inner ℝ (G x) v * φ x

/-- `(u, G)` represents an element of `H¹(Ω)`: `u ∈ L²(Ω)`, `G ∈ L²(Ω; ℝⁿ)`, `G = ∇u` weakly. -/
def IsH1 (Ω : Set (E n)) (u : E n → ℝ) (G : E n → E n) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp G 2 (volume.restrict Ω) ∧ IsWeakGrad Ω u G

/-- `(u, G)` represents an element of `H¹₀(Ω)`: it is in `H¹(Ω)` and is an `H¹`-limit of test
functions. -/
def IsH10 (Ω : Set (E n)) (u : E n → ℝ) (G : E n → E n) : Prop :=
  IsH1 Ω u G ∧ ∃ φ : ℕ → E n → ℝ, (∀ k, IsTestFn Ω (φ k)) ∧
    Tendsto (fun k => eLpNorm (φ k - u) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (gradient (φ k) - G) 2 (volume.restrict Ω)) atTop (𝓝 0)

/-! ## Conductivities and the Dirichlet-to-Neumann operator -/

/-- `γ ∈ L^∞(Ω; ℝ)` with `c ≤ γ ≤ C` almost everywhere on `Ω`. -/
def IsConductivity (Ω : Set (E n)) (c C : ℝ) (γ : E n → ℝ) : Prop :=
  AEStronglyMeasurable γ (volume.restrict Ω) ∧
    ∀ᵐ x ∂(volume.restrict Ω), c ≤ γ x ∧ γ x ≤ C

/-- The energy pairing `∫_Ω γ G · H dx`. -/
noncomputable def energy (Ω : Set (E n)) (γ : E n → ℝ) (G H : E n → E n) : ℝ :=
  ∫ x in Ω, γ x * inner ℝ (G x) (H x)

/-- `u` (with weak gradient `G`) is a weak solution of `div(γ ∇u) = 0` in `Ω`:
`u ∈ H¹(Ω)` and `∫_Ω γ ∇u · ∇φ = 0` for every `φ ∈ H¹₀(Ω)`. -/
def IsWeakSolution (Ω : Set (E n)) (γ : E n → ℝ) (u : E n → ℝ) (G : E n → E n) : Prop :=
  IsH1 Ω u G ∧ ∀ φ : E n → ℝ, ∀ Gφ : E n → E n, IsH10 Ω φ Gφ → energy Ω γ G Gφ = 0

/-- `Λ_{γ₀} = Λ_{γ₁}` as operators `H^{1/2}(∂Ω) → H^{-1/2}(∂Ω)`, stated without trace spaces:
whenever `u₀` solves the `γ₀` problem and `u₁` solves the `γ₁` problem with the same boundary
values (`u₀ - u₁ ∈ H¹₀(Ω)`), then for every `v ∈ H¹(Ω)` (every extension of every boundary
datum `g`) `∫_Ω γ₀ ∇u₀ · ∇v = ∫_Ω γ₁ ∇u₁ · ∇v`. -/
def SameDtoN (Ω : Set (E n)) (γ₀ γ₁ : E n → ℝ) : Prop :=
  ∀ u₀ : E n → ℝ, ∀ G₀ : E n → E n, ∀ u₁ : E n → ℝ, ∀ G₁ : E n → E n,
    IsWeakSolution Ω γ₀ u₀ G₀ → IsWeakSolution Ω γ₁ u₁ G₁ → IsH10 Ω (u₀ - u₁) (G₀ - G₁) →
      ∀ v : E n → ℝ, ∀ Gv : E n → E n, IsH1 Ω v Gv → energy Ω γ₀ G₀ Gv = energy Ω γ₁ G₁ Gv

/-! ## Theorem 1.1 -/

/-- The ball `B(0, 3) ⊂ ℝ³`. -/
def Ω₃ : Set (E 3) := Metric.ball 0 3

/-- The four items of Theorem 1.1 for given constants `c`, `C`. -/
def MainConclusion (c C : ℝ) : Prop :=
  ∃ γ₀ γ₁ : E 3 → ℝ,
    -- (i) (with `γⱼ ∈ L^∞`): `c ≤ γⱼ ≤ C` almost everywhere
    IsConductivity Ω₃ c C γ₀ ∧ IsConductivity Ω₃ c C γ₁ ∧
    -- (ii) both equal `1` in a neighbourhood of the boundary
    (∃ U : Set (E 3), IsOpen U ∧ frontier Ω₃ ⊆ U ∧ ∀ x ∈ U ∩ Ω₃, γ₀ x = 1 ∧ γ₁ x = 1) ∧
    -- (iii) `|{x : γ₀(x) ≠ γ₁(x)}| > 0`
    0 < volume {x | x ∈ Ω₃ ∧ γ₀ x ≠ γ₁ x} ∧
    -- (iv) `Λ_{γ₀} = Λ_{γ₁}`
    SameDtoN Ω₃ γ₀ γ₁

/-- Theorem 1.1. -/
theorem reading_thm_1_1 : ∃ c C : ℝ, 0 < c ∧ c < C ∧ MainConclusion c C := sorry

/-! ## The negated uniqueness assertion -/

/-- The scalar Calderón uniqueness assertion in `ℝⁿ` at bounded measurable regularity: on every
bounded connected Lipschitz domain, two conductivities with `0 < c ≤ γⱼ ≤ C` a.e. and the same
Dirichlet-to-Neumann operator agree almost everywhere. -/
def CalderonUniqueness (n : ℕ) : Prop :=
  ∀ Ω : Set (E n), IsBCLDomain Ω → ∀ c C : ℝ, 0 < c → c ≤ C →
    ∀ γ₀ γ₁ : E n → ℝ, IsConductivity Ω c C γ₀ → IsConductivity Ω c C γ₁ →
      SameDtoN Ω γ₀ γ₁ → volume {x | x ∈ Ω ∧ γ₀ x ≠ γ₁ x} = 0

/-- "The assertion quantified over every `n ≥ 3` is false." -/
theorem reading_not_forall_n : ¬ ∀ n : ℕ, 3 ≤ n → CalderonUniqueness n := sorry

/-- "Already in dimension three" (the preceding sentence of the paper). -/
theorem reading_not_dim_three : ¬ CalderonUniqueness 3 := sorry

/-! ## Corollary 1.2 -/

/-- The conclusion of Corollary 1.2 for constants `c`, `C`: for every bounded connected
Lipschitz domain `Ω ⊂ ℝ³` and pairwise disjoint balls `B(aᵢ, rᵢ)`, `1 ≤ i ≤ m`, `m ≥ 1`, with
closures inside `Ω`, there are conductivities `γ_ε`, `ε ∈ {0,1}^m`, with `c ≤ γ_ε ≤ C` a.e.,
`γ_ε = 1` on `Ω \ ⋃ Bᵢ`, all with the same Dirichlet-to-Neumann operator, distinct ones
differing on a set of positive measure (hence pairwise distinct). -/
def LocalizedConclusion (c C : ℝ) : Prop :=
  ∀ Ω : Set (E 3), IsBCLDomain Ω →
    ∀ m : ℕ, 1 ≤ m → ∀ a : Fin m → E 3, ∀ r : Fin m → ℝ, (∀ i, 0 < r i) →
      Pairwise (fun i j => Disjoint (Metric.ball (a i) (r i)) (Metric.ball (a j) (r j))) →
      (∀ i, IsCompact (closure (Metric.ball (a i) (r i))) ∧
        closure (Metric.ball (a i) (r i)) ⊆ Ω) →
      ∃ γ : (Fin m → Fin 2) → E 3 → ℝ,
        (∀ ε, IsConductivity Ω c C (γ ε)) ∧
        (∀ ε, ∀ x ∈ Ω \ ⋃ i, Metric.ball (a i) (r i), γ ε x = 1) ∧
        (∀ ε ε', SameDtoN Ω (γ ε) (γ ε')) ∧
        (∀ ε ε', ε ≠ ε' → 0 < volume {x | x ∈ Ω ∧ γ ε x ≠ γ ε' x})

/-- Corollary 1.2, with `c`, `C` the constants of Theorem 1.1 (both conclusions hold for the
same constants). -/
theorem reading_cor_1_2 :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ MainConclusion c C ∧ LocalizedConclusion c C := sorry

end ReaderA

/-
Ambiguities and choices (Reader A).

1. Ambient space and measure. `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with its Lebesgue measure
   `volume`; `B(0, 3)` is `Metric.ball 0 3` (Euclidean norm); `|S|` is `volume S`, an
   extended nonnegative real, only compared with `0` (no ⊤ junk).

2. Conductivities. "`γ ∈ L^∞(Ω; ℝ)` with `c ≤ γ ≤ C` a.e." is `IsConductivity`: an
   a.e.-strongly-measurable function with the bounds a.e. on `Ω` (essential boundedness follows).
   Conductivities are functions, not `Lp` classes, so no a.e.-equality is hidden; the claims
   "equal 1 near the boundary" and "equal 1 off the balls" are stated pointwise on `Ω`, which is
   legitimate for an existential claim (a representative may be chosen; changing `γ` on a null set
   changes neither the bounds, nor the measure of `{γ₀ ≠ γ₁}`, nor the energy integrals). Values
   of `γ` outside `Ω` are irrelevant (all integrals and measures are over `Ω`).

3. `H¹`, `H¹₀` without Sobolev spaces. `IsH1 Ω u G`: `u ∈ L²(Ω)`, `G ∈ L²(Ω; ℝⁿ)`, and `G` is
   the weak gradient of `u` (integration by parts against all smooth compactly supported `φ`
   with support in `Ω`, in every direction `v`). `IsH10`: additionally the `H¹` limit of test
   functions, using `eLpNorm` (an extended real, so convergence to `0` is meaningful and
   no Bochner-integral junk enters). Smooth means `ContDiff ℝ ∞` (`∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`,
   not analytic). `fderiv` and `gradient` are applied only to smooth functions.

4. Weak Dirichlet problem. `IsWeakSolution Ω γ u G`: `u ∈ H¹` and `∫_Ω γ ∇u · ∇φ = 0` for all
   `φ ∈ H¹₀(Ω)`, literally as in the paper (test space `H¹₀`, not only smooth functions).

5. Equality of Dirichlet-to-Neumann operators (`SameDtoN`). The paper defines
   `⟨Λ_γ f, g⟩ = ∫ γ ∇u_f · ∇v` with `Tr v = g`, `u_f` the unique solution of trace `f`. Without
   trace spaces, "same trace" is replaced by "difference in `H¹₀(Ω)`", and "`v` with `Tr v = g`
   for some `g`" by "`v ∈ H¹(Ω)`". Equivalence with the paper's `Λ_{γ₀} = Λ_{γ₁}` uses standard
   facts for bounded Lipschitz domains: the trace map `H¹(Ω) → H^{1/2}(∂Ω)` is onto with kernel
   `H¹₀(Ω)`, and the weak Dirichlet problem is uniquely solvable for every boundary datum
   (Lax–Milgram, using `c > 0`). Given these: if the operators agree, take `u₀`, `u₁` as in the
   hypothesis, `f` their common trace, `g = Tr v`; then `u₀ = u_f^{γ₀}`, `u₁ = u_f^{γ₁}` and the
   two pairings are `⟨Λ_{γ₀} f, g⟩ = ⟨Λ_{γ₁} f, g⟩`. Conversely, for `f`, `g` pick the two
   solutions of trace `f` and any `v` of trace `g`. What is lost: the bilinear form is identified
   with the operator, which is legitimate since an element of `H^{-1/2}` is determined by its
   pairings with all of `H^{1/2}`; boundedness of `Λ_γ` is a known property, not part of the
   claim. Since solutions exist for every datum, the hypotheses of `SameDtoN` are satisfiable,
   so it is not vacuous. The definition does not require `Ω` to be Lipschitz; it is applied to
   the ball and to Lipschitz domains only.

6. Integrability of the integrals. In `energy` the integrand `γ ∇u · ∇v` is integrable on `Ω`
   whenever `γ` is essentially bounded and both gradients are in `L²(Ω)`, which is the case in
   every use (all hypotheses include `IsConductivity` and `IsH1`/`IsH10`), so the Bochner integral
   never takes its junk value `0` there. In `IsWeakGrad` the integrands are products of an
   `L²(Ω)` function with a bounded compactly supported function, integrable on bounded `Ω`; for
   unbounded `Ω` the compact support still gives integrability since `L²` is locally `L¹`.

7. "Equal 1 in a neighbourhood of the boundary": there is an open `U ⊇ ∂B(0,3)` with
   `γⱼ = 1` on `U ∩ B(0,3)`.

8. Lipschitz domain. Open, and locally (in a ball around each boundary point) the region
   strictly below the graph of a Lipschitz function over the hyperplane orthogonal to a unit
   vector `ν` (Lipschitz graph in rotated coordinates). The function `g` is encoded as a
   Lipschitz function on `ℝⁿ` invariant under translation along `ν`, which is the same as a
   Lipschitz function on `ν^⊥`. Using a ball rather than a cylinder as the local neighbourhood
   is an equivalent convention. "Bounded connected" uses `Bornology.IsBounded` and
   `IsConnected` (which includes nonemptiness).

9. "The assertion quantified over every `n ≥ 3` is false." The assertion is read as Calderón
   uniqueness at bounded measurable regularity: for every bounded connected Lipschitz `Ω ⊂ ℝⁿ`,
   all `0 < c ≤ C`, all `γ₀`, `γ₁` with `c ≤ γⱼ ≤ C` a.e. and `Λ_{γ₀} = Λ_{γ₁}`, `γ₀ = γ₁` a.e.
   on `Ω`. The sentence is `¬ ∀ n ≥ 3, CalderonUniqueness n`. The stronger preceding sentence
   ("already in dimension three") is also stated as `¬ CalderonUniqueness 3`. Deducing either from
   Theorem 1.1 needs `B(0, 3)` to be a bounded connected Lipschitz domain, which is true but
   not part of the claims.

10. Corollary 1.2. "Let `c, C` be the constants in Theorem 1.1": the constants are existential
    in the theorem, so the corollary is stated as "there are `0 < c < C` for which both the
    theorem's conclusion and the localized conclusion hold". The balls are open Euclidean balls
    with positive radius; `Bᵢ ⋐ Ω` is "closure compact and contained in `Ω`" (closures of balls
    in `ℝ³` are compact anyway). The index set `{0,1}^m` is `Fin m → Fin 2` (so there are `2^m`
    indices). "Pairwise distinct" follows from "distinct ones differ on a set of positive
    measure", stated as a separate conjunct over pairs `ε ≠ ε'`. "Same D-to-N operators" is
    `SameDtoN` for every pair. "`γ_ε = 1` on `Ω \ ⋃ Bᵢ`" is pointwise (see item 2). "Lipschitz
    domain" is `IsLipschitzDomain` (item 8).

Junk-value audit: no ℕ subtraction, no division, no `sSup`/`sInf`, no logarithms or real powers,
no cardinalities; `fderiv`/`gradient` only of smooth functions; Bochner integrals only of
integrable functions in every use (item 6); measures and `eLpNorm` are extended reals compared
only with `0`; conductivities are functions, not `Lp` classes.
-/
