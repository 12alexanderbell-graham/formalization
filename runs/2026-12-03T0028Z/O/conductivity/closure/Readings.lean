import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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
end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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
end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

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
end WrapC

