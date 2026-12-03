import Mathlib

/-!
Blind reading B of the endpoint gradient bound for the centered disk maximal operator.
The maximal function is valued in the extended nonnegative reals; Sobolev notions use weak derivatives
against smooth compactly supported test functions; smoothness is `ContDiff ℝ ∞`.
See the comment block at the end of the file for every ambiguity and choice.
-/

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace ReaderB

/-- The plane with the Euclidean norm. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- `Mf(x) = sup_{r>0} (π r²)⁻¹ ∫_{B(x,r)} |f|`, valued in `[0,∞]`; `B(x,r)` is the open ball. -/
noncomputable def maxFn (f : E2 → ℝ) (x : E2) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r},
    ENNReal.ofReal (1 / (Real.pi * r.1 ^ 2)) * ∫⁻ y in Metric.ball x r.1, ‖f y‖ₑ

/-- test function: `C_c^∞` real-valued (`ContDiff ℝ ∞`, not `⊤`). -/
def IsTest (φ : E2 → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- `∂_i φ (x)` for a smooth `φ`. -/
noncomputable def partialD (φ : E2 → ℝ) (i : Fin 2) (x : E2) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))

/-- `h` is the weak `i`-th derivative of `f`: `∫ f ∂_iφ = - ∫ h φ` for every test function `φ`.
(Used only with `f`, `h` locally integrable, so the integrals are genuine.) -/
def IsWeakDeriv (f : E2 → ℝ) (i : Fin 2) (h : E2 → ℝ) : Prop :=
  ∀ φ : E2 → ℝ, IsTest φ → ∫ x, f x * partialD φ i x = - ∫ x, h x * φ x

/-- `g = (g 0, g 1)` is a weak gradient of `f`. -/
def IsWeakGrad (f : E2 → ℝ) (g : Fin 2 → E2 → ℝ) : Prop := ∀ i, IsWeakDeriv f i (g i)

/-- Euclidean length of a vector field, in `[0,∞]`. -/
noncomputable def gradNorm (g : Fin 2 → E2 → ℝ) (x : E2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (∑ i, (g i x) ^ 2))

/-- `f ∈ W^{1,1}(ℝ²)`: `f` and a weak gradient integrable. -/
def W11 (f : E2 → ℝ) : Prop :=
  Integrable f ∧ ∃ g : Fin 2 → E2 → ℝ, (∀ i, Integrable (g i)) ∧ IsWeakGrad f g

/-- `u ∈ W^{1,1}_loc(ℝ²)`: `u` and a weak gradient locally integrable. -/
def W11loc (u : E2 → ℝ) : Prop :=
  LocallyIntegrable u ∧ ∃ g : Fin 2 → E2 → ℝ, (∀ i, LocallyIntegrable (g i)) ∧ IsWeakGrad u g

/-- Theorem thm:main for the constant `C`.  `Mf` is extended-valued; `u` is its real representative
(`Mf = ofReal u` almost everywhere, in particular `Mf < ∞` a.e.). -/
def ThmMain (C : ℝ≥0) : Prop :=
  ∀ f : E2 → ℝ, W11 f →
    (∀ K : Set E2, IsCompact K → ∫⁻ x in K, maxFn f x < ⊤) ∧
    ∃ u : E2 → ℝ, (∀ᵐ x, maxFn f x = ENNReal.ofReal (u x)) ∧ W11loc u ∧
      (∃ h : Fin 2 → E2 → ℝ, (∀ i, Integrable (h i)) ∧ IsWeakGrad u h) ∧
      ∀ h : Fin 2 → E2 → ℝ, (∀ i, LocallyIntegrable (h i)) → IsWeakGrad u h →
        ∀ g : Fin 2 → E2 → ℝ, (∀ i, Integrable (g i)) → IsWeakGrad f g →
          ∫⁻ x, gradNorm h x ≤ (C : ℝ≥0∞) * ∫⁻ x, gradNorm g x

/-- Theorem thm:main. -/
theorem readingMain : ∃ C : ℝ≥0, ThmMain C := sorry

/-- Abstract: the same statement (endpoint bound, `Mf ∈ W^{1,1}_loc`, globally integrable weak gradient). -/
theorem readingAbstract : ∃ C : ℝ≥0, ThmMain C := sorry

/-- "The maximal function itself need not be globally integrable, even for a nonzero nonnegative
smooth function of compact support." -/
theorem readingNotGloballyIntegrable :
    ∃ f : E2 → ℝ, IsTest f ∧ (∀ x, 0 ≤ f x) ∧ f ≠ 0 ∧ ∫⁻ x, maxFn f x = ⊤ := sorry

/-- averages `A_t g(x) = (π t²)⁻¹ ∫_{B(x,t)} g`. -/
noncomputable def avg (t : ℝ) (g : E2 → ℝ) (x : E2) : ℝ :=
  1 / (Real.pi * t ^ 2) * ∫ y in Metric.ball x t, g y

/-- `S_{a,b} g (x) = sup_{a ≤ t ≤ b} A_t g(x)` (a real supremum over a nonempty bounded family
for `0 < a ≤ b` and `g` bounded; no junk in the stated range). -/
noncomputable def bandSup (a b : ℝ) (g : E2 → ℝ) (x : E2) : ℝ :=
  ⨆ t : Set.Icc a b, avg t.1 g x

/-- Euclidean length of the classical gradient of a smooth function. -/
noncomputable def smoothGradNorm (g : E2 → ℝ) (x : E2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (∑ i, (partialD g i x) ^ 2))

/-- the envelope `S_{a,b} g` is compactly supported and Lipschitz (stated before the proposition). -/
theorem readingBandLipschitz (g : E2 → ℝ) (hg : IsTest g) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    HasCompactSupport (bandSup a b g) ∧ ∃ L : ℝ≥0, LipschitzWith L (bandSup a b g) := sorry

/-- Proposition prop:finite-band: one absolute constant; `b / a` a power of two (`2^n`, `n ≥ 0`). -/
theorem readingFiniteBand :
    ∃ C : ℝ≥0, ∀ g : E2 → ℝ, IsTest g → ∀ a b : ℝ, 0 < a → a ≤ b →
      (∃ n : ℕ, b = 2 ^ n * a) →
      (∃ h : Fin 2 → E2 → ℝ, (∀ i, LocallyIntegrable (h i)) ∧ IsWeakGrad (bandSup a b g) h) ∧
      ∀ h : Fin 2 → E2 → ℝ, (∀ i, LocallyIntegrable (h i)) → IsWeakGrad (bandSup a b g) h →
        ∫⁻ x, gradNorm h x ≤ (C : ℝ≥0∞) * ∫⁻ x, smoothGradNorm g x := sorry

/-- total variation of `f` on an open set `U`: `sup { ∫ f div φ : φ ∈ C_c^∞(U; ℝ²), |φ| ≤ 1 }`
(each value is the real number `∫ f div φ`, for locally integrable `f`; the supremum is taken in `[0,∞]`,
`ofReal` truncating nothing since `-φ` is also admissible). -/
noncomputable def variation (U : Set E2) (f : E2 → ℝ) : ℝ≥0∞ :=
  ⨆ φ : {φ : Fin 2 → E2 → ℝ // (∀ i, IsTest (φ i)) ∧ (∀ i, tsupport (φ i) ⊆ U) ∧
        ∀ x, ∑ i, (φ i x) ^ 2 ≤ 1},
    ENNReal.ofReal (∫ x, f x * ∑ i, partialD (φ.1 i) i x)

/-- `BV(ℝ²)`: integrable with finite total variation of the distributional derivative. -/
def BVfun (f : E2 → ℝ) : Prop := Integrable f ∧ variation Set.univ f < ⊤

/-- `BV_loc(ℝ²)`: locally integrable with finite variation on every ball. -/
def BVloc (u : E2 → ℝ) : Prop :=
  LocallyIntegrable u ∧ ∀ R : ℝ, variation (Metric.ball 0 R) u < ⊤

/-- perimeter `P(F) = |D 1_F|(ℝ²)`. -/
noncomputable def perimeter (F : Set E2) : ℝ≥0∞ := variation Set.univ (F.indicator (fun _ => (1 : ℝ)))

/-- the superlevel set `{M 1_E > t}`. -/
def superlevel (E : Set E2) (t : ℝ) : Set E2 :=
  {x | ENNReal.ofReal t < maxFn (E.indicator (fun _ => (1 : ℝ))) x}

/-- Corollary cor:bv-input, with the constant `C` of Theorem thm:main. -/
def CorBV (C : ℝ≥0) : Prop :=
  (∀ f : E2 → ℝ, BVfun f →
    (∫⁻ x, (maxFn f x) ^ 2 < ⊤) ∧
    ∃ u : E2 → ℝ, (∀ᵐ x, maxFn f x = ENNReal.ofReal (u x)) ∧ BVloc u ∧
      variation Set.univ u ≤ (C : ℝ≥0∞) * variation Set.univ f) ∧
  (∀ E : Set E2, MeasurableSet E → volume E < ⊤ → perimeter E < ⊤ →
    (∫⁻ t in Set.Ioo (0 : ℝ) 1, perimeter (superlevel E t)) ≤ (C : ℝ≥0∞) * perimeter E ∧
    (∀ t : ℝ, 0 < t → volume (superlevel E t) < ⊤) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), perimeter (superlevel E t) < ⊤))

theorem readingBVInput : ∀ C : ℝ≥0, ThmMain C → CorBV C := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES (blind reader B).

Space and measure.  ℝ² is `EuclideanSpace ℝ (Fin 2)` (Euclidean norm, its `volume` is Lebesgue measure).  B(x,r) is
`Metric.ball x r`, the OPEN Euclidean disk, every r > 0 (the subtype `{r // 0 < r}`).

Mf.  The supremum may be +∞, so Mf is `ℝ≥0∞`-valued: `⨆ r, ofReal (1/(π r²)) * ∫⁻_{B(x,r)} ‖f‖ₑ`.  The lintegral of the
enorm is |f| integrated in [0,∞], no Bochner junk when f is not integrable on a ball; the factor 1/(π r²) has r > 0 so no x/0
issue.  Mf is evaluated pointwise at every x (not a.e.-class).  The main theorem says "Mf is locally integrable": I state it as
`∫⁻_K Mf < ⊤` for every compact K (this is the extended-valued meaning, and implies Mf < ∞ a.e.), and then "Mf ∈ W^{1,1}_loc" is
about a real-valued function `u` with `Mf = ofReal u` almost everywhere.  Ambiguity: the text treats Mf as a real function and a Sobolev
class (defined up to null sets), so passing to a real representative u a.e. equal to Mf is what is meant.  Nonnegativity: u ≥ 0 a.e.
follows from the representation.  The alternative `(Mf x).toReal` would be a junk value (0) at points where Mf = ⊤, a null set.

Sobolev spaces.  Smooth is `ContDiff ℝ ∞` (with `open scoped ContDiff`), compact support `HasCompactSupport`; `IsTest` is C_c^∞ (real-valued).
Weak derivative via integration against test functions: `∫ f ∂_iφ = -∫ h φ`, with `∂_iφ = fderiv ℝ φ x e_i`, which is genuine since φ is smooth.
Sign convention as in the standard definition.  `IsWeakDeriv` as a bare predicate does not require f or h to be locally integrable (the Bochner
integral would then be 0): I never use it without local integrability: W11 requires Integrable f and Integrable (g i); W11loc requires
LocallyIntegrable u and LocallyIntegrable (g i); in ThmMain and the proposition the `h`, `g` are explicitly (locally) integrable.
W^{1,1}(ℝ²) is the inhomogeneous space (f and the weak gradient integrable); `f` real-valued, no radiality or compact-support condition.
|∇g| is the Euclidean norm of the weak gradient, `gradNorm`, in [0,∞] via ofReal ∘ sqrt of a sum of squares (argument nonnegative: no sqrt junk).
The weak gradient is unique a.e., so "∫|∇Mf| ≤ C ∫|∇f|" is stated for ALL weak gradients h of u (locally integrable components) and ALL integrable
weak gradients g of f, and the existence of a globally integrable weak gradient h of u is separate (the "In particular, derivatives are represented by globally
integrable functions" sentence).  W^{1,1}_loc membership of u includes existence of a locally integrable weak gradient (implied by the global one).
Integrals ∫ |∇ ·| are in ℝ≥0∞ (lintegral), so the inequality has no junk when a side is infinite; C : ℝ≥0, "absolute constant C < ∞" is the
∃ C before ∀ f.  The statement ∃ C, ThmMain C: C is independent of f (quantifier order).

Abstract.  The abstract's sentences are the same claims as Theorem thm:main (bound, W^{1,1}_loc, globally integrable gradient), so `readingAbstract`
is the same proposition as `readingMain`; the planar centered-disk case of the Hajłasz–Onninen question (a citation to a question) is not formalised.

Remark about global integrability of Mf: `readingNotGloballyIntegrable` formalised as "there exists f" (as "need not be ... even for"): ∃ nonneg nonzero test function
with ∫⁻ Mf = ⊤ (it is true for every such f).  The "optimal constant not determined" is not formalised.

A_t, S_{a,b}.  `avg t g x` is the real average with the Bochner integral over the ball of a C_c^∞ function (integrable, no junk).  `bandSup a b g x`
is a real `⨆ t : Icc a b`; it is nonempty (a ≤ b) and bounded above (|A_t g| ≤ sup |g|) in the stated range 0 < a ≤ b, g ∈ C_c^∞, so this is the true supremum
(for a general g or a > b the real iSup would be junk; the theorems carry the hypotheses).  The statement "compactly supported and Lipschitz" is readingBandLipschitz
(Lipschitz means `LipschitzWith L` for some L : ℝ≥0, with respect to the Euclidean distance).
Proposition prop:finite-band: "0 < a ≤ b with b/a a power of two, including one" is `b = 2^n * a`, `n : ℕ` (n = 0 is b = a).  ∇S_{a,b}g is the weak gradient (S is Lipschitz, so it exists; I
state that existence as the first conjunct) and the right side is the integral of the Euclidean norm of the classical gradient of g (`smoothGradNorm`, via `fderiv` of a smooth, so differentiable,
function).  "C independent of a, b and the number of dyadic scales": ∃ C before ∀ g a b n.
For this reading the Lipschitz conclusion (weak gradient exists a.e.) is only locally integrable (not part of the printed claim except through the integral).

Corollary cor:bv-input.  BV(ℝ²): integrable functions whose distributional derivatives have finite total variation: `Integrable f` and
`variation univ f < ⊤`, where the variation is the standard dual definition sup{∫ f div φ : φ ∈ C_c^∞(U;ℝ²), |φ| ≤ 1} (Euclidean |φ|), in [0,∞] (ofReal of a real number that may be negative for a given φ, but the supremum is unaffected:
φ = 0 gives 0 and -φ is admissible).  Equivalent to the Radon-measure definition by Riesz; this is an interpretation (the text only says "total variation").  `variation` is a bare
formula and for non-locally-integrable f would contain Bochner junk; used only with locally integrable functions (BVfun, BVloc include local integrability, and indicator
functions of finite-measure sets are integrable).  BV_loc: locally integrable and finite variation on every open ball (equivalent to every bounded open set); "Mf ∈ L² ∩ BV_loc" again about a real representative u of Mf, and "Mf ∈ L²" is `∫⁻ Mf² < ⊤` (extended-valued).
|D(Mf)|(ℝ²) ≤ C|Df|(ℝ²) is `variation univ u ≤ C * variation univ f`.  "with the constant from Thm main" is `∀ C, ThmMain C → CorBV C`.
Perimeter P(F) = variation univ of the real indicator of F.  The integral `∫_0^1 P({M1_E > t}) dt` is the lintegral over `Ioo 0 1` (a.e. same as [0,1]) of t ↦ P(superlevel); Lean's
`lintegral` of a possibly nonmeasurable integrand is a lower integral: the measurability of t ↦ P is not asserted (the text does not address it; I note it may be needed).  Superlevel sets are `{x | ofReal t < Mf x}` for t real (strict inequality "M1_E > t");
for t > 0 they have finite measure ("for every t > 0") and finite perimeter for a.e. t > 0 (a.e. w.r.t. Lebesgue measure on (0,∞)).  E is measurable with |E| < ∞, P(E) < ∞ as printed.
Then 1_E ∈ BV is not claimed in the text but is part of why the first part applies; I did not add it.
No `Nat.card`, `ncard`, `tsum`, `deriv` of non-differentiable maps, or `ContDiff ℝ ⊤` is used.
-/
