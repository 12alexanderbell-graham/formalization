import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Blind reading (reader A) of O146: endpoint gradient bound for the centered disk maximal operator

The plane is `EuclideanSpace ℝ (Fin 2)` with Lebesgue measure `volume` and the Euclidean
metric, so `Metric.ball x r` is the open Euclidean disk and `‖v‖` is the Euclidean norm.

* `maxFn f x` is the centered disk maximal function, valued in `ENNReal` (it may be infinite).
* Weak derivatives are defined by integration against `C_c^∞` test functions
  (`ContDiff ℝ ∞`, with `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)` from `open scoped ContDiff`, i.e. smooth,
  not analytic).
* `W^{1,1}`, `W^{1,1}_loc`, `BV`, `BV_loc`, the total variation and the perimeter are
  defined from these.
* Theorem `thm:main`, the averages `A_t`, the envelope `S_{a,b}`, Proposition
  `prop:finite-band`, Corollary `cor:bv-input` and the abstract are stated.
-/

namespace ReaderA

open MeasureTheory
open scoped ContDiff

/-- The plane `ℝ^2` with the Euclidean norm. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- `Mf(x) = sup_{r > 0} (π r^2)⁻¹ ∫_{B(x,r)} |f(y)| dy`, computed in `[0, ∞]`. -/
noncomputable def maxFn (f : R2 → ℝ) (x : R2) : ENNReal :=
  ⨆ (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal (1 / (Real.pi * r ^ 2)) * ∫⁻ y in Metric.ball x r, ENNReal.ofReal |f y|

/-- `G` is a weak gradient of `u`: `u` and `G` are locally integrable and
`∫ u ∂_i φ = - ∫ G_i φ` for every `φ ∈ C_c^∞(ℝ^2)` and `i = 1, 2`. -/
def IsWeakGradient (u : R2 → ℝ) (G : R2 → R2) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable G volume ∧
    ∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin 2,
      ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x, G x i * φ x

/-- `W^{1,1}(ℝ^2)`: `f` and its weak first derivatives are (globally) integrable. -/
def MemW11 (f : R2 → ℝ) : Prop :=
  Integrable f volume ∧ ∃ G : R2 → R2, IsWeakGradient f G ∧ Integrable G volume

/-- `W^{1,1}_loc(ℝ^2)`: `f` and its weak first derivatives are locally integrable. -/
def MemW11loc (f : R2 → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ ∃ G : R2 → R2, IsWeakGradient f G

/-- The real-valued version of `Mf`. It is only used together with `Mf < ⊤` almost
everywhere, so changing values on a null set does not matter. -/
noncomputable def maxFnReal (f : R2 → ℝ) (x : R2) : ℝ := (maxFn f x).toReal

/-- Theorem `thm:main`. -/
theorem reading_diskmax_thm_main :
    ∃ C : NNReal, ∀ f : R2 → ℝ, MemW11 f →
      -- `Mf` is locally integrable (finite a.e., and locally integrable as a real function)
      ((∀ᵐ x, maxFn f x < ⊤) ∧ LocallyIntegrable (maxFnReal f) volume) ∧
      -- `Mf ∈ W^{1,1}_loc`
      MemW11loc (maxFnReal f) ∧
      -- `∫ |∇ Mf| ≤ C ∫ |∇ f|`
      (∀ Gf GM : R2 → R2, IsWeakGradient f Gf → IsWeakGradient (maxFnReal f) GM →
        ∫⁻ x, ‖GM x‖ₑ ≤ (C : ENNReal) * ∫⁻ x, ‖Gf x‖ₑ) ∧
      -- the distributional derivatives are represented by globally integrable functions
      (∃ GM : R2 → R2, IsWeakGradient (maxFnReal f) GM ∧ Integrable GM volume) := sorry

/-- `A_t g(x) = (π t^2)⁻¹ ∫_{B(x,t)} g(y) dy` (signed). -/
noncomputable def avg (t : ℝ) (g : R2 → ℝ) (x : R2) : ℝ :=
  1 / (Real.pi * t ^ 2) * ∫ y in Metric.ball x t, g y

/-- `S_{a,b} g(x) = sup_{a ≤ t ≤ b} A_t g(x)`, a supremum over the subtype `[a, b]`. -/
noncomputable def envelope (a b : ℝ) (g : R2 → ℝ) (x : R2) : ℝ :=
  ⨆ t : Set.Icc a b, avg t g x

/-- The sentence before Proposition `prop:finite-band`: for `0 < a ≤ b < ∞` and real
`g ∈ C_c^∞`, the envelope is compactly supported and Lipschitz (in particular the supremum
is over a nonempty set bounded above, so the real `iSup` is not junk). -/
theorem reading_diskmax_envelope_regular (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∀ x, BddAbove (Set.range fun t : Set.Icc a b => avg t g x)) ∧
      HasCompactSupport (envelope a b g) ∧ ∃ K : NNReal, LipschitzWith K (envelope a b g) :=
  sorry

/-- Proposition `prop:finite-band`. `|∇ g|` is the Euclidean norm of the classical gradient;
`|∇ S_{a,b} g|` is the Euclidean norm of a weak gradient (any one; they agree a.e.). -/
theorem reading_diskmax_prop_finite_band :
    ∃ C : NNReal, ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ a b : ℝ, 0 < a → a ≤ b → (∃ n : ℕ, b / a = 2 ^ n) →
        ∀ G : R2 → R2, IsWeakGradient (envelope a b g) G →
          ∫⁻ x, ‖G x‖ₑ ≤ (C : ENNReal) * ∫⁻ x, ‖gradient g x‖ₑ := sorry

/-- Divergence of a vector field, `div φ = ∑_i ∂_i φ_i`. -/
noncomputable def divergence (φ : R2 → R2) (x : R2) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ φ x (EuclideanSpace.single i 1) i

/-- Admissible test fields on `U`: smooth, compactly supported in `U`, pointwise `‖φ‖ ≤ 1`. -/
def AdmissibleField (U : Set R2) (φ : R2 → R2) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1

/-- Total variation `|Df|(U) = sup {∫ f div φ : φ admissible on U}`, in `[0, ∞]`. -/
noncomputable def totalVar (U : Set R2) (f : R2 → ℝ) : ENNReal :=
  ⨆ (φ : R2 → R2) (_ : AdmissibleField U φ), ENNReal.ofReal (∫ x, f x * divergence φ x)

/-- `BV(ℝ^2)`: integrable, with distributional derivatives of finite total variation. -/
def MemBV (f : R2 → ℝ) : Prop :=
  Integrable f volume ∧ totalVar Set.univ f < ⊤

/-- `BV_loc(ℝ^2)`: locally integrable, finite total variation on every bounded open set. -/
def MemBVloc (f : R2 → ℝ) : Prop :=
  LocallyIntegrable f volume ∧
    ∀ U : Set R2, IsOpen U → Bornology.IsBounded U → totalVar U f < ⊤

/-- Perimeter `P(F) = |D 1_F|(ℝ^2)`. -/
noncomputable def perimeter (F : Set R2) : ENNReal :=
  totalVar Set.univ (F.indicator fun _ => (1 : ℝ))

/-- The inequality of `thm:main` with a given constant `C`. -/
def MainInequality (C : NNReal) : Prop :=
  ∀ f : R2 → ℝ, MemW11 f → ∀ Gf GM : R2 → R2, IsWeakGradient f Gf →
    IsWeakGradient (maxFnReal f) GM → ∫⁻ x, ‖GM x‖ₑ ≤ (C : ENNReal) * ∫⁻ x, ‖Gf x‖ₑ

/-- Corollary `cor:bv-input`, with "the constant from Theorem `thm:main`" read as: any `C`
for which the inequality of `thm:main` holds. -/
theorem reading_diskmax_cor_bv_input (C : NNReal) (hC : MainInequality C) :
    (∀ f : R2 → ℝ, MemBV f →
      -- `Mf ∈ L^2(ℝ^2)`
      (AEMeasurable (maxFn f) volume ∧ ∫⁻ x, maxFn f x ^ 2 < ⊤) ∧
      -- `Mf ∈ BV_loc(ℝ^2)` (the real version, equal to `Mf` a.e. by the previous line)
      MemBVloc (maxFnReal f) ∧
      -- `|D(Mf)|(ℝ^2) ≤ C |Df|(ℝ^2)`
      totalVar Set.univ (maxFnReal f) ≤ (C : ENNReal) * totalVar Set.univ f) ∧
    (∀ E : Set R2, MeasurableSet E → volume E < ⊤ → perimeter E < ⊤ →
      -- `∫_0^1 P({M 1_E > t}) dt ≤ C P(E)`
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          perimeter {x | ENNReal.ofReal t < maxFn (E.indicator fun _ => (1 : ℝ)) x}) ≤
        (C : ENNReal) * perimeter E ∧
      -- superlevel sets have finite measure for every `t > 0`
      (∀ t : ℝ, 0 < t →
        volume {x | ENNReal.ofReal t < maxFn (E.indicator fun _ => (1 : ℝ)) x} < ⊤) ∧
      -- and finite perimeter for almost every `t > 0`
      (∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        perimeter {x | ENNReal.ofReal t < maxFn (E.indicator fun _ => (1 : ℝ)) x} < ⊤)) :=
  sorry

/-- The abstract: `‖∇ Mf‖_1 ≤ C ‖∇ f‖_1` for every real `f ∈ W^{1,1}(ℝ^2)`; `Mf` belongs to
`W^{1,1}_loc(ℝ^2)` and has a globally integrable weak gradient. -/
theorem reading_diskmax_abstract :
    ∃ C : NNReal, ∀ f : R2 → ℝ, MemW11 f →
      (∀ᵐ x, maxFn f x < ⊤) ∧ MemW11loc (maxFnReal f) ∧
      ∃ GM : R2 → R2, IsWeakGradient (maxFnReal f) GM ∧ Integrable GM volume ∧
        ∀ Gf : R2 → R2, IsWeakGradient f Gf →
          ∫⁻ x, ‖GM x‖ₑ ≤ (C : ENNReal) * ∫⁻ x, ‖Gf x‖ₑ := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A)

1. `ℝ^2` is `EuclideanSpace ℝ (Fin 2)`: `Metric.ball x r = {y : ‖y - x‖ < r}` is the open
   Euclidean disk, `volume` is Lebesgue measure, `‖·‖` on vectors is Euclidean ("Vector norms
   are Euclidean").
2. `Mf` (`maxFn`) is valued in `ENNReal`: `⨆_{r>0} ofReal(1/(π r^2)) * ∫⁻_{B(x,r)} |f|`.
   The supremum may be `+∞`; no real `iSup` junk. `1/(π r^2)` is only used at `r > 0` (the
   `⨆` over `0 < r` in `ENNReal` adds only `0` for other `r`, and `⊥ = 0` is harmless since all
   terms are `≥ 0`). `f` is any real function; the text's `f ∈ L^1_loc` hypothesis is part of
   every use (`f ∈ W^{1,1}` or `BV`).
3. "`Mf` is locally integrable": `Mf < ⊤` a.e. and `toReal ∘ Mf` is `LocallyIntegrable`; this is
   equivalent to `∫⁻_K Mf < ∞` for compact `K` plus a.e.-measurability. Every later use of the
   real function `maxFnReal f = toReal ∘ Mf` (in `W^{1,1}_loc`, `BV_loc`, the total variation)
   is accompanied by an a.e.-finiteness statement (directly, or via `L^2`), so `toReal ⊤ = 0`
   only changes a null set, which weak derivatives and total variation do not see.
4. Weak derivatives: `IsWeakGradient u G` requires `u`, `G` locally integrable and
   `∫ u ∂_iφ = -∫ G_i φ` for all `φ ∈ C_c^∞` (smooth = `ContDiff ℝ ∞`, not `⊤` = analytic).
   The Bochner integrals are of (locally integrable) × (continuous compactly supported), hence
   integrable: no junk. `∂_i φ` is `fderiv ℝ φ x (e_i)` of a smooth `φ`: no junk.
5. `W^{1,1}(ℝ^2)`: `f` integrable and some weak gradient integrable (inhomogeneous, as stated).
   `W^{1,1}_loc`: `f` locally integrable with a (locally integrable) weak gradient.
6. `|∇g|` = Euclidean norm of the (weak) gradient vector `G x`; for smooth `g` in
   `prop:finite-band`, `‖gradient g x‖` (classical gradient, Euclidean norm).
7. `∫ |∇ Mf| ≤ C ∫ |∇ f|` is in `ENNReal` via `∫⁻ ‖·‖ₑ`, so it is meaningful even before
   integrability is known (no Bochner junk). It is stated for every weak gradient of `f` and
   every weak gradient of `Mf` (weak gradients are unique a.e.). `C` is an `NNReal` ("absolute
   constant `C < ∞`", nonnegative without loss).
8. "In particular, its distributional derivatives are represented by globally integrable
   functions": `∃ GM, IsWeakGradient (toReal ∘ Mf) GM ∧ Integrable GM`.
9. `A_t g` is a real Bochner integral of a continuous compactly supported function over a
   ball: integrable, no junk. `S_{a,b} g(x) = ⨆ t : [a,b], A_t g(x)`: a real `iSup` over the
   nonempty subtype `[a,b]` (avoiding the `⨆ t, ⨆ (_ : t ∈ [a,b])` pitfall where empty inner
   suprema give `0`). Its boundedness above (continuity of `t ↦ A_t g(x)` on a compact
   interval, or `|A_t g| ≤ sup |g|`) is the first conjunct of `reading_diskmax_envelope_regular`,
   which also records "compactly supported and Lipschitz".
10. `prop:finite-band`: `0 < a ≤ b` with `b / a = 2^n` for some `n : ℕ` (`n = 0` is `a = b`).
    `a > 0`, so `b / a` is not junk. `|∇ S_{a,b} g|` via any weak gradient of the Lipschitz
    envelope (one exists by Rademacher; existence is not part of the printed claim and is not
    asserted beyond `reading_diskmax_envelope_regular`). The constant is uniform in `g`, `a`,
    `b`, `n`.
11. `cor:bv-input`: `BV(ℝ^2)` is integrable `f` with `|Df|(ℝ^2) < ∞`, where
    `|Df|(U) = sup {∫ f div φ : φ ∈ C_c^∞(U; ℝ^2), ‖φ‖ ≤ 1}` (smooth test fields instead of
    `C_c^1`; the supremum is the same). The supremum is taken in `ENNReal` of `ofReal`; since
    `φ = 0` is admissible and `φ ↦ -φ` preserves admissibility, it equals the real supremum.
    `BV_loc`: finite total variation on every bounded open set. `Mf ∈ L^2` is
    `AEMeasurable Mf ∧ ∫⁻ Mf^2 < ⊤` for the `ENNReal`-valued `Mf` (no `toReal` needed).
    "with the constant from Theorem `thm:main`" is read as: for every `C` for which the
    inequality of `thm:main` holds (`MainInequality C`), the corollary holds with that `C`.
    Perimeter `P(F) = |D 1_F|(ℝ^2)`. `{M 1_E > t}` is `{x | ofReal t < M 1_E(x)}` (for
    `t > 0` exactly the superlevel set). `∫_0^1 … dt` is a lower Lebesgue integral over
    `(0,1)` in `ENNReal` (defined without measurability in `t`). "almost every `t > 0`" is
    `∀ᵐ t ∂ volume.restrict (Ioi 0)`. The superlevel sets are open (`Mf` is lower
    semicontinuous), so their indicators are locally integrable and `∫ 1_F div φ` is not junk.
12. The abstract is stated as its own theorem (bound, `W^{1,1}_loc`, integrable weak
    gradient, with `Mf` finite a.e.); it is a restatement of parts of `thm:main`.
13. The remark that `Mf` need not be globally integrable is not stated (not requested).
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)
set_option autoImplicit true  -- (concatenation only: reader C's file uses `univ` without `open Set`; under OpenAI's
-- autoImplicit false it does not elaborate; this keeps the reader's own elaboration, where `univ` is an auto-bound set)

/-!
Blind reading C of target O, family `diskmax`: the endpoint gradient bound for the centered disk
maximal operator on the Euclidean plane, the signed finite-band estimate, the bounded-variation
corollary with its perimeter form, and the abstract sentence. The claims are `sorry`-stated readings.
-/

open MeasureTheory Metric
open scoped ContDiff ENNReal

namespace ReaderC

/-- The Euclidean plane. Balls `Metric.ball x r` are Euclidean disks. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Centered disk maximal function `Mf(x) = sup_{r > 0} (π r²)⁻¹ ∫_{B(x,r)} |f|`, valued in
`ℝ≥0∞`, so that an infinite supremum is an honest value and no `iSup` over `ℝ` is used. The
average uses the printed normalisation `1/(π r²)`. -/
noncomputable def Mf (f : Plane → ℝ) (x : Plane) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r),
    (ENNReal.ofReal (Real.pi * r ^ 2))⁻¹ * ∫⁻ y in ball x r, ENNReal.ofReal |f y|

/-- Partial derivative of a function on the plane in the coordinate direction `i`. -/
noncomputable def pdiff (φ : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- `k` is the `i`-th weak first derivative of `h`: for every smooth compactly supported test
function `φ`, `∫ h ∂_i φ = - ∫ k φ`. The integrals are read as written; the integrability needed for
them to be genuine is part of the hypotheses where this predicate is used. -/
def IsWeakDeriv (h k : Plane → ℝ) (i : Fin 2) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, h x * pdiff φ i x = -∫ x, k x * φ x

/-- The Euclidean norm of the weak gradient `(g 0, g 1)`, pointwise. -/
noncomputable def gradNorm (g : Fin 2 → Plane → ℝ) (x : Plane) : ℝ :=
  Real.sqrt (∑ i, g i x ^ 2)

/-- Signed average `A_t g(x) = (π t²)⁻¹ ∫_{B(x,t)} g`. Only used with `t > 0`. -/
noncomputable def avg (g : Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  (Real.pi * t ^ 2)⁻¹ * ∫ y in ball x t, g y

/-- `S_{a,b} g(x) = sup_{a ≤ t ≤ b} A_t g(x)`, as `sSup` of the image of `[a,b]`. For `0 < a ≤ b`
and `g` bounded this set is nonempty and bounded (it is contained in `[-‖g‖∞, ‖g‖∞]`), so the
`sSup` is the genuine supremum. -/
noncomputable def band (g : Plane → ℝ) (a b : ℝ) (x : Plane) : ℝ :=
  sSup ((fun t => avg g t x) '' Set.Icc a b)

/-- Total variation of `f` on an open set `S`, as the distributional `|Df|(S)`: the supremum,
over smooth vector fields `φ = (φ 0, φ 1)` with compact support in `S` and `|φ| ≤ 1` pointwise, of
`∫ f div φ`, computed in `ℝ≥0∞` through `ENNReal.ofReal` (the supremum is never negative since
`φ ↦ -φ`). -/
noncomputable def tvOn (S : Set Plane) (f : Plane → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : Fin 2 → Plane → ℝ)
    (_ : ∀ i, ContDiff ℝ ∞ (φ i) ∧ HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ S)
    (_ : ∀ x, ∑ i, φ i x ^ 2 ≤ 1),
    ENNReal.ofReal (∫ x, f x * ∑ i, pdiff (φ i) i x)

/-- Theorem thm:main. There is one absolute constant `C` such that, for every real `f ∈ W^{1,1}(ℝ²)`
(`f` integrable with weak gradient `g` integrable) and every weak gradient `g` of `f`:
`Mf` is locally integrable (`∫⁻` over every ball is finite), `Mf ∈ W^{1,1}_loc` (it equals a.e. a
finite real function `h` with locally integrable weak derivatives), and the weak derivatives of `h`
are represented by globally integrable functions `k` with
`∫ |∇h| ≤ C ∫ |∇f|`. -/
theorem reading_thm_main :
    ∃ C : ℝ, ∀ f : Plane → ℝ, Integrable f →
      ∀ g : Fin 2 → Plane → ℝ, (∀ i, Integrable (g i) ∧ IsWeakDeriv f (g i) i) →
        (∀ R : ℝ, ∫⁻ x in ball (0 : Plane) R, Mf f x ≠ ⊤) ∧
        ∃ h : Plane → ℝ, (∀ᵐ x ∂volume, Mf f x = ENNReal.ofReal (h x)) ∧
          LocallyIntegrable h volume ∧
          ∃ k : Fin 2 → Plane → ℝ,
            (∀ i, LocallyIntegrable (k i) volume ∧ IsWeakDeriv h (k i) i) ∧
            (∀ i, Integrable (k i) ∧ IsWeakDeriv h (k i) i) ∧
            Integrable (gradNorm k) ∧
            ∫ x, gradNorm k x ≤ C * ∫ x, gradNorm g x := by
  sorry

/-- Proposition prop:finite-band (signed finite-band estimate). There is one absolute constant `C`
such that, for every real `g ∈ C_c^∞(ℝ²)` and every `0 < a ≤ b` with `b / a` a power of two
(including `1 = 2^0`), `S_{a,b} g` has a weak gradient `G` with
`∫ |∇ S_{a,b} g| ≤ C ∫ |∇ g|`. The existence of `G` is part of the claim, since `S_{a,b} g` is
Lipschitz and its gradient is the weak gradient. -/
theorem reading_prop_finite_band :
    ∃ C : ℝ, ∀ g : Plane → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ a b : ℝ, 0 < a → a ≤ b → (∃ m : ℕ, b / a = 2 ^ m) →
        ∃ G : Fin 2 → Plane → ℝ,
          (∀ i, LocallyIntegrable (G i) volume ∧ IsWeakDeriv (band g a b) (G i) i) ∧
          Integrable (gradNorm G) ∧
          ∫ x, gradNorm G x ≤ C * ∫ x, gradNorm (fun i => pdiff g i) x := by
  sorry

/-- Corollary cor:bv-input: for every real `f ∈ BV(ℝ²)` (integrable with finite total variation),
`Mf ∈ L²(ℝ²) ∩ BV_loc(ℝ²)` and `|D(Mf)|(ℝ²) ≤ C |Df|(ℝ²)`, with the constant of the main theorem
(this reading gives the bound for some absolute `C`). -/
theorem reading_cor_bv_input :
    ∃ C : ℝ, ∀ f : Plane → ℝ, Integrable f → tvOn univ f < ⊤ →
      ∃ h : Plane → ℝ, (∀ᵐ x ∂volume, Mf f x = ENNReal.ofReal (h x)) ∧
        MemLp h 2 volume ∧
        (∀ R : ℝ, tvOn (ball (0 : Plane) R) h < ⊤) ∧
        tvOn univ h ≤ ENNReal.ofReal C * tvOn univ f := by
  sorry

/-- The perimeter form of cor:bv-input: for a measurable `E ⊆ ℝ²` with finite measure and finite
perimeter `P(E) = |D 1_E|(ℝ²)`, `∫_0^1 P({M 1_E > t}) dt ≤ C P(E)`. -/
theorem reading_cor_bv_perimeter :
    ∃ C : ℝ, ∀ E : Set Plane, MeasurableSet E → volume E < ⊤ →
      tvOn univ (E.indicator fun _ => (1 : ℝ)) < ⊤ →
        ∫⁻ t in Set.Ioc (0 : ℝ) 1,
            tvOn univ
              ({x : Plane | ENNReal.ofReal t < Mf (E.indicator fun _ => (1 : ℝ)) x}.indicator
                fun _ => (1 : ℝ))
          ≤ ENNReal.ofReal C * tvOn univ (E.indicator fun _ => (1 : ℝ)) := by
  sorry

/-- The finiteness sentences after the perimeter bound: the superlevel sets
`{M 1_E > t}` have finite measure for every `t > 0` and finite perimeter for almost every `t > 0`,
under the same hypotheses on `E`. -/
theorem reading_cor_bv_superlevel_finite (E : Set Plane) (hE : MeasurableSet E)
    (hvol : volume E < ⊤) (hper : tvOn univ (E.indicator fun _ => (1 : ℝ)) < ⊤) :
    (∀ t : ℝ, 0 < t → volume {x : Plane | ENNReal.ofReal t < Mf (E.indicator fun _ => (1 : ℝ)) x} < ⊤) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        tvOn univ ({x : Plane | ENNReal.ofReal t < Mf (E.indicator fun _ => (1 : ℝ)) x}.indicator
          fun _ => (1 : ℝ)) < ⊤ := by
  sorry

/-- The abstract sentence: there is an absolute constant `C` with `‖∇Mf‖₁ ≤ C ‖∇f‖₁` for every
real `f ∈ W^{1,1}(ℝ²)`; `Mf` lies in `W^{1,1}_loc(ℝ²)` and its weak gradient is globally
integrable. This is the bound and the regularity of `reading_thm_main`, restated for the
abstract's wording (the abstract's sentences are conjuncts of thm:main). -/
theorem reading_abstract_endpoint :
    ∃ C : ℝ, ∀ f : Plane → ℝ, Integrable f →
      ∀ g : Fin 2 → Plane → ℝ, (∀ i, Integrable (g i) ∧ IsWeakDeriv f (g i) i) →
        ∃ h : Plane → ℝ, (∀ᵐ x ∂volume, Mf f x = ENNReal.ofReal (h x)) ∧
          ∃ k : Fin 2 → Plane → ℝ,
            (∀ i, Integrable (k i) ∧ IsWeakDeriv h (k i) i) ∧
            ∫ x, gradNorm k x ≤ C * ∫ x, gradNorm g x := by
  sorry

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, diskmax file)

1. The plane is `EuclideanSpace ℝ (Fin 2)`; balls `Metric.ball x r` are Euclidean open disks;
   volume is Lebesgue measure. "Every radius r > 0" is `⨆ (r : ℝ) (_ : 0 < r)`.

2. `Mf` is valued in `ℝ≥0∞`: the supremum may be `⊤`, so no `iSup` over `ℝ` and no `toReal`
   of `⊤` appear. The average is `(ENNReal.ofReal (π r²))⁻¹ * ∫⁻_{B(x,r)} |f|`; for `r > 0` the
   factor is finite and positive, so no `x/0`. `Mf` is lower semicontinuous (a supremum of
   continuous functions of `x` for `f ∈ L¹_loc`), so the `lintegral` in the local integrability
   clause is the Lebesgue integral of a measurable function, not a junk value.

3. Local integrability of `Mf`: stated as `∫⁻ over every ball of Mf ≠ ⊤` (equivalent to local
   integrability of a nonnegative measurable function).

4. Weak derivatives: `IsWeakDeriv h k i` means `∫ h ∂_i φ = -∫ k φ` for every `φ` with
   `ContDiff ℝ ∞ φ` (the brief's `ContDiff ℝ ∞`, which is C^∞ under `open scoped ContDiff`) and
   `HasCompactSupport φ`. `∂_i φ = fderiv ℝ φ x (EuclideanSpace.single i 1)`. The integrals are
   genuine when `h` and `k` are integrable (or locally integrable, since test functions are
   compactly supported); the statements add those integrability hypotheses where the text
   requires them.

5. `W^{1,1}(ℝ²)`: `f` integrable, and each `weak derivative g i` integrable. The theorem takes an
   arbitrary weak gradient `g` as hypothesis (the gradient is a.e. unique, so this is the same as
   quantifying over the gradient of `f`). `|∇g|` is `gradNorm`, the Euclidean norm
   `√(∑ g_i²)` pointwise.

6. Theorem thm:main, parts: (a) local integrability of `Mf`; (b) `Mf` equals a.e. a real function
   `h` (values of `ENNReal.ofReal h`, so `h` is nonnegative a.e. and finite); (c) `h` locally
   integrable with locally integrable weak derivatives `k` (the `W^{1,1}_loc` clause);
   (d) `k` globally integrable with the weak identity and `∫|∇h| ≤ C ∫|∇f|`, where `C` is quantified
   outside all `f`. The weak gradient `k` of `h` is existential, which by a.e. uniqueness is the
   same as the statement for every weak gradient, once one exists.

7. The `C` in thm:main is an absolute constant, quantified before `f`: `∃ C ∀ f`.

8. `A_t g(x) = (π t²)⁻¹ ∫_{B(x,t)} g`, with the real `g` and the ball integral `∫ y in ball x t`.
   `S_{a,b}g(x) = sSup {A_t g(x) : t ∈ [a,b]}`. For `a > 0` and `g` bounded the image set is
   nonempty and bounded, so this is the genuine supremum; there is no `sSup` junk.

9. Proposition prop:finite-band: `g ∈ C_c^∞` real (`ContDiff ℝ ∞` with `HasCompactSupport`);
   `0 < a ≤ b` with `b / a = 2^m` for some `m : ℕ` (`m = 0` gives `a = b`, "including one").
   The conclusion: there exists a weak gradient `G` of `S_{a,b} g` (locally integrable, with the
   weak identity), globally integrable norm, and `∫ |∇S| ≤ C ∫ |∇g|` with `|∇g| = ‖(∂_0 g, ∂_1 g)‖`.
   The `∃ G` is a faithful reading of "the gradient of the Lipschitz envelope": Lipschitz functions
   have weak gradients. `C` is absolute, quantified outside `g, a, b`.

10. Corollary cor:bv-input. Total variation `|Df|(S) = tvOn S f`: supremum over smooth vector
    fields `φ = (φ 0, φ 1)` with compact support in `S` (so in `ℝ`, `tsupport ⊆ S`) and `|φ| ≤ 1`
    of `∫ f div φ`, computed in `ℝ≥0∞` via `ENNReal.ofReal`; the supremum is over a set that
    contains `-φ` with each `φ`, so it is nonnegative and no junk arises. `BV(ℝ²)` is encoded as
    `Integrable f` together with `tvOn univ f < ⊤`. `BV_loc` is encoded as
    `tvOn (ball 0 R) h < ⊤` for every ball (each bounded open set lies in some ball).
    `L²` is `MemLp h 2 volume`. The constant is stated as `∃ C`: the text says "with the constant
    from Theorem thm:main", which this reading does not pin to the same `C` (the existential is
    weaker). This corollary is stated, not omitted.

11. Perimeter form: `P(E) = tvOn univ (1_E)` (total variation of the indicator); `{M 1_E > t}` is
    `{x | ofReal t < Mf (1_E) x}` for `t > 0`; `∫_0^1 P({M1_E > t}) dt` is the `lintegral` over
    `Set.Ioc 0 1` in `ℝ≥0∞`. `E` measurable with `volume E < ⊤` and `P(E) < ⊤`, as printed.
    The finite-measure sentence and the a.e. finite-perimeter sentence are the separate theorem
    `reading_cor_bv_superlevel_finite`, under the same hypotheses on `E`.

12. Abstract (diskmax): the abstract's sentences: the endpoint bound (theorem `reading_abstract_endpoint`,
    which is weaker than `reading_thm_main` only in dropping the local and globally integrable
    clauses, which the abstract states in words; those are in `reading_thm_main`).

13. Junk avoidance: `ENNReal` for `Mf` and for total variation; `ofReal` only of nonnegative
    quantities or inside a supremum; `sSup` only over bounded nonempty sets (the band); no `deriv`
    of non-differentiable maps (`fderiv` is applied only to smooth test functions, where it is the
    derivative); no `tsum`; Bochner integrals are stated with their integrability assumptions; no
    `Classical.choose`; the `Real.sqrt` of a sum of squares.

14. Not stated: that `Mf` is finite a.e. beyond what the `ofReal` clause forces; the sharp
    constant (not determined, per the text).
-/

end WrapC
