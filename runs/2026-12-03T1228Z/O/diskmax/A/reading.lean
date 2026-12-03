import Mathlib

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
