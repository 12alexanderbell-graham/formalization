import Mathlib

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
