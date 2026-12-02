import Mathlib

/-! Target O, run 2026-12-02T0628Z: readers A, B, C of trihilbert, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0628Z/O/trihilbert/A/reading.lean

/-!
# Blind reading A of O90: the maximal triangular Hilbert transform at the symmetric point

Reading of the introduction of "The maximal triangular Hilbert transform at the symmetric
point": the hard truncations `B_{ε,R}(F,G)`, the maximal operator `B_*(F,G)`, the `L^3` norm
and the `L^p` norm for `p` equal to three halves, the main theorem `thm:main` (supremum over
both endpoints), the almost-everywhere absolute convergence and measurability statements (the
sentence before the main theorem and the Finite
truncations lemma with its displayed bound), the joint principal value, and the scalar
endpoint-uniform bound for the symmetric triangular form `Λ_{ε,R}`.
-/

namespace ReaderA

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- The truncation region `{t : ε < |t| < R}`. -/
def annulus (ε R : ℝ) : Set ℝ := {t | ε < |t| ∧ |t| < R}

/-- The integrand `t ↦ F(x+t,y) G(x,y+t) / t` at the point `q = (x,y)`. On the truncation
region `t ≠ 0` (as `ε > 0`), so the division is genuine there. -/
noncomputable def bilinIntegrand (F G : ℝ × ℝ → ℂ) (q : ℝ × ℝ) (t : ℝ) : ℂ :=
  F (q.1 + t, q.2) * G (q.1, q.2 + t) / (t : ℂ)

/-- The finite truncation at `q` is absolutely convergent (Lebesgue integrable on the
truncation region). -/
def AbsConv (F G : ℝ × ℝ → ℂ) (ε R : ℝ) (q : ℝ × ℝ) : Prop :=
  IntegrableOn (bilinIntegrand F G q) (annulus ε R)

/-- `B_{ε,R}(F,G)(x,y) = ∫_{ε<|t|<R} F(x+t,y) G(x,y+t) dt/t` (Bochner integral; meaningful
where `AbsConv` holds, see the comment block for how junk values are avoided). -/
noncomputable def Btrunc (ε R : ℝ) (F G : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  ∫ t in annulus ε R, bilinIntegrand F G q t

/-- `|B_{ε,R}(F,G)(q)|` as an extended nonnegative number, set to `∞` at points where the
truncation is not absolutely convergent (so that no Bochner-integral junk value `0` enters
the supremum). -/
noncomputable def BtruncAbs (ε R : ℝ) (F G : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  open scoped Classical in
  if AbsConv F G ε R q then ‖Btrunc ε R F G q‖ₑ else ⊤

/-- `B_*(F,G) = sup_{0<ε<R<∞} |B_{ε,R}(F,G)|`, a supremum in `[0,∞]` over both endpoints. -/
noncomputable def Bstar (F G : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε ∧ ε < R), BtruncAbs ε R F G q

/-- The sentence before Theorem 1.1: for `L^3` inputs, the finite integrals are absolutely
convergent outside one common null set, and the supremum is (almost everywhere) measurable. -/
theorem reading_absConv_and_measurable (F G : ℝ × ℝ → ℂ)
    (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ ε R : ℝ, 0 < ε → ε < R → AbsConv F G ε R q) ∧
      AEMeasurable (Bstar F G) volume := sorry

/-- Theorem 1.1 (`thm:main`): there is an absolute constant `C` such that for all complex
`F, G ∈ L^3(ℝ²)`, `‖B_*(F,G)‖_{L^{3/2}} ≤ C ‖F‖_{L^3} ‖G‖_{L^3}`, the supremum in `B_*` being
over both finite hard truncation endpoints. -/
theorem reading_thm_main :
    ∃ C : ℝ≥0, ∀ F G : ℝ × ℝ → ℂ, MemLp F 3 volume → MemLp G 3 volume →
      eLpNorm (Bstar F G) (3 / 2) volume ≤
        (C : ℝ≥0∞) * eLpNorm F 3 volume * eLpNorm G 3 volume := sorry

/-- Finite truncations lemma, first two sentences: there is a set of full measure on which every
finite truncation is absolutely convergent and depends continuously on `(ε,R)` in
`0 < ε < R < ∞`. -/
theorem reading_finite_truncations_continuous (F G : ℝ × ℝ → ℂ)
    (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (∀ ε R : ℝ, 0 < ε → ε < R → AbsConv F G ε R q) ∧
        ContinuousOn (fun e : ℝ × ℝ => Btrunc e.1 e.2 F G q) {e | 0 < e.1 ∧ e.1 < e.2} := sorry

/-- Finite truncations lemma, third sentence: the family `(B_{ε,R}(F,G))_{0<ε<R}` is
independent of the representatives of `F, G` up to a common null set. -/
theorem reading_finite_truncations_representatives (F G F' G' : ℝ × ℝ → ℂ)
    (hF : MemLp F 3 volume) (hG : MemLp G 3 volume)
    (hFF' : F =ᵐ[volume] F') (hGG' : G =ᵐ[volume] G') :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      ∀ ε R : ℝ, 0 < ε → ε < R → Btrunc ε R F G q = Btrunc ε R F' G' q := sorry

/-- Finite truncations lemma, displayed bound (`eq:elementary-bilinear`), with `p = 3/2`:
`‖∫_{ε<|t|<R} |F(x+t,y) G(x,y+t)| dt/|t|‖_p ≤ 2 log(R/ε) ‖F‖_3 ‖G‖_3`. The inner integral is
a lower Lebesgue integral in `[0,∞]`. -/
theorem reading_finite_truncations_bound (F G : ℝ × ℝ → ℂ)
    (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) (ε R : ℝ) (hε : 0 < ε) (hεR : ε < R) :
    eLpNorm (fun q : ℝ × ℝ =>
        ∫⁻ t in annulus ε R, ‖F (q.1 + t, q.2) * G (q.1, q.2 + t)‖ₑ / ‖t‖ₑ) (3 / 2) volume ≤
      2 * ENNReal.ofReal (Real.log (R / ε)) * eLpNorm F 3 volume * eLpNorm G 3 volume :=
  sorry

/-- The joint principal value (stated in the introduction, `thm:bilinear-pv`): the limit
`B(F,G) = lim_{ε↓0, R↑∞} B_{ε,R}(F,G)` exists almost everywhere and in `L^{3/2}`, with the same
norm bound as Theorem 1.1. "Same" is read as: one constant `C` serving both the maximal bound
and the bound for the principal value. The joint limit is along the product filter
`(ε → 0⁺) × (R → ∞)`. -/
theorem reading_joint_principal_value :
    ∃ C : ℝ≥0, ∀ F G : ℝ × ℝ → ℂ, MemLp F 3 volume → MemLp G 3 volume →
      eLpNorm (Bstar F G) (3 / 2) volume ≤
          (C : ℝ≥0∞) * eLpNorm F 3 volume * eLpNorm G 3 volume ∧
        ∃ B : ℝ × ℝ → ℂ, MemLp B (3 / 2) volume ∧
          (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
            Tendsto (fun e : ℝ × ℝ => Btrunc e.1 e.2 F G q)
              (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (B q))) ∧
          Tendsto (fun e : ℝ × ℝ => eLpNorm (fun q => Btrunc e.1 e.2 F G q - B q) (3 / 2) volume)
            (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) ∧
          eLpNorm B (3 / 2) volume ≤ (C : ℝ≥0∞) * eLpNorm F 3 volume * eLpNorm G 3 volume :=
  sorry

/-- The integrand `G_0(a,b) G_1(b,c) G_2(c,a) / (a+b+c)` of the scalar triangular form in
symmetric coordinates, at `v = (a,b,c)`. On the truncation region `a+b+c ≠ 0`. -/
noncomputable def triIntegrand (G₀ G₁ G₂ : ℝ × ℝ → ℂ) (v : ℝ × ℝ × ℝ) : ℂ :=
  G₀ (v.1, v.2.1) * G₁ (v.2.1, v.2.2) * G₂ (v.2.2, v.1) / ((v.1 + v.2.1 + v.2.2 : ℝ) : ℂ)

/-- The truncation region `{(a,b,c) : ε < |a+b+c| < R}`. -/
def triRegion (ε R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {v | ε < |v.1 + v.2.1 + v.2.2| ∧ |v.1 + v.2.1 + v.2.2| < R}

/-- `Λ_{ε,R}(G_0,G_1,G_2) = ∭_{ε<|a+b+c|<R} G_0(a,b) G_1(b,c) G_2(c,a) da db dc/(a+b+c)`. -/
noncomputable def Lambda (ε R : ℝ) (G₀ G₁ G₂ : ℝ × ℝ → ℂ) : ℂ :=
  ∫ v in triRegion ε R, triIntegrand G₀ G₁ G₂ v

/-- The scalar endpoint-uniform bound: for complex `G_0, G_1, G_2 ∈ L^3(ℝ²)` and all
`0 < ε < R < ∞`, the form `Λ_{ε,R}` is absolutely convergent and
`|Λ_{ε,R}(G_0,G_1,G_2)| ≤ C ‖G_0‖_3 ‖G_1‖_3 ‖G_2‖_3` with `C` independent of `ε, R` and the
inputs. (Absolute convergence is added to make the integral meaningful; see the comments.) -/
theorem reading_scalar_uniform_bound :
    ∃ C : ℝ≥0, ∀ G₀ G₁ G₂ : ℝ × ℝ → ℂ,
      MemLp G₀ 3 volume → MemLp G₁ 3 volume → MemLp G₂ 3 volume →
      ∀ ε R : ℝ, 0 < ε → ε < R →
        IntegrableOn (triIntegrand G₀ G₁ G₂) (triRegion ε R) ∧
          ‖Lambda ε R G₀ G₁ G₂‖ₑ ≤
            (C : ℝ≥0∞) * eLpNorm G₀ 3 volume * eLpNorm G₁ 3 volume * eLpNorm G₂ 3 volume :=
  sorry

/-- The joint scalar principal value: for every complex `L^3` triple, `Λ_{ε,R}(G_0,G_1,G_2)`
converges as `ε ↓ 0` and `R ↑ ∞` jointly. -/
theorem reading_scalar_principal_value (G₀ G₁ G₂ : ℝ × ℝ → ℂ)
    (h₀ : MemLp G₀ 3 volume) (h₁ : MemLp G₁ 3 volume) (h₂ : MemLp G₂ 3 volume) :
    ∃ L : ℂ, Tendsto (fun e : ℝ × ℝ => Lambda e.1 e.2 G₀ G₁ G₂)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 L) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Functions and norms. `F, G : ℝ × ℝ → ℂ` are genuine functions (representatives), with
   `MemLp F 3 volume` for `F ∈ L^3(ℝ²)`, Lebesgue measure being `volume` on `ℝ × ℝ`.
   `‖F‖_{L^3}` is `eLpNorm F 3 volume` and `‖·‖_{L^{3/2}}` is `eLpNorm · (3/2) volume`, both
   in `[0,∞]`; `3/2` is a genuine `ℝ≥0∞` quotient (no division by zero). For `MemLp` inputs the
   right-hand sides are finite, so no `0 * ∞` issue arises there.

2. Junk values of the Bochner integral. `∫` returns `0` for non-integrable integrands. In
   `B_*` this is avoided by `BtruncAbs`: at a point where some truncation is not absolutely
   convergent its modulus is set to `∞`, not `0`. By the sentence before Theorem 1.1 (and the
   lemma) this happens only on a null set, so `B_*` agrees a.e. with the paper's supremum, and
   the guard can only make Theorem 1.1 harder, never vacuous. In `Btrunc` itself, which appears
   in the lemma's continuity / representative statements and the principal value, the
   relevant statements are made on the full-measure set where absolute convergence holds
   (the continuity theorem asserts absolute convergence and continuity together), or in
   a.e. / `L^{3/2}` senses insensitive to null sets.

3. `B_*` is a supremum in `ℝ≥0∞` (`⨆` over `0 < ε < R`), so unboundedness gives `∞` instead
   of an `sSup` junk value; the theorem then asserts `B_*` finite a.e. The index set is
   nonempty, so no supremum of the empty set occurs. "Both endpoints" = supremum over the
   pair `(ε, R)`, not over `ε` with `R = ∞` or similar.

4. Measurability. `eLpNorm` is `∞` for functions that are not a.e. strongly measurable, so
   Theorem 1.1 as stated includes a.e. measurability of `B_*`. "The supremum is measurable"
   is read as `AEMeasurable` (w.r.t. Lebesgue measure on the Borel sigma-algebra): with
   arbitrary representatives `F, G` (only a.e. measurable), Borel measurability of `B_*` can
   fail on a null set, and the text says the family is defined "up to a common null set".

5. "Absolutely convergent" is read as Lebesgue integrability (`IntegrableOn`, which includes a.e.
   strong measurability of the one-variable slice) on `{ε < |t| < R}`.

6. Continuity in `(ε,R)` is `ContinuousOn` on `{(ε,R) : 0 < ε < R}` of
   `(ε,R) ↦ B_{ε,R}(F,G)(q)`, for every `q` in one full-measure set (the same set as for
   absolute convergence).

7. Independence of representatives: if `F = F'` and `G = G'` a.e., then there is one null set
   outside which all truncations agree, for all `0 < ε < R` simultaneously.

8. Displayed bound. The inner integral `∫_{ε<|t|<R} |F(x+t,y)G(x,y+t)| dt/|t|` is a lower
   Lebesgue integral `∫⁻` of `‖·‖ₑ / ‖t‖ₑ` in `[0,∞]` (no junk; `t = 0` is outside the region
   and the region has the restricted measure). `log(R/ε)` is `Real.log` of a number `> 1`
   (since `0 < ε < R`), embedded with `ENNReal.ofReal`; no log of a nonpositive number.
   `p = 3/2` as in the excerpt ("Write p = 3/2").

9. Constants. "Absolute constant C" is `∃ C : ℝ≥0` placed before `∀ F G`, so it depends on
   nothing. Nonnegativity of `C` loses nothing (a bound with a negative constant forces zero).

10. Joint principal value. The limit `ε ↓ 0, R ↑ ∞` is jointly along the product filter
    `𝓝[>] 0 ×ˢ atTop` on `(ε, R)` (eventually `0 < ε < 1 < R`, so the pairs with `ε ≥ R` play
    no role). Convergence "almost everywhere" is pointwise a.e. convergence of the chosen
    representatives; convergence "in `L^{3/2}`" is `eLpNorm (B_{ε,R} - B) (3/2) → 0`.
    "With the same norm bound" is read as: the same constant `C` works in Theorem 1.1 and in
    `‖B(F,G)‖_{3/2} ≤ C ‖F‖_3 ‖G‖_3`; the theorem therefore restates the maximal bound with
    this `C`. The precise statement of `thm:bilinear-pv` is not in the excerpt; this is the
    introduction's description of it.

11. Scalar form. In symmetric coordinates `Λ_{ε,R}` is the integral over `ℝ³ = ℝ × ℝ × ℝ`
    (product Lebesgue measure) of `G_0(a,b) G_1(b,c) G_2(c,a)/(a+b+c)` over
    `{ε < |a+b+c| < R}`, where `a+b+c ≠ 0`. The excerpt does not say that this triple
    integral is absolutely convergent; I add integrability as part of the conclusion of the
    endpoint-uniform bound, so the `∫` junk value `0` cannot make the bound trivially true.
    (It is true, assuming the excerpt's claim that the form arises by pairing `B_{ε,R}` with
    a third `L^3` function after a determinant-one change of variables: then Hölder and the
    displayed elementary bound give absolute convergence.) The bound is
    `|Λ_{ε,R}| ≤ C ‖G_0‖_3 ‖G_1‖_3 ‖G_2‖_3` with `C` independent of `ε, R` and the inputs
    ("endpoint-uniform"). Whether this is the same `C` as in Theorem 1.1 is not said.

12. What the excerpt does not pin down for the scalar part: the explicit determinant-one
    changes of variables relating the bilinear operator to `Λ` (Proposition
    `prop:flat-equivalence`), the "flat" form and the claim that the flat and simplex scalar
    estimates have the same optimal constant (the flat form is not defined in the excerpt),
    the precise statement of Thiele's symmetric triangular Hilbert transform problem, and
    any norm bound for the scalar principal value (only its existence is stated, which is
    what `reading_scalar_principal_value` asserts). The Hölder relation
    `1/p_0 + 1/p_1 + 1/p_2 = 1` is commentary; only the symmetric point `p_v = 3` is used.

13. The abstract's "pointwise maximal estimate", "joint almost-everywhere and `L^{3/2}`
    convergence" and "conjectured scalar estimate at the symmetric point" are covered by
    `reading_thm_main`, `reading_joint_principal_value` and `reading_scalar_uniform_bound`.
-/

-- ===== reader B: runs/2026-12-02T0628Z/O/trihilbert/B/reading.lean

/-! Blind reading B of O90, "The maximal triangular Hilbert transform at the symmetric point". -/

namespace ReaderB

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- Lebesgue measure on `ℝ × ℝ` is `volume` (product measure). Functions on `ℝ²` are
`ℝ × ℝ → ℂ`; `L^p` membership is `MemLp f p volume`. -/
local notation "μ2" => (volume : Measure (ℝ × ℝ))

/-- The exponent `3/2`. -/
noncomputable def p32 : ℝ≥0∞ := ENNReal.ofReal (3 / 2)

/-- The truncation region `ε < |t| < R`. -/
def shell (ε R : ℝ) : Set ℝ := {t | ε < |t| ∧ |t| < R}

/-- `B_{ε,R}(F,G)(x,y) = ∫_{ε<|t|<R} F(x+t,y) G(x,y+t) dt/t`. (Bochner integral; it is `0` when not
integrable, which only matters on a null set, by the finite-truncations lemma.) -/
noncomputable def Btrunc (ε R : ℝ) (F G : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∫ t in shell ε R, F (z.1 + t, z.2) * G (z.1, z.2 + t) / (t : ℂ)

/-- `B_*(F,G) = sup_{0<ε<R<∞} |B_{ε,R}(F,G)|`, valued in `ℝ≥0∞` (the supremum is over a nonempty
index set of values in a complete lattice, so no empty/unbounded junk; `⊤` is the honest value of an
unbounded supremum). -/
noncomputable def Bstar (F G : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε ∧ ε < R), ‖Btrunc ε R F G z‖ₑ

/-- The integral of the absolute value, `∫_{ε<|t|<R} |F(x+t,y) G(x,y+t)| dt/|t|`, as a lower
Lebesgue integral in `ℝ≥0∞` (always meaningful, no junk). -/
noncomputable def Babs (ε R : ℝ) (F G : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t in shell ε R, ‖F (z.1 + t, z.2)‖ₑ * ‖G (z.1, z.2 + t)‖ₑ * ENNReal.ofReal (1 / |t|)

/-- The sentence before Theorem 1.1 / Lemma (Finite truncations), first part: for `F, G ∈ L^3`
there is a null set off which every finite truncation is absolutely convergent and depends
continuously on `(ε, R)` in `0 < ε < R`. -/
theorem readingFiniteTruncations (F G : ℝ × ℝ → ℂ) (hF : MemLp F 3 μ2) (hG : MemLp G 3 μ2) :
    ∃ N : Set (ℝ × ℝ), μ2 N = 0 ∧ ∀ z ∉ N,
      (∀ ε R : ℝ, 0 < ε → ε < R →
        IntegrableOn (fun t : ℝ => F (z.1 + t, z.2) * G (z.1, z.2 + t) / (t : ℂ)) (shell ε R)) ∧
      ContinuousOn (fun q : ℝ × ℝ => Btrunc q.1 q.2 F G z) {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} := sorry

/-- Lemma, second part: the family is independent of representatives up to a common null set. -/
theorem readingFiniteTruncationsRep (F G F' G' : ℝ × ℝ → ℂ) (hF : MemLp F 3 μ2) (hG : MemLp G 3 μ2)
    (hFF : F =ᵐ[μ2] F') (hGG : G =ᵐ[μ2] G') :
    ∀ᵐ z ∂μ2, ∀ ε R : ℝ, 0 < ε → ε < R → Btrunc ε R F G z = Btrunc ε R F' G' z := sorry

/-- Lemma, displayed bound (`eq:elementary-bilinear`), with `p = 3/2`:
`‖∫_{ε<|t|<R} |F(x+t,y)G(x,y+t)| dt/|t|‖_p ≤ 2 log(R/ε) ‖F‖_3 ‖G‖_3`, for `0 < ε < R`
(so `log (R/ε) > 0`). -/
theorem readingElementaryBilinear (F G : ℝ × ℝ → ℂ) (hF : MemLp F 3 μ2) (hG : MemLp G 3 μ2)
    (ε R : ℝ) (hε : 0 < ε) (hεR : ε < R) :
    eLpNorm (Babs ε R F G) p32 μ2 ≤
      2 * ENNReal.ofReal (Real.log (R / ε)) * eLpNorm F 3 μ2 * eLpNorm G 3 μ2 := sorry

/-- The sentence before Theorem 1.1: the supremum is measurable (here: a.e.-measurable, since it is
defined pointwise through Bochner integrals that are only meaningful off a null set; `Bstar` is
`ℝ≥0∞`-valued). -/
theorem readingBstarMeasurable (F G : ℝ × ℝ → ℂ) (hF : MemLp F 3 μ2) (hG : MemLp G 3 μ2) :
    AEMeasurable (Bstar F G) μ2 := sorry

/-- Theorem 1.1, with the constant as a predicate. -/
def MaximalBound (C : ℝ≥0) : Prop :=
  ∀ F G : ℝ × ℝ → ℂ, MemLp F 3 μ2 → MemLp G 3 μ2 →
    eLpNorm (Bstar F G) p32 μ2 ≤ (C : ℝ≥0∞) * eLpNorm F 3 μ2 * eLpNorm G 3 μ2

/-- Theorem 1.1: an absolute constant `C` (before the quantifier over `F, G`). The supremum is over
both finite hard truncation endpoints (in the definition of `Bstar`). -/
theorem readingThm11 : ∃ C : ℝ≥0, MaximalBound C := sorry

/-- The joint principal value (Theorem `bilinear-pv`, as described in the introduction): for every
admissible constant `C` of Theorem 1.1, for `F, G ∈ L^3`, there is `B(F,G)` with
`B_{ε,R}(F,G) → B(F,G)` a.e. and in `L^{3/2}` as `ε ↓ 0, R ↑ ∞` jointly (product filter), and
`‖B(F,G)‖_{3/2} ≤ C ‖F‖_3 ‖G‖_3`. -/
theorem readingBilinearPV (C : ℝ≥0) (hC : MaximalBound C) (F G : ℝ × ℝ → ℂ)
    (hF : MemLp F 3 μ2) (hG : MemLp G 3 μ2) :
    ∃ B : ℝ × ℝ → ℂ,
      (∀ᵐ z ∂μ2, Tendsto (fun q : ℝ × ℝ => Btrunc q.1 q.2 F G z) (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (B z))) ∧
      Tendsto (fun q : ℝ × ℝ => eLpNorm (fun z => Btrunc q.1 q.2 F G z - B z) p32 μ2)
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) ∧
      eLpNorm B p32 μ2 ≤ (C : ℝ≥0∞) * eLpNorm F 3 μ2 * eLpNorm G 3 μ2 := sorry

/-- The scalar triangular form `Λ_{ε,R}(G0,G1,G2) = ∭_{ε<|a+b+c|<R} G0(a,b) G1(b,c) G2(c,a) da db dc/(a+b+c)`
on `ℝ × (ℝ × ℝ) ∋ (a, (b, c))`. Bochner integral (zero if not integrable). -/
noncomputable def Lam (ε R : ℝ) (G0 G1 G2 : ℝ × ℝ → ℂ) : ℂ :=
  ∫ x in {x : ℝ × (ℝ × ℝ) | ε < |x.1 + x.2.1 + x.2.2| ∧ |x.1 + x.2.1 + x.2.2| < R},
    G0 (x.1, x.2.1) * G1 (x.2.1, x.2.2) * G2 (x.2.2, x.1) / ((x.1 + x.2.1 + x.2.2 : ℝ) : ℂ)

/-- Scalar endpoint-uniform bound `|Λ_{ε,R}| ≤ C ∏ ‖G_v‖_3`, for all `0<ε<R`. The excerpt does not say
in which sense `Λ` exists for general `L^3` triples, so the hypothesis `Integrable` on the region
(the literal triple integral exists as a Lebesgue integral) is added; see the comment. -/
theorem readingScalarBound :
    ∃ C : ℝ≥0, ∀ (G0 G1 G2 : ℝ × ℝ → ℂ), MemLp G0 3 μ2 → MemLp G1 3 μ2 → MemLp G2 3 μ2 →
      ∀ ε R : ℝ, 0 < ε → ε < R →
        IntegrableOn
          (fun x : ℝ × (ℝ × ℝ) =>
            G0 (x.1, x.2.1) * G1 (x.2.1, x.2.2) * G2 (x.2.2, x.1) / ((x.1 + x.2.1 + x.2.2 : ℝ) : ℂ))
          {x : ℝ × (ℝ × ℝ) | ε < |x.1 + x.2.1 + x.2.2| ∧ |x.1 + x.2.1 + x.2.2| < R} →
        ‖Lam ε R G0 G1 G2‖ₑ ≤
          (C : ℝ≥0∞) * eLpNorm G0 3 μ2 * eLpNorm G1 3 μ2 * eLpNorm G2 3 μ2 := sorry

/-!
Ambiguities and choices.
* Functions: `ℝ × ℝ → ℂ` (not equivalence classes), `L^3` as `MemLp f 3 volume`; `volume` on `ℝ × ℝ`
  is the product Lebesgue measure.  Norms are `eLpNorm`, valued in `ℝ≥0∞` (finite for `MemLp`), so
  there is no `Real.rpow`/junk; exponent `3/2 = ENNReal.ofReal (3/2)` (real division of positive
  numerals, no `x/0`).  Real norms of integrals are the extended norm `‖·‖ₑ`.
* `B_{ε,R}`: Bochner integral over `{t | ε < |t| < R}` of `F(x+t,y) G(x,y+t)/t`; the division is by
  `t ≠ 0` on the region (`ε > 0`).  The Bochner integral is `0` for non-integrable integrands; I
  guard this by `readingFiniteTruncations`, which asserts integrability off a null set, so the junk
  value is confined to a null set that `B_*`'s norm statements ignore.  Where `ε ≥ R` or `ε ≤ 0` the
  definition is not meaningful, and is never used (all uses have `0 < ε < R`, or are eventual).
* `B_*`: `⨆` in `ℝ≥0∞` over `0<ε<R` (index set nonempty; `⊤` is possible and genuine at points, and
  the bound shows it occurs only on a null set).  No `sSup` on `ℝ`.
* "The supremum is measurable": formalized as `AEMeasurable` since `Btrunc` is junk-valued on a null
  set depending on the representatives; genuine measurability of a pointwise definition is false in
  general for arbitrary (nonmeasurable) representatives of `F, G` with `MemLp` only a.e.
* Lemma: "a set of full measure": expressed as a null complement `N`, i.e. `N` null and statement
  for `z ∉ N`.  Continuity on `(ε,R)` in the open region `0<ε<R`: `ContinuousOn` of
  `q ↦ Btrunc q.1 q.2 F G z` on `{0<q.1<q.2}`.  "Independent of representatives": for a.e. equal
  `F,F'`, `G,G'`, the truncations agree a.e. for all `ε,R` at once (the null set not depending on
  `ε,R`; the text says "up to a common null set").
* Displayed bound: `p = 3/2` is inserted per "Write `p = 3/2`" (the line is cut off in the excerpt);
  the integrand is nonnegative, so a lintegral in `ℝ≥0∞` (`‖·‖ₑ`) is used, `dt/|t|` as
  `ofReal (1/|t|)` with `|t| > 0` on the region.  `2 log (R/ε)` is `ofReal`, positive since `R/ε > 1`.
  The text does not state a hypothesis `ε<R` or `0<ε`, but the `B` setup does; I included both.
* Theorem 1.1: absolute constant `C : ℝ≥0` chosen before `F, G` (independent of them and of `ε, R`);
  `readingThm11` asserts existence; the inequality is `‖B_*‖_{3/2} ≤ C ‖F‖_3‖G‖_3`.
* Joint principal value: the text says only that the estimate "gives" it "almost everywhere and in
  `L^{3/2}`, with the same norm bound" (statement of Theorem `bilinear-pv` is not excerpted).  Read as
  above: limit along the product filter `𝓝[>] 0 ×ˢ atTop` on `(ε,R)` (eventually `0<ε<R`);
  "same norm bound" = same constant `C` as any valid one in Thm 1.1 (`MaximalBound C`).
  Measurability/membership of `B` not separately asserted (follows).  The `L^{3/2}` convergence uses
  `eLpNorm` of the difference with `ℝ≥0∞` extended value; if the difference were not `L^{3/2}` the
  norm is `⊤` and the tendsto to `0` would fail, so no junk.
* Scalar form: `ℝ × (ℝ × ℝ)` with volume = triple Lebesgue measure, region `ε<|a+b+c|<R`.
  The excerpt does NOT say in what sense `Λ_{ε,R}` makes sense for general `L^3` triples (the
  integrand need not be absolutely integrable on the region; I do not claim it is).  "The three
  factors have equal exponent 3" and the Hölder relation are not stated as separate claims.  The
  bound stated: `C` uniform in `ε, R, G_v`, but only for triples where the triple integral is
  absolutely convergent on the region (hypothesis `IntegrableOn`); otherwise Bochner `∫` would be
  `0` junk making the claim vacuous, so I excluded those inputs instead and say so.  Therefore the
  scalar claim in the paper (for every `L^3` triple, presumably by the extension/density or the
  `B`-pairing) is NOT fully captured: the statement here is the integrable case, plus the paper's
  scalar principal value for every complex `L^3` triple, which the excerpt does not define precisely
  enough to formalize and is omitted.  The relation to `B` via a pairing with a third function and
  the determinant-one change of variables (`prop:flat-equivalence`) are not in the excerpt and are
  omitted; the optimal-constant equivalence of the flat and simplex forms is omitted.
* The value of `C` and any numeric constants are not specified in the text ("absolute constant").
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0628Z/O/trihilbert/C/reading.lean

/-!
Blind reading of O90, the maximal triangular Hilbert transform at the symmetric
point, from the excerpt trihilbert/sources/excerpts.tex. Namespace `ReaderC`.
-/

namespace ReaderC

open MeasureTheory Filter
open scoped ENNReal NNReal

/-- The truncation region `{t : ε < |t| < R}`. -/
def truncSet (ε R : ℝ) : Set ℝ := {t : ℝ | ε < |t| ∧ |t| < R}

/-- `B_{ε,R}(F,G)(x,y) = ∫_{ε<|t|<R} F(x+t, y) G(x, y+t) dt/t`. The integral is
the Bochner integral with respect to Lebesgue measure on the real line. -/
noncomputable def B (ε R : ℝ) (F G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∫ t in truncSet ε R, F (p.1 + t, p.2) * G (p.1, p.2 + t) * t⁻¹

/-- `B_*(F,G)(x,y) = sup_{0<ε<R<∞} |B_{ε,R}(F,G)(x,y)|`. The supremum is taken in
the extended nonnegative reals, so it is `⊤` when unbounded (no junk value 0).
Only pairs with `0 < ε < R` are taken, as the text requires; the bounds `ε` and
`R` are real numbers, hence finite. -/
noncomputable def Bstar (F G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε) (_ : ε < R), ENNReal.ofReal ‖B ε R F G p‖

/-- The `L^{3/2}(ℝ²)` quasi-norm of a nonnegative extended-real function `f`:
`(∫⁻ f^{3/2})^{2/3}`. This is the `eLpNorm` formula for exponent `3/2`, written
explicitly because `Bstar` is extended-real valued. -/
noncomputable def lpNorm32 (f : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ p, f p ^ (3 / 2 : ℝ) ∂volume) ^ (2 / 3 : ℝ)

/-- Lemma (finite truncations), part 1: a.e. absolute convergence and continuity.
For `F, G ∈ L^3(ℝ²)` there is a null set `N` such that for every point off `N`,
every finite truncation is absolutely convergent (Lebesgue integrable on the
truncation region), and `(ε, R) ↦ B_{ε,R}(F,G)(p)` is continuous on
`{(ε, R) : 0 < ε < R}`. -/
theorem reading_trihilbert_finite_trunc_a (F G : ℝ × ℝ → ℂ)
    (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    ∃ N : Set (ℝ × ℝ), volume N = 0 ∧
      ∀ p : ℝ × ℝ, p ∉ N →
        (∀ ε R : ℝ, 0 < ε → ε < R →
            IntegrableOn (fun t : ℝ => F (p.1 + t, p.2) * G (p.1, p.2 + t) * t⁻¹)
              (truncSet ε R)) ∧
        ContinuousOn (fun q : ℝ × ℝ => B q.1 q.2 F G p) {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} := by
  sorry

/-- Lemma (finite truncations), part 2: independence of representatives. If
`F' = F` and `G' = G` almost everywhere, then there is one common null set `N'`
outside which every finite truncation agrees for `(F', G')` and `(F, G)`. -/
theorem reading_trihilbert_finite_trunc_b (F G F' G' : ℝ × ℝ → ℂ)
    (hF : MemLp F 3 volume) (hG : MemLp G 3 volume)
    (hF' : F' =ᵐ[volume] F) (hG' : G' =ᵐ[volume] G) :
    ∃ N' : Set (ℝ × ℝ), volume N' = 0 ∧
      ∀ p : ℝ × ℝ, p ∉ N' → ∀ ε R : ℝ, 0 < ε → ε < R →
        B ε R F' G' p = B ε R F G p := by
  sorry

/-- Lemma (finite truncations), part 3: the displayed elementary bound
`‖∫_{ε<|t|<R} |F(x+t,y) G(x,y+t)| dt/|t|‖_{3/2} ≤ 2 log(R/ε) ‖F‖_3 ‖G‖_3`.
Here `‖·‖_{3/2}` is `lpNorm32` and `‖F‖_3` is `eLpNorm F 3 volume`. -/
theorem reading_trihilbert_finite_trunc_c (F G : ℝ × ℝ → ℂ)
    (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    ∀ ε R : ℝ, 0 < ε → ε < R →
      lpNorm32 (fun z : ℝ × ℝ => ENNReal.ofReal
          (∫ t in truncSet ε R, ‖F (z.1 + t, z.2) * G (z.1, z.2 + t)‖ * |t|⁻¹))
        ≤ ENNReal.ofReal (2 * Real.log (R / ε)) * eLpNorm F 3 volume * eLpNorm G 3 volume := by
  sorry

/-- Measurability, stated in the introduction: for `L^3` inputs the supremum
`B_*(F,G)` is measurable. -/
theorem reading_trihilbert_bstar_measurable (F G : ℝ × ℝ → ℂ)
    (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    Measurable (Bstar F G) := by
  sorry

/-- Theorem 1.1. There is an absolute constant `C` such that for every pair of
complex functions `F, G ∈ L^3(ℝ²)`, `‖B_*(F,G)‖_{L^{3/2}} ≤ C ‖F‖_3 ‖G‖_3`, where the
supremum in `B_*` runs over both finite hard truncation endpoints. -/
theorem reading_trihilbert_thm1_1 :
    ∃ C : ℝ≥0, ∀ F G : ℝ × ℝ → ℂ, MemLp F 3 volume → MemLp G 3 volume →
      lpNorm32 (Bstar F G) ≤ (C : ℝ≥0∞) * eLpNorm F 3 volume * eLpNorm G 3 volume := by
  sorry

/-- Joint principal value (text: "It also gives the joint principal value ... almost
everywhere and in `L^{3/2}`, with the same norm bound"). For `F, G ∈ L^3(ℝ²)` there
is a function `Bl` such that, as `ε ↓ 0` and `R ↑ ∞` jointly:
`B_{ε,R}(F,G) → Bl` almost everywhere, and `B_{ε,R}(F,G) → Bl` in `L^{3/2}`.
The limit satisfies the same norm bound as `B_*`, with the same absolute constant
`C` as Theorem 1.1. The filter on pairs is `(𝓝[>] 0) ×ˢ atTop`. -/
theorem reading_trihilbert_joint_pv :
    ∃ C : ℝ≥0, ∀ F G : ℝ × ℝ → ℂ, MemLp F 3 volume → MemLp G 3 volume →
      ∃ Bl : ℝ × ℝ → ℂ,
        (∀ᵐ p ∂volume,
          Tendsto (fun q : ℝ × ℝ => B q.1 q.2 F G p)
            (((nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (atTop : Filter ℝ))) (nhds (Bl p))) ∧
        Tendsto (fun q : ℝ × ℝ =>
            eLpNorm (fun p : ℝ × ℝ => B q.1 q.2 F G p - Bl p) (3 / 2 : ℝ≥0∞) volume)
          (((nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (atTop : Filter ℝ))) (nhds 0) ∧
        lpNorm32 (fun p : ℝ × ℝ => ENNReal.ofReal ‖Bl p‖)
          ≤ (C : ℝ≥0∞) * eLpNorm F 3 volume * eLpNorm G 3 volume := by
  sorry

/-- The scalar triangular form in symmetric coordinates:
`Λ_{ε,R}(G0,G1,G2) = ∭_{ε<|a+b+c|<R} G0(a,b) G1(b,c) G2(c,a) / (a+b+c) da db dc`.
The triple `(a,b,c)` is written as `q : ℝ × ℝ × ℝ` with `q = (a, (b, c))`. -/
noncomputable def Lam (ε R : ℝ) (G0 G1 G2 : ℝ × ℝ → ℂ) : ℂ :=
  ∫ q in {q : ℝ × ℝ × ℝ | ε < |q.1 + q.2.1 + q.2.2| ∧ |q.1 + q.2.1 + q.2.2| < R},
    G0 (q.1, q.2.1) * G1 (q.2.1, q.2.2) * G2 (q.2.2, q.1) * (q.1 + q.2.1 + q.2.2)⁻¹

/-- Scalar endpoint-uniform bound (as the text states it): there is an absolute
constant `C` such that for all complex `G0, G1, G2 ∈ L^3(ℝ²)` and every
`0 < ε < R`, `|Λ_{ε,R}(G0,G1,G2)| ≤ C ‖G0‖_3 ‖G1‖_3 ‖G2‖_3`. -/
theorem reading_trihilbert_scalar_bound :
    ∃ C : ℝ≥0, ∀ G0 G1 G2 : ℝ × ℝ → ℂ,
      MemLp G0 3 volume → MemLp G1 3 volume → MemLp G2 3 volume →
        ∀ ε R : ℝ, 0 < ε → ε < R →
          ENNReal.ofReal ‖Lam ε R G0 G1 G2‖ ≤
            (C : ℝ≥0∞) * eLpNorm G0 3 volume * eLpNorm G1 3 volume * eLpNorm G2 3 volume := by
  sorry

/-- Scalar joint principal value: for every complex `L^3` triple there is a complex
number `L` such that `Λ_{ε,R}(G0,G1,G2) → L` as `ε ↓ 0` and `R ↑ ∞` jointly. -/
theorem reading_trihilbert_scalar_pv :
    ∀ G0 G1 G2 : ℝ × ℝ → ℂ, MemLp G0 3 volume → MemLp G1 3 volume → MemLp G2 3 volume →
      ∃ L : ℂ, Tendsto (fun q : ℝ × ℝ => Lam q.1 q.2 G0 G1 G2)
        (((nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (atTop : Filter ℝ))) (nhds L) := by
  sorry

end ReaderC

/-
Ambiguities, choices, and what the excerpt does not pin down (trihilbert):

1. Norms. `L^3` is `MemLp _ 3 volume` (hypothesis) and `eLpNorm _ 3 volume` (the
   value). `L^{3/2}` norm of the extended-real-valued `B_*` is `lpNorm32`, the
   lintegral `(∫⁻ f^{3/2})^{2/3}`. It equals the `eLpNorm` formula for exponent
   3/2 (exponents as `ENNReal.rpow`). For joint PV the `L^{3/2}` convergence uses
   `eLpNorm` with exponent `3/2` in `ℝ≥0∞`.

2. Supremum. `B_*` is an iSup over `ε, R` in `ℝ` restricted by `0 < ε` and
   `ε < R`, valued in `ℝ≥0∞`. Unbounded gives `⊤`, not a junk `0`. No real
   `sSup` is used.

3. Bochner integral junk. For `B_{ε,R}` the integrand is integrable for a.e.
   point (Lemma part 1). Where it is not integrable, `∫` is `0` by Lean's
   convention. The text does not say what happens there, so the theorems quantify
   only where the text says a.e. or `L^{3/2}`. The lemma part 1 gives a.e.
   integrability.

4. Measurability. "The supremum is measurable" is stated literally as
   `Measurable (Bstar F G)` (not `AEMeasurable`). Because of the Bochner junk
   value 0 on the non-integrable set, the function is defined everywhere, and
   this literal form may be stronger than the text intends.

5. Truncation set. `{t | ε < |t| ∧ |t| < R}`, with the integrand
   `F(x+t,y) G(x,y+t) t⁻¹`. The point `t = 0` is excluded (`ε > 0`), so `t⁻¹`
   is never used at `0`.

6. Filter for joint limits. "`ε ↓ 0` and `R ↑ ∞`" is the product filter
   `(𝓝[>] 0) ×ˢ atTop` on `(ε, R)`. Its eventual pairs satisfy `ε < R`, so the
   order is not needed in the filter.

7. Null sets. "Almost everywhere" is `∀ᵐ p ∂volume`. Part 1 of the lemma gives a
   null set `N` (the text: "a set of full measure"). The text's "common null
   set" in part 2 is one `N'` for all `ε, R` at once. Part 2 also needs
   `F' =ᵐ F`, `G' =ᵐ G`.

8. Continuity. "Depends continuously on `(ε, R)` in `0 < ε < R < ∞`" is read as
   `ContinuousOn` on `{q | 0 < q.1 ∧ q.1 < q.2}` for the function
   `q ↦ B_{q.1,q.2}(F,G)(p)`. Finiteness of `R` is automatic for real `R`.

9. Displayed bound (part 3). The text's `p = 3/2` is `lpNorm32`. The inner
   integral is the real `∫ ‖F(x+t,y) G(x,y+t)‖ |t|⁻¹`, nonnegative, and the
   outer `ofReal` is exact. `Real.log (R / ε)` is positive since `ε < R`. The
   text writes `\\|F\\|_3`, read as `eLpNorm F 3 volume`.

10. Theorem 1.1 and `C`. The absolute constant is `C : ℝ≥0`, quantified before
    `F, G`. Membership in `L^3` is a hypothesis. The norm bound uses `eLpNorm`
    of the inputs and `lpNorm32` of `B_*`.

11. Joint PV norm bound. The text says the limit has "the same norm bound"
    (the excerpt cites a theorem not included). I read it as the same constant
    `C` as Theorem 1.1, with the bound on `‖Bl‖` in `lpNorm32`. The existence
    of a single `C` for both is a quantifier choice I made.

12. Scalar. `Λ` is the integral over `ℝ × ℝ × ℝ` (with `q = (a, (b, c))`) of the
    displayed integrand over the set `{ε < |a+b+c| < R}`, where `a+b+c ≠ 0`, so
    the division is never by zero there. Lebesgue measure is the product
    `volume` on `ℝ × (ℝ × ℝ)`.

13. Scalar endpoint-uniform bound. The excerpt says "an endpoint-uniform bound by
    C ∏_v ‖G_v‖_3". The constant is not given, so it is an unnamed absolute
    constant; `‖G_v‖_3` is `eLpNorm G_v 3 volume`. The bound is taken for
    `0 < ε < R` and does not pin down the flat or simplex forms or their equal
    optimal constant (Proposition flat-equivalence is not in the excerpt).

14. Scalar joint PV. "A joint scalar principal value for every complex L^3
    triple" is read as: there is a complex number `L` that is the limit of `Λ`
    along `(𝓝[>] 0) ×ˢ atTop`. The excerpt does not say the limit is a
    function of a point, since the scalar form has no spatial variable.

15. What the excerpt does not pin down. It does not give the value of `C`, the
    proof of the joint PV in `L^{3/2}` (Theorem bilinear-pv is cited but not
    included), the flat-simplex equivalence, or the measurability of the
    truncations `B_{ε,R}` for fixed `(ε,R)`.

16. Universe. Everything is in `ℝ`, `ℝ × ℝ`, `ℂ`, and `ℝ≥0∞`. No universe issues.
-/
