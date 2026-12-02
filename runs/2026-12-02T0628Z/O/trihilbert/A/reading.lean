import Mathlib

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
