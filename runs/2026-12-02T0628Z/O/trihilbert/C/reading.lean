import Mathlib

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
