import Mathlib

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
