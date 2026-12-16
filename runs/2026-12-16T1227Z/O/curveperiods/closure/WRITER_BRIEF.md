# Writer brief, round 9 closures for reader A (run 2026-12-16T1227Z)

Goal: prove that OpenAI's frozen statements imply reader A's readings (frozen ⇒ reading), with standard axioms only
(no `sorry`, `axiom`, `native_decide`). You may read everything: the frozen challenges
`/home/claude/w9/ComparatorChallenges/CurvePeriodApproximation.lean` and `CurvePeriodSubspace.lean`, the reading
`/home/claude/w9/Readings/CurveA.lean` (= `runs/2026-12-16T1227Z/O/curveperiods/A/reading.lean`), Mathlib at
`/home/claude/pin/.lake/packages/mathlib`, and the earlier closure
`runs/2026-12-16T0427Z/O/consts/closure/PiApprox.lean` (same frozen notions for π: copy its auxiliary lemmas
`supNorm_le_natCast_iff`, `coord_le_norm`, `exists_coord_ge`, `iSup_le_norm`, `norm_round_le_iSup`, … and its
proof patterns `poly_closes_A`, `sim_closes_A`; its reader A used `ℕ`-valued H like ours). Check with
`/home/claude/w9/check.sh <absolute file>` (serialized by flock; 2-5 min). Do not edit the readings or challenges.
If a target statement is false, stop and reply with why.

The two challenges both declare `OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField`, so they cannot be
imported together: two files.

## File 1: `runs/2026-12-16T1227Z/O/curveperiods/closure/ApproxA.lean`
Header: `import Mathlib`, `import Readings.CurveA`, `import ComparatorChallenges.CurvePeriodApproximation`;
`namespace TargetO.CurveApproxA`. Targets, exactly in this form:

    theorem F_le : ReaderCurveA.F ≤ OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField
    theorem irr_closes_A (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent) :
        type_of% @ReaderCurveA.reading_irrationality_exponent
    theorem poly_closes_A (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation) :
        type_of% @ReaderCurveA.reading_polynomial_approximation
    theorem sim_closes_A (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation) :
        type_of% @ReaderCurveA.reading_simultaneous_approximation

Plan:
1. `F_le`: `IntermediateField.adjoin_le_iff` (both are `IntermediateField (algebraicClosure ℚ ℂ) ℂ`; `ReaderCurveA.Qbar`
   is an abbrev for `algebraicClosure ℚ ℂ`), then for z in `ReaderCurveA.curvePeriods` give the frozen witness:
   `A := X.A` with its instances, `c := γ.γ`; `rankAtStalk … = 1` by `funext X.relDimOne`; continuity from
   `γ.contDiff a |>.continuousOn`; the subdivision `n := 1`, `t := fun i => (i : ℝ)`; endpoints from
   `IsAlgebraicPoint`; the word `l := w.reverse.map (fun p => [p])`. Key lemma by induction on `v`:
   `ReaderCurveA.iterRev X γ v s = OAI…iteratedIntegral (fun s => γ s) (v.map (fun p => [p])) s` for all s
   (unfold both; `List.map_cons`, `List.sum_cons`, `List.sum_nil`, `add_zero`, `mul_comm` under
   `intervalIntegral.integral_congr` or `congr 1; funext`). Reader A's `iteratedIntegral X γ w = iterRev X γ w.reverse 1`.
   Then `subset_adjoin`.
2. `irr_closes_A`: from `F_le`, the frozen hypothesis gives `⨆ w, ⨆ (_ : P w), (w : EReal) = 2` with
   `P w := ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < n ^ (-w)`. Reader A's value is
   `sSup ((↑) '' {μ | {r : ℚ | |x - r| < r.den ^ (-μ)}.Infinite})`. Prove the two index sets equal for irrational x:
   `{μ | Q μ} = {w | P w}` where `Q μ := {r : ℚ | |x - r| < (r.den:ℝ) ^ (-μ)}.Infinite`, then rewrite
   `⨆ w, ⨆ (_ : P w), (w:EReal)` as `sSup ((↑) '' {w | P w})` (`sSup_image'`, `iSup_subtype'` or `sSup_eq_iSup'`).
   - μ ≤ 0: both hold. P: for every n ≥ 1, m := ⌊x n⌋ gives `|x - m/n| < 1 ≤ n^(-μ)` and `x ≠ m/n` (irrational);
     so `Frequently` from `Eventually` (`eventually_ge_atTop 1`, `Eventually.frequently`). Q: the rationals in an
     open interval `(a, b) ⊆ (x - 1, x)` with rational a < b (`exists_rat_btwn` twice) form an infinite set
     (`Set.Ioo_infinite` in ℚ) inside Q's set, since `den ^ (-μ) ≥ 1` (`Real.one_le_rpow_of_pos_of_le_one_of_nonpos`
     or `Real.one_le_rpow`).
   - μ > 0, Q ⇒ P: an infinite set of rationals in a bounded window has unbounded denominators (only finitely many
     rationals with `den ≤ D` and `|x - r| < 1`), so for every N there is r in the set with `r.den ≥ N`; take
     `n := r.den`, `m := r.num` (`Rat.cast_def`/`Rat.num_div_den`), `x ≠ r` by irrationality. Use
     `Nat.frequently_atTop_iff_infinite` or `frequently_atTop`.
   - μ > 0, P ⇒ Q: the map n ↦ (m/n : ℚ) over the frequent n; `den (m/n) ≤ n` (`Rat.den_div_le`-type lemma, or
     `Rat.den_dvd`), so `|x - r| < n^(-μ) ≤ den^(-μ)` (`Real.rpow_le_rpow_of_exponent_nonpos` /
     `rpow_le_rpow_of_nonpos`). Infinitely many distinct r: if the set were finite, some fixed r would satisfy
     `|x - r| < n^(-μ)` for infinitely many n, hence `x = r` (`n^(-μ) → 0`, `tendsto_rpow_neg_atTop`), contradicting
     irrationality. A cleaner route: show for every finite set of rationals T there is a frequent n whose fraction
     is outside T (the minimal distance from x to T is positive).
3. `poly_closes_A`, `sim_closes_A`: as `poly_closes_A`/`sim_closes_A` of PiApprox.lean with π replaced by x and
   the membership hypothesis passed through `F_le`. Reader A's `polyMin`/`simErr` are `sInf`s over sets of values,
   not images: adapt with `le_csInf`/`csInf_le` (nonempty for H ≥ 1 by `P = 1` resp. `q = 1`; bounded below by 0).
   `distToInt y = |y - round y|`; `round_le` gives `|y - round y| ≤ |y - z|`. The frozen exponent is
   `-(1 / (d:ℝ)) - ε`, the reading's `-1 / (d:ℝ) - ε` (`neg_div`).

## File 2: `runs/2026-12-16T1227Z/O/curveperiods/closure/SubspaceA.lean`
Header: `import Mathlib`, `import Readings.CurveA`, `import ComparatorChallenges.CurvePeriodSubspace`;
`namespace TargetO.CurveSubspaceA`. Targets:

    theorem F_le : ReaderCurveA.F ≤ OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField
    theorem subint_closes_A (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace) :
        type_of% @ReaderCurveA.reading_subspace_integer

Plan: copy `F_le` from file 1 (the frozen definitions are identical text). For `subint_closes_A`: apply `h` with
`d := Fin n`, `A := Matrix.of Linf` (`Matrix.row A = A`, Mathlib `Matrix.row` at `LinearAlgebra/Matrix/Defs.lean:599`),
`B := fun p : S => Matrix.of (Lp p.val)`, the hypotheses from the reading's (`p.2 : p.val ∈ S`), membership via
`F_le`. Then match the inequality: `Matrix.mulVec A (fun j => (x j : ℂ)) i = ∑ j, A i j * x j` (`Matrix.mulVec`,
`dotProduct`), `∏ p : S, f p = ∏ p ∈ S, f p` (`Finset.prod_coe_sort`), and `‖x‖ = intSupNorm x` for `x : Fin n → ℤ`
(`Pi.norm_def`, `Int.norm_eq_abs`; or prove `‖x‖ = ⨆ i, |(x i : ℝ)|` via `pi_norm_le_iff_of_nonneg` and
`norm_le_pi_norm` with `ciSup_le`/`le_ciSup`). The conclusion types are identical
(`Finset (Submodule ℚ (Fin n → ℚ))`). The frozen hypothesis is `≤ ‖x‖ ^ (-ε)` like the reading.

Reply with both file paths, the check output of each (`exit 0`, no `sorry` warning) and `#print axioms` of each
target (add `#print axioms` lines at the end of the files, then remove them before replying).
