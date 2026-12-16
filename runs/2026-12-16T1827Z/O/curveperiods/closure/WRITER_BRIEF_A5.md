# Writers A1, A2, A3: reader A claim 5 (projective subspace) (run 2026-12-16T1827Z, row O175)

Common rules: as in `runs/2026-12-16T1627Z/O/curveperiods/closure/WRITER_COMMON.md`, with these compiled modules in
`/home/claude/w`: `Readings.CurveA`, `Readings.CurveB`, `ComparatorChallenges.CurvePeriodSubspace`,
`Closure.CurveSubspaceA` (has `TargetO.CurveSubspaceA.F_le : ReaderCurveA.F ≤ curvePeriodField`),
`OAI.NumberTheory.Transcendence.Arith.Place.{Defs,Value,Padic}` (OpenAI's own library, sources under
`/home/claude/ext/oai/lean/OAI/NumberTheory/Transcendence/Arith/Place/`), and the skeletons `Closure.CurveLocalA`,
`Closure.CurveHeightA` (statements fixed, proofs `sorry`). Check a file with
`PIN=/home/claude/pin /home/claude/formalization/scripts/external/writer_check.sh check /home/claude/w <absolute path>`.
Never run `lean`/`lake`/`mk` directly, never write into `/home/claude/w`, no git. Keep every given statement exactly.
Mathlib source: `/home/claude/pin/.lake/packages/mathlib` (grep for exact names). Reader A:
`runs/2026-12-16T1227Z/O/curveperiods/A/reading.lean` (definitions `finLocalDeg`, `Induces`, `infAbs`, `finAbs`,
`height`, lines 119-206). Frozen: `/home/claude/ext/oai/lean/ComparatorChallenges/CurvePeriodSubspace.lean`.
Time box 70 minutes each; then leave the file compiling with `sorry` only in named lemmas you believe true, and report.
Report: file path, final check output (`#print axioms` lines, exit code), one paragraph.

## A1: `runs/2026-12-16T1827Z/O/curveperiods/closure/LocalA.lean` (three `sorry`s)
Let `P := OAI.NumberTheory.Transcendence.Arith.PPlace.ofHom (q : ℕ) σ` (`PPlace K p` is a subtype of
`FinPlace K = HeightOneSpectrum (𝓞 K)` with `resPrime = p`; read `Place/Defs.lean` for `PPlace`, `FinPlace.resPrime`,
`FinPlace.e/f/deg`, `FinPlace.mathlib`, `FinPlace.abv`, `abv_pow_deg`, `FinPlace.abv_lt_one_iff`).
1. `P.val = v`: `HeightOneSpectrum.ext` + `Ideal.ext`: for `x : 𝓞 K`, `x ∈ P.val.asIdeal ↔ P.val.abv x < 1`
   (`abv_lt_one_iff`) `↔ ‖σ x‖ < 1` (`PPlace.abv_ofHom`) `↔ x ∈ v.asIdeal` (`h`).
2. `induces_prime`: `primeBelow v` and `FinPlace.resPrime v` are both `⟨Ideal.absNorm (v.asIdeal.under ℤ), _⟩`;
   `P.prop : P.val.resPrime = q` (check the exact form of the subtype), rewrite with 1.
3. `induces_norm`: `‖σ x‖ = P.val.abv x`; `abv_pow_deg : v.abv x ^ v.deg = v.mathlib x`, `mathlib v =
   FinitePlace.equivHeightOneSpectrum.symm v`; `localDegree v = v.deg` by unfolding (both
   `ramificationIdx ℤ * inertiaDeg ℤ`); `finiteAbs v x = (…symm v) x ^ (localDegree v : ℝ)⁻¹` (rpow): take the
   `deg`-th root (`Real.rpow_natCast`, `Real.pow_rpow_inv_natCast` or `Real.rpow_inv_natCast_pow`, nonneg).
4. `induces_deg`: `PPlace.finrank : finrank ℚ_[p] v.place.Completion = v.val.deg` and
   `PPlace.extension σ (rfl-ish : ofHom p σ = P) : P.place.Completion →ₐ[ℚ_[p]] PadicAlgCl p` (isometric:
   `PPlace.norm_algHom`, injective). Show `(extension).range` (as an `IntermediateField`/subalgebra) equals
   `IntermediateField.adjoin ℚ_[q] (Set.range σ)`: `⊇` the range is a ℚ_q-subalgebra of a field, finite-dimensional,
   hence a field, containing `σ K` (`extension_apply`); `⊆` the image of `K` is dense in the completion
   (`UniformSpace.Completion.denseRange_coe` or the `algebraMap`-dense lemma in `Place/Defs.lean`,
   `denseRange_algebraMap`), the extension is continuous (`PPlace.continuous_algHom`), and the adjoin is
   finite-dimensional over ℚ_q hence closed (`Submodule.closed_of_finiteDimensional` /
   `IntermediateField` version), so the range lies in its closure = itself. Then
   `finLocalDeg K σ = finrank (adjoin) = finrank (range) = finrank (Completion)` (`AlgEquiv.ofInjective`,
   `LinearEquiv.finrank_eq`) `= P.val.deg = v.deg = localDegree v`.

## A2: `runs/2026-12-16T1827Z/O/curveperiods/closure/HeightA.lean` (three `sorry`s)
1. `height_eq_exp`: as `exp_logHeight` in `runs/2026-12-16T1627Z/O/curveperiods/closure/ProjB.lean` (lines 103-200,
   read it and adapt: `finsum_sum_elim`, `sup_mulSupport_finite`, finite support of the finite-place terms for
   `x ≠ 0`, log of products). Reader A's finite product runs over `HeightOneSpectrum (𝓞 K)` with
   `NumberField.HeightOneSpectrum.adicAbv K v`; the frozen one over `FinitePrime K` (= `HeightOneSpectrum (𝓞 K)`) with
   `finiteAbs v = (FinitePlace.equivHeightOneSpectrum.symm v) ^ (localDegree v)⁻¹` and
   `(FinitePlace.equivHeightOneSpectrum.symm v) y = adicAbv K v y` (`FinitePlace.equivHeightOneSpectrum_symm_apply`,
   `FinitePlace.norm_embedding`). Reader A's infinite factor is `(⨆ i, w (x i)) ^ (w.mult : ℝ)` (rpow).
2. `one_le_height`: reader A's `height K x = (Height.mulHeight x) ^ (1 / [K:ℚ])` via Mathlib
   `NumberField.mulHeight_eq` (Height/NumberField.lean line 128; reindex the finprod along
   `FinitePlace.equivHeightOneSpectrum` with `finprod_comp_equiv`), then `Height.one_le_mulHeight` and
   `Real.one_le_rpow`.
3. `height_one_finite`: for `x ≠ 0` pick `i` with `x i ≠ 0`, `y := (x i)⁻¹ • x` (`y i = 1`,
   `Height.mulHeight_smul_eq_mulHeight`), for each `j` `mulHeight₁ (y j) = mulHeight ![y j, 1]`
   (`Height.mulHeight₁_eq_mulHeight`) `≤ mulHeight y` (`Height.mulHeight_comp_le` with `![j, i]`) `≤ 1`; so `y` lies in
   the finite set `{y | ∀ j, y j ∈ {z | mulHeight₁ z ≤ 1}}` (`NumberField.finite_setOfPred_mulHeight₁_le`, `Set.Finite.pi`
   or `Set.finite_univ_pi`); `T₀ := ` the image of that finite set under `fun y => K ∙ y` (`Submodule.span K {y}`), filtered
   to proper ones or shown proper: a line is `≠ ⊤` since `finrank (Fin n → K) = n ≥ 2` (`finrank_span_singleton` ≤ 1).
   `x = x i • y ∈ span {y}`.

## A3: `runs/2026-12-16T1827Z/O/curveperiods/closure/ProjA.lean` (one `sorry`: `proj_closes_A`)
Assemble against the skeletons (their statements are fixed; their proofs arrive from A1/A2 while you work).
Given reader A's data: `S : Finset (HeightOneSpectrum (𝓞 K))`, `p v`, `σ v` with `hσ : ∀ v ∈ S, Induces K v (σ v)`.
1. Frozen `S' := S` (as `Finset (FinitePrime K)`; `FinitePrime K` should be `HeightOneSpectrum (𝓞 K)`, check).
   For `v ∈ S`, `hq v : p v = primeBelow v` (`induces_prime`). Frozen `τ v : K →+* PadicAlgCl (primeBelow v)`
   and `B v` over `PadicAlgCl (primeBelow v)`: transport `σ v`, `Lf v` along `hq v` with a lemma proved by
   `subst` on variables, e.g. `castHom {a b : Nat.Primes} (h : a = b) : PadicAlgCl a →+* PadicAlgCl b` isometric
   (`‖castHom h y‖ = ‖y‖`), sending algebraic elements to algebraic ones and linearly independent rows to linearly
   independent rows (`li_map`-style: determinant, as `li_map` in `runs/2026-12-16T1627Z/O/curveperiods/closure/ProjB.lean`
   lines 239-246, copy it). `hτ` from `induces_norm`.
2. Infinite places: frozen `σ := σinf`, `hσ` from `hσinf w : InfinitePlace.mk (σinf w) = w` and
   `InfinitePlace.apply`/`mk` (`(mk φ) x = ‖φ x‖`); `A := Linf` (as `Matrix`; `.row` is the function), `hA` from
   `TargetO.CurveSubspaceA.F_le`.
3. Apply the frozen statement with `ε / 2`, get `U`. Get `T₀` from `height_one_finite n hn`. `T := U ∪ T₀`.
4. For `x ≠ 0` with reader A's LHS `≤ height K x ^ (-n - ε)`: if `height K x ≤ 1`, use `T₀`. Else `height > 1`, so
   `height^(-n-ε) < height^(-n-ε/2) = exp (-(n + ε/2) * logHeight x)` (`height_eq_exp`, `Real.rpow_lt_rpow_of_exponent_lt`),
   and reader A's LHS equals the frozen LHS: infinite factor: `infAbs K w y = ‖y‖^(mult/D)`, sup over `k` of
   `infAbs (σinf w (x k))` is `(⨆ k, w (x k))^(mult/D)` (rpow commutes with `⨆` on nonneg finite families: `iSup_rpow`
   in ProjB.lean lines 22-33, copy); finite factor: `finAbs K (σ v) y = ‖y‖^(finLocalDeg/D)` with
   `finLocalDeg = localDegree v` (`induces_deg`) and `‖σ v (x k)‖ = finiteAbs v (x k)`; `∑ j, Lf v i j * σ v (x j)`
   is the frozen `mulVec` entry after the cast. Then the frozen conclusion gives `W ∈ U`.
