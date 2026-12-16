# Writer C5: a Lean refutation of reader C's claim 5 (run 2026-12-16T1827Z, row O175)

Rules: the "Common rules" of `runs/2026-12-16T1827Z/O/curveperiods/closure/WRITER_BRIEF_A5.md` (compiled modules in
`/home/claude/w` now also include `Readings.CurveC`). File:
`/home/claude/formalization/runs/2026-12-16T1827Z/O/curveperiods/closure/RefuteC5.lean`; replace the `sorry` of
`reading_C5_false : ¬ (type_of% @ReaderCurveC.reading_subspace_projective)` by a proof; keep the statement. Reader C:
`runs/2026-12-16T1227Z/O/curveperiods/C/reading.lean` lines 100 (`fieldF : Subfield ℂ`), 137-170 (`padicAbs`, `finAbs`,
`localDeg`, `SelectedFinitePlace`, `heightRel`), 216-238 (claim 5). OpenAI's place library (compiled):
`/home/claude/ext/oai/lean/OAI/NumberTheory/Transcendence/Arith/Place/{Defs,Padic}.lean` (`FinPlace K =
HeightOneSpectrum (𝓞 K)`, `FinPlace.resPrime/e/f/deg/abv/mathlib`, `abv_pow_deg`, `PPlace K p`, `PPlace.ofHom`,
`abv_ofHom`, `ofHom_eq_iff`, `card_fiber`). Time box 80 minutes; then leave it compiling with `sorry` only inside
named lemmas you believe true, and report them.

The counterexample (check each step against the definitions; if one is false, stop and report):
1. `K` a quadratic number field with Lean instances (e.g. `CyclotomicField 3 ℚ`, finrank 2 via
   `IsCyclotomicExtension.finrank` + `Polynomial.cyclotomic.irreducible_rat`; or any other you can get finrank 2 for).
2. A place `v` with `v.deg ≥ 2`: `NumberField.exists_not_isUnramifiedAt_int` (Mathlib
   `NumberTheory/NumberField/ExistsRamified.lean`, with `𝒪 := 𝓞 K`) gives a maximal `P` with `¬ IsUnramifiedAt ℤ P`;
   `Algebra.isUnramifiedAt_iff_of_isDedekindDomain` (RamificationInertia/Unramified.lean line 94; check its form) plus
   finite (perfect) residue fields give `ramificationIdx ≠ 1`, so `e ≥ 2` and `deg = e·f ≥ 2`. Let `p := v.resPrime`,
   `V : PPlace K p := ⟨v, rfl⟩` (check the subtype's predicate).
3. Two embeddings: `card_fiber (PadicAlgCl p) : Nat.card {σ : K →+* PadicAlgCl p // ofHom p σ = V} = V.val.deg ≥ 2`, so
   `ι₁ ≠ ι₂` with `ofHom p ιₖ = V`.
4. For any `ι` with `ofHom p ι = V`: `localDeg K p ι = v.deg` (the set in `localDeg` is `{τ | ofHom p τ = V}` by
   `ofHom_eq_iff` and `abv_ofHom`; `Set.ncard` is `Nat.card` of the subtype) and `link`:
   `finAbs K v x = ‖ι x‖ ^ v.deg` (`finAbs K v x = adicAbv K v x = FinPlace.mathlib v x` by unfolding: for `x ≠ 0`,
   `toNNReal` of `exp n` is `N^n` and `WithZero.log (exp n) = n`; then `abv_pow_deg`, `abv_ofHom`).
   Two selections `s₁ ≠ s₂` (different `ι`), `S := {s₁, s₂}`.
5. Data: `n = 2`, `Bw w := 1`, `Bs s := 1` (identity: entries `0, 1 ∈ fieldF`, `det = 1`, algebraic), `ε = 1/2`.
   Let the claim give `V'`. For `x_k := ![1, (p : K)^k]`, `k ≥ 1`: infinite part
   `∏_w p^{-k·mult w} = p^{-2k}` (`InfinitePlace.sum_mult_eq` or `NumberField.InfinitePlace.prod_...`: `∑ mult = 2`),
   finite part `(p^{-k·deg})² ≤ p^{-4k}` (`‖ι (p^k)‖ = p^{-k}`: `map_pow`, `map_natCast`, the norm of `p` in `PadicAlgCl p`
   is `p⁻¹`; `⨆_j finAbs v (x_k j) = 1` since `finAbs v 1 = 1` and `finAbs v (p^k) ≤ 1`), `heightRel K x_k = p^{2k}`
   (finite factors all `1`: `finAbs w 1 = 1`, `finAbs w (p^k) ≤ 1` for every `w`), right side `(p^{2k})^{-5/2} = p^{-5k}`;
   `p^{-6k} < p^{-5k}`. So every `x_k` is a nonzero solution.
6. Contradiction: choose `W k ∈ V'` with `x_k ∈ W k`; `V'` finite, `k` ranges over infinitely many values, so
   `W k = W l` for some `k ≠ l` (`Finite.exists_ne_map_eq_of_infinite`); `x_k, x_l` are linearly independent in `K²`
   (`p^k ≠ p^l`), so `W k` has finrank 2 = finrank `(Fin 2 → K)`, so `W k = ⊤` (`Submodule.eq_top_of_finrank_eq`),
   contradicting properness.
