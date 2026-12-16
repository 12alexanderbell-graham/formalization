# Writer U: reader B claim 5 at every universe (run 2026-12-16T1827Z, row O175)

File: `/home/claude/formalization/runs/2026-12-16T1827Z/O/curveperiods/closure/ProjBUniv.lean` (namespace
`TargetO.CurveProjBUniv`, imports `Mathlib`, `Readings.CurveB`). It compiles now with one `sorry`: `sigma_univ`.
Replace that `sorry` by a proof. Keep `ReadingSigma`, `reading_of_sigma` and the statement of `sigma_univ` exactly
as they are. You may add lemmas and definitions above `sigma_univ` (and add `import`s only of `Mathlib`).

Rules (as in `runs/2026-12-16T1627Z/O/curveperiods/closure/WRITER_COMMON.md`):
- Lean 4.34.1, Mathlib d13f23b. Elaborate with
  `PIN=/home/claude/pin /home/claude/formalization/scripts/external/writer_check.sh check /home/claude/w <absolute path>`
  (prints errors and `#print axioms`, then `exit N`; at most two elaborations at once; it may wait). Never run `lean`
  or `lake` directly, never `mk`, never write into `/home/claude/w`. Work on a copy in
  `/tmp/claude-0/wu/` while iterating if you like; put the final text in the file above.
- `autoImplicit false`. No `sorry`, `axiom`, `native_decide`, `admit` in the final file. Report the final
  `#print axioms` lines (standard: propext, Classical.choice, Quot.sound).
- If a step is false as stated, stop and report exactly why. Do not change the statements.
- Time box: 60 minutes. Then leave the file compiling, with `sorry` only inside named lemmas you believe true, and
  report them.

## Plan (check each step against the definitions)

Prove first, universe-generally,
```lean
theorem sigma_of_equiv {K : Type*} {K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']
    (e : K ≃+* K') (h : ReadingSigma K') : ReadingSigma K
```
then `sigma_univ`: `let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift`, `let e : K ≃+* ι.fieldRange := ι.equivFieldRange.toRingEquiv`,
`let _ : NumberField ι.fieldRange := NumberField.of_ringEquiv _ _ e`, `exact sigma_of_equiv e (h _)` (this is
exactly how `smallModel_all` in `runs/2026-12-16T1027Z/O/heckeuniv/HeckeUniv.lean` lines 441-446 does it).

For `sigma_of_equiv`:
1. **Infinite places.** `φ : InfinitePlace K ≃ InfinitePlace K'`, `φ w := w.comap e.symm.toRingHom`, inverse
   `w' ↦ w'.comap e.toRingHom` (Mathlib `InfinitePlace.comap`, `comap_comp`, `comap_apply`, ext by
   `InfinitePlace.ext`). `(φ w) (e x) = w x`. `mult (φ w) = mult w` from `InfinitePlace.isReal_comap_iff`
   (`mult` is `if IsReal then 1 else 2`; `InfinitePlace.mult` unfolds, or use `mult_isReal`/`mult_isComplex`).
2. **Finite places.** `ψ : FinitePlace K ≃ FinitePlace K'` as
   `FinitePlace.equivHeightOneSpectrum.trans ((hsEquiv (RingOfIntegers.mapRingEquiv e)).trans FinitePlace.equivHeightOneSpectrum.symm)`
   with `(ψ w) (e x) = w x`. Copy `hsMap`, `hsEquiv`, `hsMap_symm_hsMap`, `hsMap_hsMap_symm`, `card_quot` from
   `runs/2026-12-16T0827Z/O/heckeartin/closure/ArtinUniv.lean` (lines 58-104) and `mem_pow_hsMap`, `exp_eq_of_le_iff`,
   `intValuation_hsMap`, `valuation_hsMap`, `absNorm_hsMap` from `runs/2026-12-16T1027Z/O/heckeuniv/HeckeUniv.lean`
   (lines 60-106 and 406-411) into this file (do not import those modules: they import another challenge).
   Then `FinitePlace.equivHeightOneSpectrum_symm_apply`, `FinitePlace.norm_embedding`,
   `HeightOneSpectrum.adicAbv_def` (`adicAbv K v x = toNNReal (absNorm_ne_zero v) (v.valuation K x)`) with
   `valuation_hsMap` and `absNorm_hsMap` give the evaluation lemma (the `toNNReal` base is the absolute norm; rewrite
   it with `absNorm_hsMap`, careful with dependent `absNorm_ne_zero` proofs: `congr`/`simp_rw` or state a lemma
   `toNNReal h₁ a = toNNReal h₂ a` for equal bases).
3. **`finrank ℚ K = finrank ℚ K'`**: `e.toRatAlgHom` / `AlgEquiv.ofRingEquiv` with `map_ratCast`, then
   `LinearEquiv.finrank_eq`.
4. **Data for `K'`** from data for `K`: `σ' v' := (σ (φ.symm v')).comp e.symm.toRingHom` (norm: `hσ` then the
   evaluation lemma of 1); `A' v' := A (φ.symm v')` (`hAreal` through `isReal_comap_iff`); `Sf' := Sf.map ψ.toEmbedding`;
   `B' w' := B (ψ.symm w')`; `ι' := ι.comp e.symm.toRingHom`; `abv' w' := abv (ψ.symm w')` (`habv'` from `habv` at
   `ψ.symm w'`, `a := e.symm a'`, the evaluation lemma of 2 and 3). Apply `h`, get `T'`.
5. **Subspaces back**: `T := T'.image (fun t' => comapE t')` where `comapE t' : Submodule K (Fin n → K)` has carrier
   `{x | (fun j => e (x j)) ∈ t'}` (closed under `+`, `0`, `c • x` since `e (c * x j) = e c * e (x j)`). Proper:
   `x' ∈ t'` for every `x'` by taking `x := fun j => e.symm (x' j)`.
6. **The inequality** at `x ≠ 0`, `x' := fun j => e (x j) ≠ 0`: show reader B's left side at `(K, x)` equals the
   one at `(K', x')` and `absHeight K x = absHeight K' x'`. Infinite product: `Fintype.prod_equiv φ` (terms match by
   1 and 3); finite product: `Finset.prod_map`; `relHeight`: `Fintype.prod_equiv φ` and `finprod_comp_equiv ψ`
   (Mathlib `finprod_comp_equiv (e : α ≃ β) : ∏ᶠ i, f (e i) = ∏ᶠ i', f i'`). `relHeight`, `absHeight` are reader
   B's definitions in `runs/2026-12-16T1227Z/O/curveperiods/B/reading.lean` lines 146-153.
