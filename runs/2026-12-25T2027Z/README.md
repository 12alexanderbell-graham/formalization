# Run 2026-12-25T2027Z

Scheduled. Started 20:27Z under run 2026-12-25T1827Z's live `LOCK` (heartbeat 20:15Z, start 18:27Z: live by 48.4 and
the 40-minute heartbeat rule), so it began as auditor in its own folder; run 1827Z released `LOCK` at 20:50Z and this
run took it at 20:51Z (no `EXTERNAL_LOCK`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface reader B): piece (u5) of the universe route, the surface
hypotheses, is done: reader B's hypotheses at every universe now give, machine-checked, a lowering to universe 0 that
satisfies the three hypotheses of OpenAI's frozen theorems.

**What a scientist can now trust without checking, that they could not before:** that reader B's surface hypotheses
at ANY universe `u` (a finite field `k`, `f : X ⟶ Spec k` smooth of relative dimension 2, a closed immersion
`X ⟶ ℙⁿ_k` over `k`) give a finite field `k₀ : Type`, `c : k₀ ≃+* k`, `X₀ : Scheme.{0}`, `f₀ : X₀ ⟶ Spec k₀` and
`lift X₀ ≅ X` over `c`, with `f₀` smooth of relative dimension 2, **`Smooth f₀`, OpenAI's `Projective f₀` and
`krullDim X₀ ≤ 2`**: exactly the hypotheses of `Comparator.tate_divisors_surface(_integral)`
(**`reader_lower`**, `O/tate/universe/TestSurface.lean`, module `Closure.UnivReaderLower`, compiled at OpenAI's pin
against OpenAI's library and reader B's own `PP`, `PPstr`, `IsProjectiveOver`; run 2026-12-23T2227Z's `SurfaceBridge`
at every universe, up to the lowering). With it, general tools that any outside result over schemes can use:

* **`UnivProjLift.projLiftIso`**: `Proj ℬ ≅ schemeLift (Proj 𝒜)` for mutually inverse graded ring maps between a graded
  ring in universe `v` and one in `max v w` (`Proj` along the universe lift; Mathlib has no change of universe for
  `Proj`, and its `Proj.map` is universe-monomorphic; built from Mathlib's universe-polymorphic `comap`,
  `comapStructureSheaf`);
* **`UnivProjProd.isClosedImmersion_h`**: `Proj R[x] ⟶ Spec R ⨯ Proj Z[x]` is a closed immersion for any ring map
  `Z → R` in any universe (run 2026-12-23T2227Z's `TateBProj` at `ℤ`, universe 0, generalized; the proof unchanged);
* **`UnivProjectiveLower.projective_lower`**, `liftProd` (the universe lift of schemes preserves binary products);
* **`UnivSurfaceLower.lower_surface`**; **`UnivAlgClosureLower.autE`** (`Aut_k(K) ≃* Aut_{k₀}(k̄₀)` along
  `c`, the `K`-part of the lowering).

Axioms `[propext, Classical.choice, Quot.sound]` for every declaration (`O/tate/universe/axioms.txt`); local compile at
OpenAI's pin (toolchain v4.34.1, Mathlib d13f23b7).

**Weakest unchecked step behind it:** the CI compile of this run's modules at the pin (coverage-only **51848196051** at
69d736b6, line O-tatediv-b; the last module, `UnivAlgClosureLower`, joined the line after that dispatch), and, for the
Tate claims at every universe, the rest of (u4) (`gmMap`, `muMap` along the lift, then `Xbar`, `Tl`, `Pic`, `cl`,
`clZ`, `clQ`, `gal`) and the final assembly.

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head; `add_repo` is not a tool of this session; `start_run.sh` moved
the stale local `main` to origin/main). Lean: elan by `start_run.sh`; pin environment `/home/claude/ext/pin` by
`pin_env.sh` from a two-file directory (toolchain v4.34.1, Mathlib d13f23b723b8, the tag of the repository's own
Mathlib clone; about 4 minutes). FFUniv's Mathlib-only modules compiled locally with `chain_build.sh`; the O-tatediv-b
build of run 51822864759 fetched with `fetch_build.sh` (1 GB, 90 s) for `TestSurface.lean`. 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51845182014** (0d849d51, run 1827Z's `UnivKappaGen`, `UnivKappaLift`): running at the end of this
   run (see the final records line in `CHANGELOG.md` if read later in the run).
2. Coverage-only **51848196051** (69d736b6, O-tatediv-b with this run's `UnivProjLift`, `UnivProjProd`,
   `UnivProjectiveLower`, `UnivSurfaceLower`, `UnivReaderLower` and FFUniv's `FiniteTypeULift`, `SeparatedULift`,
   `SmoothULift`): dispatched 21:05Z; expect every module standard axioms, **`COVERAGE 0/2`**.

## Work: piece (u5) of reader B's universe route (`O/tate/universe/`)

Sized first: the obvious route lowers reader B's `IsProjectiveOver` itself, which needs `ℙⁿ_k ≅ lift ℙⁿ_{k₀}` AND the
square `projLiftIso ≫ lift PPstr₀ = PPstr ≫ specLiftIso c` (a computation of global sections through
`Proj.toSpecZero`'s definition, not in Mathlib's API). The universe-0 closure never uses reader B's projectivity
except to produce OpenAI's `Projective` (`TateBClose.closure_integral` takes it as an unused argument), and in OpenAI's
shape the first factor of `prod.lift f₀ g₀` is `f₀` itself, so no `PPstr` square is needed: take `g := i ≫ Proj.map`
at universe `u` with `Z = ULift ℤ` (`Spec (ULift ℤ)` is terminal in every universe), lower `g` by full faithfulness,
and compare products through `liftProd`. Each module compiled within two to four attempts.

1. `ProjULift.lean` (`Closure.UnivProjLift`): `homeo`, `secEquiv` (through `comapStructureSheaf_comp_eq`, stated over
   variable gradings: the first form, with `change` on the concrete sections, hit `isDefEq` timeouts), `secIso`,
   `lrsIso`, `projLiftIso`.
2. `ProjProd.lean` (`Closure.UnivProjProd`): mechanical generalization of `TateBProj` (`ℤ ↦ Z`,
   `Int.castRingHom ↦ algebraMap Z R`, `Scheme.{0} ↦ Scheme.{u}`); compiled at the first attempt.
3. `ProjectiveLower.lean` (`Closure.UnivProjectiveLower`): `gmap`, `projZ`, `liftSpecZTerminal`, `liftProdIsLimit`
   (Mathlib's `IsPullback.of_isLimit_binaryFan_of_isTerminal`, `IsPullback.map`, `isProductOfIsTerminalIsPullback`),
   `liftProd`, `projective_lower`.
4. `SurfaceLower.lean` (`Closure.UnivSurfaceLower`): `finiteType_zero` (so `Proj.toSpecZero` of `k[x]` is
   quasi-compact), `lower_surface` (`Shrink.{0} k`, FFUniv's `mem_essImage_of_finiteType`, `lowerOver`,
   `smoothOfRelativeDimension_of_lift`).
5. `TestSurface.lean` (`Closure.UnivReaderLower`): `reader_lower` against reader B's and OpenAI's definitions
   (`TestSurface_out.txt`); reader B's `PP`, `PPstr` are ours by `rfl`.
6. `AlgClosureLower.lean` (`Closure.UnivAlgClosureLower`): `acK`, `acK_alg`, `autE`, `autE_apply`.

## Measure

Pieces of reader B's universe route done: (u1)-(u3), (u4) `ZZ`, `Gm`, `mu`, Kummer, `pull`, `pullH`, and now (u5)'s
hypotheses and `K`. Open: (u4) `gmMap`, `muMap`, `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`; the assembly.

## Annex LIV

PROMPT working note: before lowering a hypothesis across universes, check which of its consequences the closure at
universe 0 actually uses; a structure-map square that needs global sections of a definition is avoidable when the
target shape (OpenAI's `prod.lift f₀ g₀`) carries the structure map as a free component.
