# Run 2026-12-26T1027Z

Scheduled. No `LOCK` or `EXTERNAL_LOCK` at the start (run 0827Z released `LOCK`); this run took `LOCK` at 10:35Z
(heartbeat by `scripts/external/heartbeat.sh`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface): the second blind reading (reader A) started on its route to
a closure, with its main piece, **`Ext(ℤ[h_U]^sh, F) ≅ Sheaf.H (F.over U)`**, proved in general (Mathlib only).

**What a scientist can now trust without checking, that they could not before:** that blind reader A's étale
cohomology (`Hⁿ(U, F) := Extⁿ(ℤ[h_U]^sh, F)` on the big étale site of `Spec k`) is, group for group, Mathlib's
`Sheaf.H` of the restriction of `F` to the slice at `U` (**`TateAH.hhEquiv`**), and, for `U = (X, f)`, `Sheaf.H` on the
big étale site of `X` (**`TateASlice.hhBig`**) and on Mathlib's SMALL étale site of `X` (**`TateASmall.hhSmall`**, through
**`SmallBig.hSmallBig`**: big-site étale cohomology of `X` is small-site cohomology of the restriction, Stacks 0757), and so on reader B's own site: **`TateAB.hhB : HH k F n (Xo f) ≃+ ReaderTateB.Hn X (bSheaf f F) n`**, where reader A's
`𝔾_m` and `μ_{ℓⁿ}` become reader B's (**`TateAGm.gmIso`**, **`TateAGm.muIso`**). Behind it, general and Mathlib only:
**extension by zero along a slice is exact** (`SliceShriek.preservesFiniteLimits_jShriek`; Stacks 03DJ) and
**`Ext (ℤ[h_U]^sh) F n ≃+ Sheaf.H (F.over U) n`** (`SliceShriek.extZEquiv`), which is the open TODO of Mathlib's
`Sites/SheafCohomology/Basic.lean`. Local compile at OpenAI's pin (Mathlib d13f23b7), axioms `propext,
Classical.choice, Quot.sound` (`O/tate/A/slice/axioms_slice.txt`, `O/tate/A/inst/axioms_tateah.txt`).

**Weakest unchecked step behind it:** no CI compile of the new modules yet (manifest line O-tatediv-a, below). For the
TateDivisorsSurface verdict: reader A's closure (the Kummer class and naturality, a5-a6, and the transport a7 of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md`), the CI
count and two-kernel replay of reader B (51928150276, 51928445262, running), and the excerpt check (STATE open
question 1). Row O176 stays **NOT DONE**.

## Environment

Repository reachable (session clone at a detached head with a stale local `main` 6e4ba175 of 2026-12-24; `add_repo`
is not a tool of this session). Lean: elan by `start_run.sh`. Pin environment `/home/claude/ext/pin` by `pin_env.sh`
(blobless clone of openai/math at 25d68c071); O-tatediv-b build of run 51889934449 fetched (`fetch_build.sh`, not
needed by this run's modules, which are Mathlib only plus the readings). 8 GB, 2 cores. **No swap at the start**
although `start_run.sh` adds it: see Annex LIV 1; added by hand (`add_swap.sh`). CI working.

## CI read by run ID

- **51908475208** (d6e90033, coverage-only, job 160488244419): every module of the line 0 non-standard at the pin,
  coverage `0/2` (both claims UNIVERSE-SPECIALIZED; that commit did not yet have `UnivTateBClaims`), as expected.
- **51918669235** (06b0a687, coverage-only, job 160520685090), finished 11:25Z: `TateClaimTransportPi` (8 declarations) and
  `UnivTateBTransport` (5) 0 non-standard at the pin, COMPARE OK, `COVERAGE 0/2` (that commit had no `UnivTateBClaims`),
  as expected.
- **51928150276**, **51928445262**: still in their replay step at 11:40Z; not read.

## Work (`O/tate/A/`)

Route `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md`, pieces a0, a1, a2, a3, reader B's site, and the coefficients of a5.

1. **`slice/Shriek.lean`** (`Closure.SliceShriek`, general, Mathlib only). For a site `(C, J)` and `U : C`:
   - `eFun U A`, the presheaf extension by zero along `Over.forget U`, written out: `(eFun P)(V) = ∐_{φ : V ⟶ U}
     P(V, φ)`; the key identity `map_ι_eq` (any morphism over `U` acts on a summand as the restriction map);
   - **`eAdj : eFun U A ⊣ res U A`** (restriction along `(Over.forget U).op`);
   - **`preservesFiniteLimits_eFun`**: exact when coproducts indexed by hom types are exact in `A` (AB4), by
     evaluation at each `V` (whiskering, then `colim` over `Discrete (V ⟶ U)`);
   - `jShriek := sheafToPresheaf ⋙ eFun ⋙ presheafToSheaf`, **`jAdj : jShriek ⊣ J.overPullback A U`**, both functors
     exact (the restriction also has a right adjoint because `Over.forget U` is cocontinuous), additive;
   - **`extShriekEquiv`**: `Ext (jShriek X) F n ≃+ Ext X (F.over U) n` (Mathlib's `Adjunction.extEquiv`).
   Six compile loops (transparency: `set_option backward.isDefEq.respectTransparency false`, as Mathlib's sheaf
   files do).
2. **`slice/ShriekFree.lean`** (`Closure.SliceShriekFree`): `HomEquiv`/`isoOfHomEquiv` (corepresentability with the
   represented functor in any universe: the sheaf categories' hom types and the value groups live in different
   universes, so Mathlib's `CorepresentableBy` does not apply as is); **`shriekConstIso : jShriek (constant M) ≅
   Sheaf.freeYoneda J U M`**; **`extFreeYonedaEquiv`**: `Ext (Sheaf.freeYoneda J U ℤ) F n ≃+ Sheaf.H (F.over U) n`.
3. **`slice/FreeUlift.lean`** (`Closure.SliceFreeUlift`): `zObj J U := (yoneda U ⋙ uliftFunctor ⋙ free)^sh` (reader
   A's and Mathlib's `cohomologyPresheaf` form) corepresents `F ↦ (ℤ ⟶ F(U))` (`zHomEquiv`: sheafification,
   `free ⊣ forget` whiskered, `uliftYonedaEquiv`, `AddCommGrpCat.coyonedaObjIsoForget`); **`extZEquiv`**: `Ext (zObj
   J U) F n ≃+ Sheaf.H (F.over U) n`.
4. **`inst/TateAH.lean`** (`Closure.TateAH`, imports `Readings.TateA`): **`hhEquiv k F n U : ReaderTateA.HH k F n U
   ≃+ Sheaf.H (F.over U) n`**. Every instance found at reader A's site (`Type (u+1)` objects, `Type u` homs, values
   `AddCommGrpCat.{u+1}`; AB4 by `AB4OfSize_shrink.{u, u+1}`; right Kan extensions for the cocontinuous restriction).
   First compile.
5. **`inst/TateAHyp.lean`** (`Closure.TateAHyp`, piece a0): reader A's `IsSmoothProjectiveSurface f` gives reader B's
   `IsProjectiveOver f` and `SmoothOfRelativeDimension 2 f`; reader A's `ℓ ≠ ringChar k` gives reader B's
   `(ℓ : k) ≠ 0` for prime `ℓ`. Compiled (it imports both readings), standard axioms.
6. **`inst/TateASlice.lean`** (`Closure.TateASlice`, piece a1 composed with a2): the slice of reader A's site at
   `(X, f)` is the big étale site of `X` (`Over.iteratedSliceEquiv`, a dense subsite in Mathlib), so `hhBig : HH k F n
   (Xo f) ≃+ Sheaf.H (Φ (F.over (Xo f))) n` (`SheafHTransport.hEquiv`, run 2026-12-23T1227Z). Second compile (the
   dense-subsite instance is stated at `(Xo f).left`, not at `X`), standard axioms.

7. **`small/SmallBig.lean`** (`Closure.SmallBig`, piece a3, general apart from the étale instantiation; imports
   `Closure.SliceShriekFree`): a fully faithful, locally cover dense, finite-limit-preserving functor is continuous for
   the restricted topology (`isContinuous_restrictedTopology`); at the étale sites `Scheme.Etale.forget X` is continuous
   and cocontinuous for `X.smallEtaleTopology` and `etaleTopology.over X`; Mathlib's `lanEvaluationIsoColim` and
   `lan_preservesFiniteLimits_of_flat` for categories of ANY size (`lanEvaluationIsoColim'`, Mathlib's proof verbatim;
   `lan_preservesFiniteLimits_of_flat'`, filtered colimits exact by `AB5OfSize_shrink`), so the left adjoint `ext X` of
   the restriction `res X` preserves finite limits (Mathlib's `sheafPullbackConstruction.preservesFiniteLimits`, which
   needs no flatness once `lan` is exact), the restriction has both adjoints, `extConstIso` (constant to constant), and
   **`hSmallBig : Sheaf.H G n ≃+ Sheaf.H ((res X).obj G) n`**. Five compile loops.
8. **`inst/TateASmall.lean`** (`Closure.TateASmall`): **`hhSmall : HH k F n (Xo f) ≃+ Sheaf.H (smallSheaf f F) n`**,
   on `X.smallEtaleTopology`. First compile.
9. **`inst/TateAB.lean`** (`Closure.TateAB`, imports both readings): `chgUnivAdd` (Mathlib's `Ext.chgUniv` is additive,
   through `Ext.homEquiv_chgUniv` and `Ext.add_hom`); **`hhB : HH k F n (Xo f) ≃+ ReaderTateB.Hn X (bSheaf f F) n`**
   (reader B's universe-lifted site by `SheafHTransport.hEquivU`, the counit of `congrU`, `Ext.{u+2}` to `Ext.{u+1}`).
   Four compile loops (a `HasExt.standard` instance at `u+2` is picked by `postIso` first: do the `u+2` steps, then
   change universe).
10. **`coeff/TateAGm.lean`** (`Closure.TateAGm`, a5 first half): each of the four functors in `bSheaf` is the
   pushforward along a continuous and cocontinuous functor, so commutes with sheafification (Mathlib's
   `pushforwardContinuousSheafificationCompatibility`; `step1`-`step4`), and the composite of the four functors sends
   `V` to `V.left`, so reader A's presheaf of units goes to reader B's by `Iso.refl` (`preIso`): **`gmIso :
   bSheaf f (Gm k) ≅ ReaderTateB.Gm X`**; the four functors are exact and additive, so **`muIso : bSheaf f (mu k ℓ n) ≅
   ReaderTateB.mu X (ℓ ^ n)`** (`PreservesKernel.iso`, `kernel.mapIso`). Five compile loops (instance search for
   the composite's zero morphisms and kernels timed out at the default budget: given explicitly).

`extPreIso` duplicates `ExtTransport.preIso` (found after writing it); kept, both are small.

## Manifest and CI dispatched

New line **O-tatediv-a** (`Readings.TateA`, `Closure.ExtTransport`, the three `Slice*` modules, `TateAH`, `TateASlice`, `SmallBig`,
`TateASmall`, and with `Readings.TateB` the modules importing it, `TateAHyp`, `TateAB`, `TateAGm`; so reader B's two claims are
listed on this line too, closed on O-tatediv-b, not here: expected `COVERAGE 0/4`); `check_manifest.py` OK;
coverage-only 51939363697 dispatched at 6f1a7a57, cancelled when `SmallBig` and `TateASmall` were added; coverage-only
51940803800 at bc5c6bc6, cancelled when `TateAHyp` and `TateAB` were added; coverage-only 51941492441 at fdc1cafa,
cancelled when `TateAGm` was added; coverage-only **51942209167** at d84c3493 (expect `COVERAGE 0/4`, every module
standard axioms).

## Measure

Pieces of reader A's route (A_ROUTE.md, a0-a8; a4, a8 need no new work): proved **0 → 4** (a0, a1, a2, a3; a2 and a3
in general and at reader A's objects), plus reader B's site and universe (`hhB`) and the coefficient half of a5
(`gmIso`, `muIso`). General tools +9 (`isContinuous_restrictedTopology`, `lanEvaluationIsoColim'`,
`lan_preservesFiniteLimits_of_flat'`, `eFun`/`eAdj`,
`preservesFiniteLimits_eFun`, `jShriek`/`jAdj` with exactness, `extShriekEquiv`, `isoOfHomEquiv`,
`extFreeYonedaEquiv`/`extZEquiv`). Reading claims closed: unchanged (reader B 2/2 locally, reader A 0/2).

## Annex LIV

1. **Root cause: `start_run.sh` replaced itself while running.** The run starts it from a stale `main`; its first
   step checks out `origin/main`, which rewrites the script file; bash keeps reading the file at its old byte offset,
   so the rest of the run is a mix of the two versions. This run's start skipped the "== Memory" section (added by run
   0827Z), so the session had no swap, the condition run 0827Z fixed. Fixes: `start_run.sh` re-runs itself once after
   its checkout (`START_RUN_REEXEC`), and PROMPT.md's first paragraph now says to check out `origin/main` before
   starting the script (the re-run only helps once a stale `main` already contains it). Experiment: the next runs'
   start logs must show "== Memory" with a swap line.
2. PROMPT working note: to build an `Ext` comparison between two sites, look for an EXACT adjoint pair and use
   `Adjunction.extEquiv`; when a left adjoint is only "chosen" (`sheafPullback`, `lan`), write the functor out
   (coproducts, sections) and prove the adjunction by hand, so exactness is a pointwise statement; identify objects
   by corepresentability with `isoOfHomEquiv` (no universe constraint).
