# Run 2026-12-26T1427Z

Scheduled. No `LOCK` or `EXTERNAL_LOCK` at the start (run 1227Z released `LOCK`); this run took `LOCK` at 14:31Z
(heartbeat by `scripts/external/heartbeat.sh`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface): the second blind reading (reader A) moved from "its maps
in the sheaf are reader B's" to "its pullback along any morphism of its site is reader B's `pullH`, given ONE equation
of sheaf morphisms" (`UnitEq`; the other one, `GmEq`, is proved).

**What a scientist can now trust without checking, that they could not before:** that for blind reader A's
pullback in cohomology along ANY morphism `γ : (Y', g') ⟶ (Y, g)` of its big étale site, reader A's `pull γ` IS reader
B's `pullH γ.left` under the comparison of run 1227Z, on `Pic` with reader B's `gmMap` (the map of `picBar`,
**`TateAGmEq.phi_pull`**) and on `H²(·, μ_{ℓⁿ})` with reader B's `muMap` (the map of `galLevel`,
**`TateAGmEq.psi_pull`**), as soon as ONE equation between maps out of reader B's constant sheaf `ℤ_{Y'}` holds
(`TateAPullB.UnitEq`). The comparison of transported sheaves is `TateAAlpha.alpha γ`, built from the projections
`V ×_Y Y' ⟶ V`, and it is proved to be reader B's `gmMap` at `𝔾_m` for every `γ` (**`TateAGmEq.gmEq`**). The reduction
is a general fact, Mathlib only: **`PullNat.pull_nat`** (a transport of cohomology that is natural for composition on
the right by every `Ext` class is composition with its unit map, `PullNat.eq_unit`; so its naturality in the object is
ONE equation between unit maps). Local compile at OpenAI's pin (Mathlib d13f23b7), axioms `propext, Classical.choice,
Quot.sound` (`O/tate/A/pull/axioms_*.txt`).

**Weakest unchecked step behind it:** `UnitEq` (the unit maps of reader A's transport in degree 0, i.e. `hhB` on
`mk₀ 𝟙`, never computed). No CI compile of this run's modules yet (coverage-only 51966490692, 51968616646 and
51969073781 running; the last holds every module of the line). For the TateDivisorsSurface verdict: `UnitEq`, the instances at `proj f K` and
`galAut f σ`, the transport a7, the leanchecker shards of reader B's replay 51928445262 (running) and the excerpt check
(STATE open question 1). Row O176 stays **NOT DONE**.

## Environment

Repository reachable (session clone at a detached head; `add_repo` is not a tool of this session, local `main` was
stale and was moved to origin/main before `start_run.sh`). Lean: elan by `start_run.sh` (one start, reached
"commit-msg hook", `lean --version` printed: annex LIV experiment (a) of run 1227Z passes). Pin environment
`/home/claude/ext/pin` by `pin_env.sh` (blobless clone of openai/math at 25d68c071, only `lean/lakefile.lean`,
`lean-toolchain`, `lake-manifest.json` checked out). Line O-tatediv-a built locally with `chain_build.sh` (about 35
minutes for 17 modules; see Annex LIV). 8 GB, 2 cores, 8 GB swap; no exit-137 kill, swap peak 0.5 GB. CI working.

## CI read by run ID

- **51942209167** (d84c3493, coverage-only O-tatediv-a, job 160595291598), finished 14:36Z: every closure module 0
  non-standard at the pin (SliceShriek 31, SliceShriekFree 20, SliceFreeUlift 5, TateAH 3, TateASlice 6, SmallBig 21,
  TateASmall 3, TateAHyp 3, TateAB 3, TateAGm 12 declarations), **`COVERAGE 0/4`** (reader A's two claims and reader
  B's two, listed on this line but closed on O-tatediv-b), as expected; exit 1 is the coverage-only job's verdict on
  0/4, not a build failure.
- **51928445262** (two-kernel replay of O-tatediv-b): job `replay (O-tatediv-b)` 160551958567 **success**: match,
  axioms (every list standard), **nanoda OK** (189,022 declarations, 44,258,204 export lines, the known cosmetic
  "Unable to print axioms" printer line), `COVERAGE 2/2`, "external replay PASSED"; the four leanchecker shards
  (160634128740, -768, -792, -799) still running at 15:35Z. Not a two-kernel verdict until they finish.
- **51956247633** (431508f6, coverage-only O-tatediv-a with run 1227Z's modules): still running at 15:35Z; not read.

## Work (`O/tate/A/pull/`)

Route `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md`, piece a6 (naturality in the scheme). Plan in plain words first:
reader A's `pull γ` is precomposition with `mk₀ (zFun.map γ)`; reader B's `pullH h φ` applies the exact functor
`pull h`, precomposes with `constMap h` and postcomposes with `φ`; run 1227Z's `hhB_comp` says reader A's transport
commutes with composition on the right by every `Ext` class. Such a transport is determined by its value on the
identity class (Yoneda for `Ext`), so the whole naturality square reduces to one square of unit maps.

1. **`PullNat.lean`** (`Closure.PullNat`, general tool, Mathlib only): `unitMap`, **`eq_unit`**, **`pull_nat`**. First
   compile.
2. **`TateAPull.lean`** (`Closure.TateAPull`, imports `Closure.TateANatB`): `unitB`, **`hhB_pull`** (for any `γ`, any
   `α : bFun g ⋙ pull γ.left ⟶ bFun g'` and the unit equation: `hhB g' F n (pull γ F n x) = pullH γ.left (α.app F) n
   (hhB g F n x)`). First compile.
3. **`TateAAlpha.lean`** (`Closure.TateAAlpha`, imports `Closure.TateAGm`): `Φ` (the site functor whose pushforward is
   `bFun g`), `qApp`, **`q`** (`V ×_Y Y' ⟶ V`, natural; tested first in a two-minute file importing only the two
   readings), `isContinuous_Φ`, **`beta`** (Mathlib's `sheafPushforwardContinuousNatTrans q`), **`alpha`** (with reader
   B's counit), `alpha_app`, `homEquiv_alpha`. First compile after the naturality test.
4. **`TateAPullB.lean`** (`Closure.TateAPullB`, imports both): `UnitEq`, `GmEq` (the two remaining equations, as
   `Prop`s), **`hhB_pull_beta`**, **`mu_compat`** (`GmEq` implies the `μ_{ℓⁿ}` equation, by `muMap_ι`, `muIso_hom_ι` and
   naturality of `alpha`), **`phi_pull`**, **`psi_pull`** (through reader B's `pullH_natural`). First compile.
5. **`TateAGmSec.lean`** (`Closure.TateAGmSec`, imports `Closure.TateAAlpha`; after the first dispatch):
   **`compat_inv`**, **`toSheafify_gmIso_inv`** (`toSheafify units_Y ≫ gmIso⁻¹ = whiskerLeft (Φ g).op (toSheafify
   GmPre)`), the first half of `GmEq`. Six compiles of about 25 s (a test file importing the built chain): `change` to
   the whole composite hit maximum recursion; `erw` with `reassoc_of%` and `← Functor.whiskerLeft_comp(_assoc)` step by
   step worked.
6. **`TateAGmEq.lean`** (`Closure.TateAGmEq`, imports `Closure.TateAPullB`, `Closure.TateAGmSec`): **`units_q`** (reader
   A's units presheaf along `q` is reader B's `unitsMap`, `rfl` after `ULift`/`Additive`/`Units` extensionality),
   `whisker_gmIso_hom`, **`gmEq`** (`TateAPullB.GmEq` for every `γ`: through `pull h ⊣ push h`, the sheafification
   adjunction, `toSheafify_gmIso_inv` at both ends and the naturality of `toSheafify`), **`phi_pull`**, **`psi_pull`**
   (given `UnitEq` only). Five compiles of about 25 s: `erw` through `toSheafify`'s naturality timed out (`whnf`);
   a `calc` whose steps are `congrArg` of the naturality square and `rw` with the component equations worked.
7. **`TateAGalB.lean`** (`Closure.TateAGalB`, imports `Closure.TateAGmEq`, `Closure.TateAGal`; after the second
   dispatch): **`psi_galLvl`** (reader A's `galLvl` is reader B's `galLevel` under `psi`, by `TateAGal.galAut_left`) and
   **`psi_cycleLvl`** (reader A's `cycleLvl` is reader B's `pullH` along the projection of reader B's Kummer class of
   `phi x`, by `TateANatB.psi_kummer`), each given `UnitEq` at that morphism. First compile.

## Manifest and CI dispatched

Line **O-tatediv-a** extended by `Closure.PullNat`, `Closure.TateAPull`, `Closure.TateAAlpha`, `Closure.TateAPullB`
(comment line above it), coverage-only **51966490692** dispatched at 90faf3f6 (expect `COVERAGE 0/4`, every module
standard axioms); then by `Closure.TateAGmSec` and `Closure.TateAGmEq` (second and third comment lines; not in
51966490692): coverage-only **51968616646** dispatched at 03443eb0; then by `Closure.TateAGalB` (fourth comment line): coverage-only
**51969073781** dispatched at fe03bcbb, the whole line (expect `COVERAGE 0/4`, every module standard axioms) (expect `COVERAGE 0/4`, every module standard axioms). `check_manifest.py` OK.

## Measure

Pieces of reader A's route (A_ROUTE.md, a0-a8): a6 from "open" to "reduced to one equation (`UnitEq`)":
morphisms of reader A's site along which reader A's pullback is proved to be reader B's for all sheaves, degrees and
classes, conditional on one stated equation (`GmEq` proved): 0 → all; unconditional: 0 → 0. General tools +1
(`PullNat`).

## Annex LIV

1. **Evaluated:** run 1227Z's `start_run.sh` SIGPIPE fix (experiment (a)): this start reached "== commit-msg hook" in
   one start and printed `lean --version`: the fix holds. Swap (experiment (b)): no exit-137 kill, peak 0.5 GB.
   Run 1227Z's note on universe-ambiguous `HasExt` (experiment (c)): no `HasExt` instance was declared and no
   universe-ambiguous `rw` was needed this run (the reduction avoided the transports), so not exercised.
2. **Repeated pattern, fixed in PROMPT:** the line's closure modules were rebuilt from scratch locally (about 35
   minutes; the newest `ext-build-O-tatediv-a` artifact was a 48 MB one holding only OpenAI's 136 library oleans, and
   the 1 GB one of 51942209167, which should hold the built closure modules (its contents not checked this run), appeared two minutes after the fetch). Note added: fetch the
   newest artifact of a FINISHED coverage or replay job of the line (`fetch_build.sh` after reading the job list),
   link its `Closure`/`Readings` oleans with `pin_compile.sh`, and `chain_build.sh` only the modules newer than it;
   a later run evaluates the time saved.
3. **New working note (PROMPT):** naturality of a transport in the object from one unit equation (`PullNat`), and the
   `erw` recipe for sections through `TateAGm.compat`.
