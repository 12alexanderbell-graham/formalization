# Run 2026-12-25T1027Z

Scheduled. Lock holder from 10:35Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): the coverage count no longer counts another family's claims on a line
(a defect of our own gate, fixed at the root with a control), and the hardest link of the TateDivisorsSurface universe
route, the change of universe of sheaf cohomology, is now a Lean theorem.

**What a scientist can now trust without checking, that they could not before:** that abelian sheaf `Ext` (so étale
cohomology, as Mathlib defines it) on a small site is the same whether the sheaves take values in `AddCommGrpCat.{v}` or
in `AddCommGrpCat.{max v w}`: **`UnivSubUlift.extEquivUl`** `: Ext X Y n ≃+ Ext ((ul J).obj X) ((ul J).obj Y) n`, the map
being `Ext.mapExactFunctor (ul J)` (`extEquivUl_apply`), for every small site, every pair of sheaves and every `n`;
axioms `[propext, Classical.choice, Quot.sound]`, Mathlib only (`O/tate/universe/axioms.txt`, 26 declarations). Mathlib
at the pin has no such statement; reader B's file said "Sheaf cohomology is universe-independent mathematically; the
file does not prove that comparison". It is the link between reader B's Tate claims at universe `u` and the closure at
universe 0 (`O/tate/UNIVERSE_ROUTE.md`, pieces (u1)-(u2) of (u1)-(u5)). And: the statement-level coverage of a line
counts only that line's readings (`#closure_coverage … | <tools>`, control cases T1-T4 green locally and in CI's list job).

**Weakest unchecked step behind it:** the CI compile of the five new modules at OpenAI's pin (line O-tatediv-b,
coverage-only **51777998548** at 8ea47bef, not yet read); the local compile was against Mathlib d13f23b only.
For the coverage fix: its first real use, O-shaav-h1 coverage-only **51771332336** (expect `COVERAGE 2/3` and one
`COVTOOL Readings.FFBSDA` line), not yet finished.

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone; `add_repo` is not a tool of this session; the local `main` was stale and diverged
50/50 from origin, kept as local branch `backup/stale-local-main` and `git checkout -B main origin/main`, then
`start_run.sh`). Lean: elan by `start_run.sh` (v4.35.0 default, v4.34.1 for the pin); pin environment
`/home/claude/ext/pin` by `pin_env.sh` from a two-file directory (toolchain `v4.34.1`, Mathlib d13f23b7, cache already
unpacked). No outside build fetched: every module of this run is Mathlib only. 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51760344996** (2de516fc, run 0827Z's rank modules), job 160014099794: **`COVERAGE 2/6`**, as expected:
   both Ш claims closed (`FFBSDShaAUniv.reading_ffbsd_sha_A_univ`, `FFBSDShaBUniv.reading_ffbsd_sha_B_univ`), rank and
   leading NOT CLOSED (the rank closures carry the named background hypotheses); the four new modules
   (`FFUnivRankLowerA` 32, `FFBSDRankAUniv` 2, `FFUnivRankLowerB` 35, `FFBSDRankBUniv` 1 declarations) and every other
   module standard axioms; kernel skips 0; COMPARE OK (244 challenge declarations, 0 differences). The job's exit 1
   is the coverage-only marker.
2. Coverage-only **51764962565** (818e2669, O-shaav-univ), job 160028853030 (finished 11:47Z): **`COVERAGE 1/4`**, as
   expected with the old script: `ReaderShaAVA.reading_shaav_finite` **closed by `SAVUnivA.readerA_claim_univ`** in CI's
   own compile (so ShaAV reader A at every universe is confirmed by CI), the three `ReaderFFBSDA` claims NOT CLOSED
   (the tool reading this run's marker leaves out); 27 modules, 292 axiom lists, 0 non-standard; COMPARE OK; kernel skips
   0. Job exit 1 = coverage-only marker.
3. Coverage-only **51771332336** (90bc2da3, O-shaav-h1 with O-shaav-univ's modules folded in and `Readings.FFBSDA`
   marked as a tool): list job 160049157517 success (check_manifest OK; coverage control main/tool/notool/absent/bad-tool
   all OK on CI); coverage job running at the end of this run.

## Work 1: coverage tools (STATE step 3, annex LIV)

Root cause: `#closure_coverage` counts every sorry'd theorem of every imported `Readings*` module, so a line whose
closures import another family's reading (O-shaav-univ imports `Readings.FFBSDA` through the FFUniv universe chain)
counted that family's three claims as its own (1/4 for one ShaAV claim closed out of one).

Fix (`scripts/external/coverage_check.lean`, `replay.sh`, `check_manifest.py`, `validation/coverage_tools.txt`):
`#closure_coverage A B … | M₁ M₂` names Readings modules imported only as tools; their claims are not counted, one
`COVTOOL` line per tool says how many were left out (or that the tool is not imported in a split environment); a tool
name that is not a `Readings*` module is an error. `replay.sh` reads the tools of its line (`X_NAME`) from
`validation/coverage_tools.txt` and drops their files from the text cross-check. `check_manifest.py` refuses an entry
unless the module is a Readings extra of the line AND an unmarked Readings extra of a line with a different challenge
(so a line cannot hide its own reading; checked: marking `Readings.ShaAVA` on O-shaav-univ, `Readings.FFBSDB` on
O-ffbsd-b, or `Readings.FFBSDA` on both lines is refused). Control (`coverage_control/run.sh`): T1 marked tool (count
unchanged, one COVTOOL line), T2 the same imports unmarked (both tool claims counted, 10/20), T3 marked tool absent from
the environment (reported, count unchanged), T4 a non-Readings marker (refused). O-shaav-h1 now carries O-shaav-univ's
27 modules with `Readings.FFBSDA` marked (expected `COVERAGE 2/3`); O-shaav-univ is kept as it was (its run was
already dispatched).

## Work 2: TateDivisorsSurface reader B, universe route (`O/tate/`)

`UNIVERSE_ROUTE.md` sizes the route from the library first: Mathlib has `mapExt_bijective_of_preservesInjectiveObjects`
(a fully faithful exact functor preserving injectives is bijective on `Ext`), `generatingMonomorphisms_rlp`
(injectivity tested on subobjects of one separator), `Sheaf.isSeparator`, `sheafComposeNatIso`, `sheafCongr`. Missing,
and built this run (all `O/tate/universe/`, general, Mathlib only, standard axioms):

* (u1) `ExtInj.lean` (`Closure.UnivExtInj`): **`preservesInjectiveObjects_of_separator`** (a fully faithful functor into
  a Grothendieck abelian category preserves injectives when a separator `F.obj G` is in its image and every subobject
  of it comes from `C`), `mapExt_bijective_of_separator`, `extEquivOfSeparator` (+ `_apply`), `subobjectsFrom_id`.
* (u2a) `SheafComposeExact.lean` (`Closure.UnivSheafCompose`): `sheafCompose J F` preserves the limits and (given
  `PreservesSheafification`) the colimits that `F` preserves; `preservesColimit_comp_of`.
* (u2b) `SheafUlift.lean` (`Closure.UnivSheafUlift`): for a small site `C : Type v`, sheafification of
  `AddCommGrpCat.{max v w}`-valued presheaves (`hasSheafifyBig`, transported from `ULiftHom.{max v w} C`: instance
  search finds none), `preservesSheafificationUlift` (Mathlib's plus-construction instance with every argument given:
  instance search times out at 400k heartbeats), the size instances (`hasLimitsOfSizeShrink` …), `ul J` with
  `PreservesFiniteLimits`, `PreservesFiniteColimits`, `isGrothendieckAbelianBig` (through `AsSmall`).
* (u2c) `SepUlift.lean` (`Closure.UnivSepUlift`): `freeYonedaUliftIso`, `sheafFreeYonedaIso`, `isSeparator_ul_int`,
  **`isSeparator_ul`** (`(ul J).obj (∐_X freeYoneda J X (ULift ℤ))` separates the large category);
  `SubUlift.lean` (`Closure.UnivSubUlift`): `shrinkP`, `shrinkS`, `shrinkSIso` (a sheaf with `v`-small values is in the
  image of `ul J`), `subobjectsFrom_ul`, `preservesInjectiveObjects_ul`, **`extEquivUl`**.
* (u3a) `SiteLift.lean` (`Closure.UnivSiteLift`): `sheafLiftEquiv` (the hom universe of the site lifted along
  `ULiftHom.equiv`, `sheafCongr`), `isGrothendieckAbelianLift`, `liftAll`, **`extEquivLiftAll`** (`Ext` through both lifts:
  the shape of reader B's site at universe `u`).

Non-vacuity at reader B's own site: `O/tate/universe/TestB.lean` instantiates `extEquivUl` at `ReaderTateB.J Y` for
`Y : Scheme.{0}` (reader B's `Sh Y` at universe 0 against the same sheaves lifted to `AddCommGrpCat.{u+1}`); result in
the section Measure.

Next pieces: (u3b) the dense
subsite of lifted étale schemes in `Et (lift Y₀)`), (u4) reader B's objects along (u2)-(u3), (u5) the lowering and the
assembly.

## Measure

Statement-level: O176 Tate reader B claims closed at their stated universe 0/2 (unchanged); pieces of the Tate universe
route (u1)-(u5) checked 0 → 2 ((u1), (u2) complete: (u2a)-(u2c)). Coverage gate: a line's count includes another
line's claims: possible → refused by the gate, with four control cases. TestB (`O/tate/universe/TestB.lean`, compiled
with reader B's reading built locally): `testB Y F G n : Ext.{1} F G n ≃+ Ext.{u+1} ((ul (J Y)).obj F) ((ul (J Y)).obj G) n`
for reader B's own sheaves `F G : ReaderTateB.Sh Y` at universe 0 (so for `F = ZZ Y`, reader B's `Hn Y G n`), standard
axioms. Usage trap found by it: stated with the universe metavariable free, instance search must solve
`u + 1 =?= max 1 ?w` and is stuck; give the universes (`extEquivUl.{u + 1, 1}`), as `testB` does.

## Annex LIV

* **Experiment (this run):** a line's coverage counts only its own readings; tools are named in
  `validation/coverage_tools.txt` and checked by `check_manifest.py`. Evaluate: does O-shaav-h1 51771332336 print
  `COVERAGE 2/3` with one `COVTOOL` line?
* **Working note (PROMPT.md):** instance plumbing for sheaves valued in a larger universe on a small site (the explicit
  terms of `UnivSheafUlift`), and `Sheaf` morphisms and objects at the pin (`.obj`, `.property`, `fullyFaithfulSheafToPresheaf`).
* Evaluated: run 0827Z's note (statements over variable objects) was not needed here (no concrete-object timeouts);
  run 1427Z's sizing-from-the-library note: positive again (the route's decisive Mathlib facts found before writing).
