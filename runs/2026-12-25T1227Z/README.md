# Run 2026-12-25T1227Z

Scheduled. Lock holder from 12:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): the change of universe of étale cohomology, which reader B's Tate
claims need and Mathlib does not have, is now a Lean theorem for every scheme, not only for the value universe.

**What a scientist can now trust without checking, that they could not before:** that étale `Ext` (so étale cohomology,
as Mathlib and reader B define it) of a scheme does not change when the scheme is moved to a larger universe:
**`UnivEtaleSheaf.extEquivLift`** `: Ext F G n ≃+ Ext (liftSh F) (liftSh G) n` for every `Y₀ : Scheme.{v}`, every pair
of abelian sheaves on reader B's site of `Y₀` (values `AddCommGrpCat.{v+1}`) and every `n`, where `liftSh` lands in
sheaves on reader B's site of `schemeLift.obj Y₀ : Scheme.{max v w}` (values `AddCommGrpCat.{max v w + 1}`: reader B's
`Sh` at that universe). On the way: **`UnivEtale.etale_lift_iff`** (a morphism of schemes is étale iff its universe
lift is) and **`UnivAffineEtale.equivAE`** (the small affine étale sites of `Y₀` and of its lift are equivalent, with
their topologies: `sheafEquivAE`). And the first object of reader B along it: **`UnivConstLift.liftZZ`**: `liftSh` sends reader B's
constant sheaf `ℤ` (`ReaderTateB.ZZ`, equal to `UnivConstLift.ZZ` by `rfl`) to the constant sheaf `ℤ` of the lift. Axioms
`[propext, Classical.choice, Quot.sound]` for all 31 declarations
(`O/tate/universe/axioms.txt`), Mathlib only, local compile at OpenAI's pin (toolchain v4.34.1, Mathlib d13f23b7).

**Weakest unchecked step behind it:** the CI compile of the five new modules at the pin (line O-tatediv-b, coverage-only
run dispatched at the end of this run, id in the CHANGELOG entry); and `liftSh` is not yet shown to send reader B's
own `Gm`, `mu` and the Kummer sequence to reader B's of the lift (piece (u4); `ZZ` done this run).

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head; `add_repo` is not a tool of this session; `start_run.sh` moved
the stale local `main` to origin/main). Lean: elan by `start_run.sh`; pin environment `/home/claude/ext/pin` by
`pin_env.sh` from a two-file directory (toolchain `v4.34.1`, Mathlib d13f23b7, cache downloaded). No outside build
fetched: every module of this run is Mathlib only (the FFUniv chain RingULift ... PropULift compiled locally first,
6 minutes). 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51771332336** (90bc2da3, O-shaav-h1 with O-shaav-univ's modules folded in and `Readings.FFBSDA`
   marked as a tool), job 160049407262: **`COVERAGE 2/3`**, as expected (`ReaderShaAVA.reading_shaav_finite` closed by
   `SAVUnivA.readerA_claim_univ`, `ReaderShaAVB` by `ShaAVMainB.readerB_claim`, C NOT CLOSED: the reader defect);
   every module 0 non-standard; COMPARE OK; kernel skips 0; the job printed `coverage tools (..., line O-shaav-h1):
   Readings.FFBSDA`, so the marker reached the replay. **No `COVTOOL` line**: the run's coverage was split over 34
   environments and `coverage_merge.py` dropped those lines (fixed this run, below). Exit 1 = coverage-only marker.
2. Coverage-only **51777998548** (8ea47bef, O-tatediv-b), job 160070856783: the five `Univ*` modules of run 1027Z
   compiled at the pin (`UnivExtInj` 6, `UnivSheafCompose` 5, `UnivSheafUlift` 13, `UnivSepUlift` 14, `UnivSubUlift`
   10 declarations, 0 non-standard); **`COVERAGE 0/2`** as expected (both claims UNIVERSE-SPECIALIZED CONDITIONAL on
   `TateBClose.SurfaceBridge` at universe 0); COMPARE OK; kernel skips 0. `UnivSiteLift` (run 1027Z's last module) was
   not on that run's line.

## Work 1: reader B's universe route, piece (u3) (`O/tate/`)

`UNIVERSE_ROUTE.md` (revised): run 1027Z planned (u3) as a dense subsite of lifted étale schemes in the étale site of
the lift. Sized from the library before writing (annex LIV note of run 2026-12-24T1427Z): that functor is not an
equivalence (an étale scheme over the lift need not be small), so the pushforward's equivalence would need a
one-hypercover density proof of our own. Mathlib at the pin has the small **affine** étale site with
`IsOneHypercoverDense` and the comparison of sheaves, and on affine objects the lift IS an equivalence. Built (all
`O/tate/universe/`, general, Mathlib only):

* `EtaleULift.lean` (`Closure.UnivEtaleULift`): `etale_comp` (across universes), `etale_ulift_iff`, `liftOpen`,
  `appLE_lift` (by `rfl`), `isOpenImmersion_lift`, `isAffineOpen_liftOpen`, `etale_hQ`, **`etale_lift_iff`**,
  `etale_lift` (instance).
* `AffineEtaleULift.lean` (`Closure.UnivAffineEtaleULift`): `specComp_nat`, `specIsoNat`, `specIsoNat'`, `liftObj`,
  `liftAE`, `faithful_liftAE`, `full_liftAE`, **`mem_essImage_of_lft`** (a quasi-compact scheme locally of finite type
  over a lifted scheme is a lift), `small_left`, `essSurj_liftAE`, `isEquivalence_liftAE`, **`equivAE`**.
* `AffineEtaleSite.lean` (`Closure.UnivAffineEtaleSite`): `mem_smallEtale'`, **`mem_topology_iff`** (affine étale
  covers are jointly surjective on prime spectra, any scheme), `dn`, `dn_comap`, **`liftAE_isDenseSubsite`**,
  `equivAE_inverse_isDenseSubsite`, **`sheafEquivAE`** (any coefficients).
* `EtaleSheafULift.lean` (`Closure.UnivEtaleSheaf`): `affineEquiv` (Mathlib's comparison of the affine and the full
  small étale site, for coefficients with limits of size `u`; Mathlib's own `AffineEtale.sheafEquiv` needs the
  coefficients' hom universe to be `u`), `grothendieckJU`, `congrJU`, `chain`, `liftSh`, **`extEquivLift`**.
* `ConstULift.lean` (`Closure.UnivConstLift`), first piece of (u4): `pushConst` (restriction along a dense subsite whose
  pushforward is an equivalence sends constant sheaves to constant sheaves: Mathlib's
  `sheafEquivSheafificationCompatibility`), `invConst`, `ZZ`, `ZZw`, `ulZZ` (Mathlib's `constantCommuteCompose`),
  `hasSheafifySmall`, `chainZZ`, **`liftZZ`**.
* `TestB.lean` (not a module; output `TestB_out.txt`): `extEquivLift` applies to reader B's own universe-0 sheaves
  `ReaderTateB.ZZ Y₀`, `ReaderTateB.mu Y₀ N`, landing in `Ext` of sheaves on reader B's site of the lift (`ReaderTateB.Sh`
  at universe `u`, by `rfl`); `ReaderTateB.ZZ X = UnivConstLift.ZZ X` by `rfl`; standard axioms.

Lean traps met: `UnivSheafUlift`'s instances are stated for values `AddCommGrpCat.{max v w}` and stop instance search
("stuck at solving universe constraint `max (u+1) ?w =?= u+1`") on goals at one universe, as soon as their module is
imported; this file removes them (`attribute [-instance]`) and passes them explicitly at their universes
(`haveI := UnivSheafUlift.hasSheafifyBig.{w + 1, v + 1} _`); a local instance with two universe parameters occurring
only as `max v w` has the same defect (the `checkUnivs` linter warns): make it a theorem and `haveI` it. Rewriting
inside goals about `MorphismProperty.CostructuredArrow` homs failed ("not type-correct at implicit transparency": the
`@Etale` argument); `Eq.trans`/`congrArg` chains and `subst` worked. `Scheme.AffineEtale` lemmas need
`set_option backward.isDefEq.respectTransparency.types false` in the module, as in Mathlib.

## Work 2: coverage merge keeps the tool lines (annex LIV)

Root cause of item 1's missing `COVTOOL` line: `coverage_merge.py` (used when a line's closures cannot be imported
together) kept only `COVERAGE` lines. It now prints one `COVTOOL` line per tool over all environments (imported in k of
N, up to n claims left out; or not imported anywhere). Checked on three synthetic logs (tool imported in one of two
environments; in none; no tool).

## Next

STATE.md, exact next step.
