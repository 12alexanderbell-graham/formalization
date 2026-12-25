# Run 2026-12-25T1827Z

Scheduled. Lock holder from 18:33Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): reader B's cohomology pullback `pullH` now moves along the universe
change exactly, as reader B's own construction on the lifted schemes, so reader B's Tate claims, proved at universe 0,
are one more step closer to every universe.

**What a scientist can now trust without checking, that they could not before:** that reader B's map on étale
cohomology `pullH g φ : Hⁿ(Z₀, G) → Hⁿ(Y₀, F)` for any morphism of schemes `g : Y₀ ⟶ Z₀`, moved to a larger universe,
is reader B's own `pullH (L.map g)` on the lifted schemes (no correction term):

* **`UnivKappaLift.pullH_lift`**: `hE (pullH g φ n x) = pullH (L.map g) (θ_G ≫ liftSh φ) n (hE x)`, where
  `hE : Hⁿ(Y₀, F) → Hⁿ(L Y₀, liftSh F)` is `Ext` along `liftSh` followed by the identification **`ell`** of the
  constant sheaf `ℤ`, and `θ = pullLiftB g` (run 1627Z's comparison of the pullbacks);
* **`UnivKappaLift.kappaE_eq`**: the lift of reader B's comparison `constMap g : ℤ_Y ⟶ g^* ℤ_Z` is reader B's
  `constMap (L.map g)` (the step run 1627Z left open as `kappaL g = constMap (L.map g)`);
* the general tools behind it, Mathlib only, over variable categories (`UnivKappaGen`):
  **`UnivKappa.cmap_lift`** (a comparison of constant objects in reader B's shape moves along any pull square whose
  push square is compatible with section comparisons), **`mate_constantCommuteCompose_inv`** (Mathlib's
  `constantCommuteCompose` is the mate of the identity square of sections; not stated in Mathlib),
  `isIso_mate_secSq`, `mateEquiv_symm_vcomp`, `mate_id_app`, **`sections_pushSq`**.

Axioms `[propext, Classical.choice, Quot.sound]` (or fewer) for all 41 declarations (`O/tate/universe/axioms.txt`);
local compile at OpenAI's pin (toolchain v4.34.1, Mathlib d13f23b7) on top of the 33-module chain of line O-tatediv-b.

**Weakest unchecked step behind it:** the CI compile of this run's two modules at the pin (coverage-only
**51845182014** at 0d849d51, line O-tatediv-b), and, for the Tate claims, the rest of (u4) (`gmMap`, `muMap` along the
lift, then `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`) and (u5).

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head; `add_repo` is not a tool of this session; `start_run.sh` moved
the stale local `main` to origin/main). Lean: elan by `start_run.sh`; pin environment `/home/claude/ext/pin` by
`pin_env.sh` from a two-file directory (toolchain and manifest of openai/math at 25d68c071, read from a blobless
clone; about 2 minutes); the 33 modules of O-tatediv-b that this run's modules import compiled locally with
`chain_build.sh` (about 30 minutes). 8 GB, 2 cores; nine compiles of `KappaLift.lean` were killed for memory (exit
137, see Annex LIV). CI working.

## CI read by run and job ID

1. Coverage-only **51822864759** (d3fc956d, O-tatediv-b with run 1627Z's six modules), job 160213957185, finished
   20:18Z (exit 1 = coverage-only marker): `UnivEtLift` 15, `UnivBaseLift` 10, `UnivPushLift` 12, `UnivUlPull` 10,
   `UnivPullLift` 10, `UnivPullHLift` 6 declarations checked, 0 non-standard, every other module of the line 0
   non-standard; COMPARE OK; kernel skips 0; **`COVERAGE 0/2`** as expected (both claims UNIVERSE-SPECIALIZED
   CONDITIONAL on `SurfaceBridge`).
2. Coverage-only **51845182014** (0d849d51, O-tatediv-b with this run's `UnivKappaGen`, `UnivKappaLift`): dispatched
   20:42Z, running at the end of this run.

## Work: reader B's universe route, piece (u4), `constMap` and `pullH` (`O/tate/universe/`)

Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md` (status of (u4) updated there). The open step was
`kappaL g = constMap (L.map g)`, with `kappaL` built from run 1227Z's `liftZZ`. `liftZZ` is a composite of five
sheafification comparisons; what it does to global sections is not visible, and every proof of the step needs it.
So this run replaced `liftZZ` by **`ell`**, an identification defined through the mate calculus, whose section is
known by construction (`homEquiv_ell_inv`: the section of `ell⁻¹` is the lift of `1`). `ell` is the identification the
route uses from now on. Run 1427Z's `liftDelta` is stated with `liftZZ`; its proof (read, not re-run) never unfolds
`liftZZ`, so its restatement with `ell` should be a copy of the proof: **not done this run**, next step.

How the step goes (all reduced to statements over variable categories):

* `cmap_lift` (general): reader B's `constMap` is `cmap` of a "sections" restriction `τ` (`constMap_eq`, by `rfl`);
  `cmap` moves along a pull square `α` (the mate of a push square `β`) when the identifications have section
  `σ(1)` and `β` commutes with `τ`, `σ` on sections. Pure adjunction algebra (units, `unit_mateEquiv_symm`).
* `sig` (the section comparison of `liftSh`): the value lift's square of sections is the identity, and the chain's is
  the mate (along the chain's adjunction) of **`alphaInv`**, an isomorphism of sections in inverse form: the chain's
  inverse is a restriction (`chainInvU`), and the lift of reader B's terminal object is terminal
  (`isTerminal_liftTop`).
* `ell` is an isomorphism: the mate of `sig` is the horizontal composite of the value-lift mate, which is Mathlib's
  `constantCommuteCompose` (`mate_constantCommuteCompose_inv`, from `constantSheafAdj_counit_w`), and the chain's
  mate, an iterated mate of `alphaInv` (run 1627Z's `isIso_iterated`).
* the push square is compatible with sections (`sections_pushSqB`): by `sections_pushSq` it reduces to the inverse
  form (`sections_invSquare`), where every map is a restriction of `M` along a morphism of the lifted étale site into
  the lift of a terminal object, and two such morphisms are equal (`isTerminal_liftSiteTop`).

## Measure

Operations of reader B moved along the universe lift as reader B's own operation on the lift: `pull` (run 1627Z) →
`pull` and `pullH` (with `constMap`). Open in (u4): `gmMap`, `muMap` along the lift, then `Xbar`, `Tl`, `Pic`, `cl`,
`clZ`, `clQ`, `gal`.

## Annex LIV

PROMPT working note (a `≫ 𝟙` left by `simp` in a goal about concrete sheaves, closed by `rfl`, `erw
[Category.comp_id]` or `exact (Category.comp_id _).symm`, made Lean use more than 6 GB and the kernel killed it; nine
compiles were killed, four bisected to this pattern and one to a long rewrite chain whose cause was not isolated;
stating the cancellation as a lemma over variables (`cancel_map`), the target with the factor removed (`kappaE'_eq`)
and the chain as three short lemmas compiled at once; mark an identification with a long definition `irreducible`
after its characterising lemma; and define an identification through the mate calculus when statements about its
sections will be needed). Notes
used: run 1627Z's (mates over variable categories: positive, `cmap_lift`, `sections_pushSq` compiled within three
attempts each), run 0427Z's (one spelling per object: `let eZ : A ⟶ B := …` with the type written in the goal's
spelling removed the "motive is not type correct" failures of `sections_invSquare`), run 1227Z's (`attribute
[-instance]` line: positive).
