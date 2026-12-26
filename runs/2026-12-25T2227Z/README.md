# Run 2026-12-25T2227Z

Scheduled. No `LOCK` or `EXTERNAL_LOCK` at the start (run 2027Z released `LOCK` at 21:56Z); this run took `LOCK` at the
start (heartbeat by `scripts/external/heartbeat.sh`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface reader B): the last operations of reader B that the Tate
claims pull back along (`gmMap`, `muMap`) now move along the universe lift as reader B's own operations on the lift,
so `picBar` and the Galois action (`galLevel`) can be transported.

**What a scientist can now trust without checking, that they could not before:** that for every morphism of schemes
`g : Y₀ ⟶ Z₀` (universe `v`), reader B's pullback maps on étale cohomology with coefficients `𝔾_m` and `μ_N`,
`pullH g (gmMap g)` and `pullH g (muMap g N)`, become, after the universe lift, reader B's own
`pullH (L g) (gmMap (L g))` and `pullH (L g) (muMap (L g) N)` (**`UnivPicLift.pullH_gmMap_lift`**,
**`pullH_muMap_lift`**), and that the Kummer boundary moves along the lift the same way (**`extClass_lift`**); these
are the maps of reader B's `picBar` (for `g = pullback.fst`) and `galLevel` (for `g = conj σ`). Underneath, with no
counterpart in Mathlib at the pin:

* **`UnivSheafifyLift.eIso`** (general, Mathlib only): for any site with a dense, locally full subsite `G`, any
  equivalence `E` of sheaf categories whose inverse is restriction along `G`, any change of values `U` that preserves
  sheafification, and any `θ : P ⋙ U ≅ G.op ⋙ Q`, an isomorphism `E (U_* (sheafify P)) ≅ sheafify Q` **whose sections
  on the dense subsite are its definition** (`eIso_fac`), with the matching extensionality lemmas (`ext_lift`,
  `ext_sheafify_dense`);
* **`UnivGmEll.eGm`**: reader B's `𝔾_m` along the universe lift, with sections visible (the class of a unit goes to the
  class of the same unit of the lift); run 1427Z's `liftGm` went through the small affine étale site, where no
  statement about `gmMap` could be checked against it, the same obstacle run 1827Z met with `liftZZ` and solved with
  `ell`;
* **`UnivGmMapLift.gmMap_lift`**, **`muMap_lift`**: `(L g)^*` of `eGm` then `gmMap (L g)` is `pullLiftB`, then the lift
  of `gmMap g`, then `eGm` (and the same for `μ_N`), with general `homEquiv_mate` (the adjoint transpose through a
  mate), `kernel_square`, and the chain's push square on sections over lifted étale schemes (`iota_pushSq_hom`).

Axioms `[propext, Classical.choice, Quot.sound]` for all 66 declarations of the five compiled modules (`O/tate/universe/axioms.txt`, by
`scripts/external/module_axioms.lean`; `UnivGmMapLift.tail_cancel` uses no axiom); local compile at OpenAI's pin
(toolchain v4.34.1, Mathlib d13f23b7).

**Weakest unchecked step behind it:** the CI compile of this run's four modules at the pin (coverage-only
**51864281862** at 5448c1a5, line O-tatediv-b), and, for the Tate claims at every universe, the rest of (u4): `Xbar`
(the pullback along `Spec K → Spec k` and the scheme isomorphism `lift X₀ ≅ X` of `reader_lower`), the `Tl`
equivalence (drafted in `TlEquiv_draft.lean`, not compiled: memory), `cl`, `clZ`,
`clQ`, `gal`, and the final assembly.

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head; `add_repo` is not a tool of this session; `start_run.sh` moved
the stale local `main` to origin/main). Lean: elan by `start_run.sh`; pin environment `/home/claude/ext/pin` by
`pin_env.sh` from a two-file directory (toolchain and manifest of openai/math at 25d68c071 from a blobless clone; the
Mathlib cache was already in place, about 2 minutes). O-tatediv-b build fetched with `fetch_build.sh` (the newest
artifact, run 51848196051's, lacks run 1827Z's and run 2027Z's modules: `UnivKappaGen`, `UnivKappaLift` compiled
locally, about 5 minutes). 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51845182014** (0d849d51, run 1827Z's `UnivKappaGen`, `UnivKappaLift`), job 160285118534: every
   module 0 non-standard at the pin (`UnivKappaGen` 11 declarations, `UnivKappaLift` 35, one without axioms), COMPARE
   OK, **`COVERAGE 0/2`** (both claims UNIVERSE-SPECIALIZED), as expected; the job's exit 1 is the coverage-only
   not-closed exit, as on every earlier O-tatediv-b coverage run.
2. Coverage-only **51853441832** (05e9e251, run 2027Z's modules), job 160311630233: still running at the end of this run.
3. Coverage-only 51863892459 (8df26d92): dispatched 23:24Z and **cancelled** 23:28Z so that one run checks all four of
   this run's modules (`extClass_lift` was added after it); do not read.
4. Coverage-only **51864281862** (5448c1a5, O-tatediv-b with `UnivSheafifyLift`, `UnivGmEll`, `UnivGmMapLift`,
   `UnivPicLift`): dispatched 23:28Z; expect every module standard axioms, **`COVERAGE 0/2`**. `UnivTlLift` (compiled after
   this dispatch) is on the manifest line but not in this run: the next dispatch checks it.

## Work: (u4) `gmMap`, `muMap` along the lift (`O/tate/universe/`)

STATE's step 2 said: check first whether `liftGm`'s sections are visible. They are not (`liftGm` is five
sheafification compatibilities through the affine étale site, and a lifted étale scheme over a non-affine base is not
affine), so the identification was rebuilt with its sections as its definition, generally:

1. `SheafifyLift.lean` (`Closure.UnivSheafifyLift`, Mathlib only): `iota` (the section comparison of `E` on the dense
   subsite), `ext_iota`, `nU`, `ext_compose`, `tMap`, `eHom`, `eInv` (through Mathlib's `IsCoverDense.sheafHom`),
   `eHom_eInv`, `eInv_eHom`, **`eIso`**, **`eIso_fac`**; eight compiles, every failure a spelling mismatch of the
   kind the PROMPT notes describe (fixed by naming each object once: `MP`, `wr`, `NQ`, `cQ`).
2. `GmEll.lean` (`Closure.UnivGmEll`): `isCoverDense_liftEtU`, `isLocallyFull_liftEtU` (the lift of étale schemes is a
   dense subsite of reader B's site of the lift), `theta` (naturality by `rfl`), **`eGm`**, **`eGm_fac`**, and run
   1427Z's Kummer pieces restated for any identification of `𝔾_m`: `muOf`, `muOf_hom_ι`, `kummerOf`, `liftDelta_of`,
   `muOf_trans`; two compiles.
3. `GmMapLift.lean` (`Closure.UnivGmMapLift`): general `homEquiv_mate`, `iota_natural`, `exch`, `tail_cancel`,
   `kernel_square`; `transpose_gmMap` (reader B, any universe; run 2026-12-23T1627Z's `TateBGmPull.transpose_app`
   generalized), `invSquare_sections`, `iota_pushSq`, `iota_pushSq_hom`, `units_square` (units pulled back along base
   change and lifted, through `PreservesPullback.iso_inv_fst`), **`transpose_lift`**, **`gmMap_lift`**,
   **`muMap_lift`**.
4. `PicLift.lean` (`Closure.UnivPicLift`): `hGm`, `hMu`, **`pullH_gmMap_lift`**, **`pullH_muMap_lift`**,
   **`extClass_lift`**; each compiled at the first or second attempt.
5. `TlLift.lean` (`Closure.UnivTlLift`, STATE's next step 2(a), started after the records): general `precompIso`,
   `postcompIso`; `hMuEquiv`, **`hMu_trans`** (`hMu` commutes with reader B's change of level), **`h2Equiv`**
   (`H²(Y₀, μ_{ℓⁿ}) ≃ₗ[ℤ_ℓ] H²(L Y₀, μ_{ℓⁿ})`), **`mem_tl_iff`**. The equivalence `Tl Y₀ ℓ ≃ₗ[ℤ_ℓ] Tl (L Y₀) ℓ`
   (`tlEquiv`, `tlEquiv_apply`) is written (`TlEquiv_draft.lean`) but NOT compiled: in the same module it was killed for
   memory twice (exit 137 at about 6 GB of 8; the module without it peaks at about 5.9 GB); bisected to those two
   declarations.

## Measure

Operations of reader B moved along the universe lift as reader B's own on the lift: 2 (`pull`, `pullH` with `constMap`)
→ 4 (`gmMap`, `muMap` added, with `pullH` of both, and the Kummer boundary restated with `eGm`). Open in (u4): `Xbar`,
`Tl`, `cl`, `clZ`, `clQ`, `gal`; then the assembly.

## Annex LIV

PROMPT working note (an identification whose sections are not visible blocks every statement about maps defined by a
universal property: rebuild it from the universal properties themselves, `UnivSheafifyLift.eIso`; the `ULift.up`
universe trap; `calc` with differently spelled hom types fails as a missing `Trans` instance); oldest note to
`PROMPT_NOTES.md`; `TOOLS.md` regenerated. Notes used: run 1827Z's (`liftZZ` replaced by `ell`: the same diagnosis,
positive), run 2027Z's sizing note (sized before writing: the push square on sections came from the mate's unit,
avoiding `UnivKappa.sections_pushSq`'s hypotheses), run 0627Z's (state over variables, apply with `exact`: positive,
`kernel_square`, `tail_cancel`).
