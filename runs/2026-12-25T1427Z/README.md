# Run 2026-12-25T1427Z

Scheduled. Lock holder from 14:35Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): reader B's own sheaves `𝔾_m`, `μ_N` and the Kummer boundary now move
along the universe change of étale cohomology, so the universe route for reader B's Tate claims has its objects, not
only its cohomology groups.

**What a scientist can now trust without checking, that they could not before:** that moving a scheme to a larger
universe changes neither its étale `𝔾_m` and `μ_N` (as reader B defines them, equal by `rfl`) nor the Kummer boundary
`Ext¹(ℤ, 𝔾_m) → Ext²(ℤ, μ_N)` between their cohomology groups:

* **`UnivGmLift.liftGm`** `: (liftSh Y₀).obj (Gm Y₀) ≅ Gm (schemeLift.obj Y₀)` and **`UnivGmLift.liftMu`**
  `: (liftSh Y₀).obj (mu Y₀ N) ≅ mu (schemeLift.obj Y₀) N`, for every `Y₀ : Scheme.{v}`, landing in reader B's
  sheaves of the lift (`TestGm.lean`: `ReaderTateB.Gm X = UnivGmLift.Gm X`, `mu`, `kummer`, `unitsPresheaf` by `rfl`;
  `gmB`, `muB` at reader B's universe 0);
* **`UnivKummerLift.liftDelta`**: for `x ∈ Ext¹(ℤ, 𝔾_m)`, the Kummer boundary of `x`, moved by `extEquivLift` and
  identified with reader B's sheaves of the lift through `liftZZ` and `liftMu`, is the Kummer boundary of the moved `x`
  (identified through `liftZZ`, `liftGm`); with `liftKummer` (the Kummer short complexes), `extEquivLift_comp_extClass`
  and `extEquivLift_comp_mk₀` (`extEquivLift` commutes with connecting maps and with maps of sheaves), `liftMu_trans`
  (the change of level `μ_{ℓ^{n+1}} → μ_{ℓ^n}`);
* the general tool behind `liftGm`: **`UnivGmLift.chainSh`**, the chain of sheaf equivalences of the universe route sends
  a sheafified presheaf to a sheafified presheaf, given their comparison on the lift's small affine étale site.

Axioms `[propext, Classical.choice, Quot.sound]` (one declaration without `Classical.choice`) for every declaration
(`O/tate/universe/axioms.txt`, `TestGm_out.txt`), Mathlib only, local compile at OpenAI's pin (toolchain v4.34.1,
Mathlib d13f23b7).

**Weakest unchecked step behind it:** the CI compile of the two new modules at the pin (line O-tatediv-b,
coverage-only **51804628114** at c7263a99; run 1227Z's five modules confirmed by CI 51792655858 this run); and the pullback part of (u4): `liftSh` is not yet shown to commute with
reader B's `pull g` (needed for `picBar` along `pullback.fst` and the Galois action `conj σ`).

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head; `add_repo` is not a tool of this session; `start_run.sh` moved
the stale local `main` to origin/main). Lean: elan by `start_run.sh`; pin environment `/home/claude/ext/pin` by
`pin_env.sh` from a two-file directory (toolchain `v4.34.1`, Mathlib d13f23b723b8, cache downloaded, about 6 minutes);
the Mathlib-only chain FFUniv … UnivConstLift (23 modules) compiled locally (20 minutes), reader B's reading module
for `TestGm` (about 15 minutes, in parallel). 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51792655858** (fdef2d7d, O-tatediv-b), job 160117665618, finished 15:16Z (exit 1 = coverage-only
   marker): run 1227Z's five modules compiled at the pin, 0 non-standard (`UnivEtaleULift` 12, `UnivAffineEtaleULift`
   13, `UnivAffineEtaleSite` 9, `UnivEtaleSheaf` 10, `UnivConstLift` 8 declarations checked), every other module of
   the line 0 non-standard; COMPARE OK; kernel skips 0; **`COVERAGE 0/2`** as expected (both claims
   UNIVERSE-SPECIALIZED), merged from 48 environments.
2. Coverage-only **51804628114** (c7263a99, O-tatediv-b with this run's two modules, before `trans`, `liftMu_trans`,
   `extEquivLift_comp_mk₀`), job 160155758222: running at the end of this run.

## Work: reader B's universe route, piece (u4) (`O/tate/universe/`)

Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md` (status of (u4) updated there).

* `GmULift.lean` (`Closure.UnivGmLift`): `pushSh`, `invSh` (restriction along a dense subsite with an equivalence of
  sheaf categories, and its inverse, commute with sheafification of any presheaf: Mathlib's
  `sheafEquivSheafificationCompatibility`), `shY`, `shL`, **`chainSh`**, `unitsF`, `unitsUliftEquiv`, `unitsUlift`
  (units commute with `ULift`), `uliftUlift`, `ringsAE` (the rings of the affine étale site), `gammaAE` (`Γ(Spec R) ≅ R`
  naturally on that site, Mathlib's `ΓSpecIso`), `ringsLift` (`liftAE` is `R ↦ ULift R`), `unitsPresheaf`, `Gm`, `ulGm`
  (Mathlib's `sheafComposeNatIso`), `unitsAE`, `chainGm`, **`liftGm`**, `mu`, `additive_liftSh`,
  `preservesFiniteLimits_liftSh`, `preservesFiniteColimits_liftSh`, **`liftMu`**.
* `KummerULift.lean` (`Closure.UnivKummerLift`): `kummer`, `liftMu_hom_ι`, **`liftKummer`**,
  **`extEquivLift_comp_extClass`**, **`liftDelta`**, `trans`, `liftMu_trans`, `extEquivLift_comp_mk₀`.
* `TestGm.lean` (not a module; `TestGm_out.txt`): reader B's `unitsPresheaf`, `Gm`, `mu`, `kummer` equal ours by `rfl`;
  `liftGm`, `liftMu`, `liftDelta` applied to reader B's universe-0 objects (`gmB`, `muB`, `deltaB`).

How `liftGm` works: `Gm` is the sheafification of the units presheaf `U ↦ Γ(U)ˣ`. Each step of the chain is a
restriction along a dense subsite (or its inverse), so it sends the sheafification of `P` to the sheafification of
the restricted `P` (`pushSh`, `invSh`). On the small affine étale sites the restricted units presheaf is `R ↦ Rˣ`
(`gammaAE`), and the affine sites are compared by `liftAE : R ↦ ULift R`, under which `(ULift R)ˣ = ULift Rˣ`
(`unitsUlift`). That is the only mathematical content; the rest is bookkeeping of universes.

Lean notes: `isoWhiskerLeft/Right` are `Functor.isoWhiskerLeft/Right` at the pin; `rw [Functor.map_id]` under `open
CategoryTheory` can pick `LawfulFunctor.map_id` (write `CategoryTheory.Functor.map_id`); `rw` with a lemma about
`ExtTransport.extEquiv e` fails when the goal writes the target as `liftSh.obj` instead of `chain.functor.obj (ul.obj
…)` (motive not type correct): give the lemma its arguments and close with `exact`/`congrArg` (the PROMPT note of
run 2026-12-25T0427Z); test files that import `UnivSheafUlift` need its `attribute [-instance]` line too, or
`HasSheafify` at one universe is stuck (run 1227Z's note).

## Measure

Pieces of the TateDivisorsSurface universe route checked: (u1)-(u3) and `liftZZ` → (u1)-(u3) and, of (u4), the
objects `ZZ`, `𝔾_m`, `μ_N`, the Kummer sequence, its boundary and the change of level. Open in (u4): the pullback
(`pull`, `pullH`, `gmMap`, `muMap`), `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`.

## Annex LIV

No new tool; the run used run 1227Z's note (the `attribute [-instance]` line for test files: positive) and run
0427Z's note (give a lemma its arguments where the goal spells a type two ways: positive, twice).
