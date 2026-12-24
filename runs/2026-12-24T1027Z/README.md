# Run 2026-12-24T1027Z

Scheduled. Lock holder from 10:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the link between reader B's local Galois data and
OpenAI's, the weakest unchecked step named by run 0827Z.

**What a scientist can now trust without checking, that they could not before:** that reader B's textbook local factor
(`det(1 − Fr·X | Hom(V_ℓ A, ℚ_ℓ)^I)` over `K_v^sep`, inertia and Frobenius through the residue field) IS OpenAI's
normalized local polynomial at `X/q_v`, at every place, for every choice of reader B's `TateData` and of geometric
Frobenius: Lean theorem **`FFBSDLocalB.reader_localPoly`** (from OpenAI's `IsLocalPoly`, which its frozen `TheoremA`
asserts at every place), and **`FFBSDLocalB.euler_factor`**: reader B's Euler factor `L_x(q_x^{-s})`, for any embedding
`ℚ_ℓ → ℂ`, is OpenAI's `atShift v.q P s`. Behind it, that reader B's textbook local data at
a place (the completion `K_v` as Mathlib builds it, `Gal(K_v^sep/K_v)`, inertia and geometric Frobenius defined through
the residue field of the integral closure, and `V_ℓ A(K_v^sep)` with its Galois action) match OpenAI's (its own
completion `v.K`, `Gal(AlgebraicClosure v.K / v.K)`, roots-of-unity inertia and Frobenius, OpenAI's Tate module), in
Lean: **`FFBSDCurve.psiEquiv`** (the two completions are isomorphic over `K`; general **`FFBSDComplSurj.thetaEquiv`**:
Mathlib's `v`-adic completion's integers are the algebraic adic completion, a comparison Mathlib lacks),
**`FFBSDGalLink.up`/`down`** (every reader-B Galois element extends to an OpenAI one and every OpenAI one restricts,
with `IsInertia ↔ inertia` and `IsGeomFrob ↔ geomFrob v.q`), **`FFBSDTateData.localPoly_eq`** (reader B's local factor
does not depend on which `TateData` is chosen), **`FFBSDTateExists.tateData`** (one exists, built from OpenAI's Tate
module, so reader B's claims over all `TateData` are not vacuous), **`FFBSDPtEquiv.ptEquiv_map`**, `tateEquiv_act` (reader
B's points and `T_ℓ` are OpenAI's, Galois-equivariantly, over every `K`-algebra) **`FFBSDTateChange.changeEquiv_rho`**
(`V_ℓ` does not change from `K_v^sep` to `AlgebraicClosure v.K`, equivariantly) and **`FFBSDTateClosure.closureEquiv_conj`**
(OpenAI's local `V_ℓ` of the base change to `bar K Kv` IS `V_ℓ A(AlgebraicClosure Kv)`, its `conj σ` the inverse point
action of `σ`), composed in `FFBSDLocalB` (`Psi`, `E_contra`, `mem_inv_iff`, `localPoly_eq_rev`). 87 declarations, axioms
`[propext, Classical.choice, Quot.sound]` (one: `[propext, Quot.sound]`), `O/ffbsd/axioms.txt`; compiled locally at
OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b) against the O-ffbsd-b build of 51554140501; CI coverage-only
51577217203 (ten modules, at 4a2b5ed0) and the final coverage-only run (all eleven, with `euler_factor`) dispatched; 51579163320 cancelled for it.

**Weakest unchecked step behind it:** the product itself: with every factor equal (`euler_factor`), reader B's `LFun`
(a `tprod` over its places) against OpenAI's `∏'` over OpenAI's places still needs the reindexing by
`FFBSDCurve.places` and the composition with `FFBSDLRank.order_and_leading`, so no reader's rank or leading claim is
closed (`O/ffbsd/ROUTE.md` step 1). The row stays
**NOT DONE**.

## Environment (XLIX)

Repository reachable (the session clone's local `main` was 50 commits stale and divergent again; moved to origin/main
before `start_run.sh`). `add_repo` is not a tool of this session; the repository was already cloned with push access.
Lean: elan installed by `start_run.sh` (Lean 4.35.0 for the repository); pin environment `/home/claude/ext/pin`
(`pin_env.sh`, Mathlib cache, 10 minutes); O-ffbsd-b build fetched (`fetch_build.sh`, artifact 17757218793 of
51554140501, 3,613 oleans); openai/math at 25d68c071 by sparse checkout (`FunctionFieldBSD/`, `MixedTate/AV/`,
`Deep/`, `Geo/`, `Transcendence/`). CI working.

## CI read by run and job ID

1. Judge 51532515193 of 6752741f (run 0627Z): **`work (drafts, sorry allowed)` green** (job 159262311047, 09:03Z-10:43Z),
   `checked (strict)`, nanoda and leanchecker shards green. So the failed work job 159245153422 of judge 51527277507
   (c7419b0f, prose only, log `BlobNotFound`) was the runner, not a defect: no `Work/` file changed between them.
2. Coverage-only 51554140501 (run 0827Z, O-ffbsd-b at acbcd63c), job 159333390523: build `built`, every axioms list
   0 non-standard, `COVERAGE 0/3` (statement level), exit 1 as expected for an incomplete line. Its artifact is this
   run's build.
3. Judge 51554891173 of ffbba629 (run 0827Z's records): `checked (strict)`, nanoda, leanchecker green; `work` still
   running at the end of this run.
4. This run's coverage-only dispatches 51569143842, 51571223900, 51572895043, 51574082257, 51574824326 were cancelled,
   each for the next, which carries more modules; 51577217203 carries all ten.

## Work

1. **The completions** (`O/ffbsd/compl/`): `ComplSurj.lean` (general, Mathlib only): `cauchySeq_of_le`,
   `le_of_tendsto` (a `vᵐ`-Cauchy sequence converges and keeps its bounds), **`theta_surjective`** (with run 0427Z's
   injectivity: `thetaEquiv`). `CurveIso.lean`: `psi_surjective` (fraction fields), **`psiEquiv`**,
   `psiEquiv_algebraMap`, `psiEquiv_integers`. Both compiled at the second attempt (an `omega` goal after a `rw` that
   rewrote both sides; a restricted-valuation `IsEquiv` used in the wrong direction).
2. **Inertia and Frobenius** (`O/ffbsd/residue/`): `Residue.lean`: general `root_coprime`, `root_mem_range` (every root
   of unity of a field lies in any separably closed subfield), `root_or_zero` (a difference of roots of unity in
   characteristic `p` is `0` or a root of unity, so its inverse is integral: no locality of reader B's integral closure
   is needed for that direction); **`isInertia_iff`**, **`isGeomFrob_iff`** for any `ι` carrying reader B's integral
   elements to integral elements over `v.Ô` and any compatible pair; the converse direction uses OpenAI's public
   `StatementComparison.LocalSetup.inertia_iff`/`geometric_iff` (`LocalFactors/InertiaInvariants.lean`), which OpenAI
   proves for its own `residueAction`. `GalLink.lean`: general `gal_up` (`AlgEquiv.liftNormal`), `gal_down`
   (`AlgEquiv.restrictNormal`), `toK'`; `iota`, `iota_integral`, **`up`**, **`down`**, `exists_geomFrob_iff`. One trap
   (annex LIV note below): a local `Algebra (D.Kv x) Ω` instance clashed with `AlgebraicClosure`'s own instance.
3. **Uniqueness of `TateData`** (`O/ffbsd/tate/TateUnique.lean`, general): `Lattice`, `lattice_of`, **`compat`**
   (an additive map between `ℓ`-adic lattices is `ℤ_ℓ`-linear: `PadicInt.appr_spec` and
   `Ideal.iInf_pow_smul_eq_bot_of_isLocalRing`), `exists_pow`, `extFun_spec`, `ext`, **`tateEquiv`**;
   **`FFBSDTateData.equiv`**, `equiv_rho`, `dualEquiv_contra`, `mem_inv_iff`, `charpoly_eq_of_intertwine`,
   **`localPoly_eq`**.
4. **Points and existence** (`O/ffbsd/tate/`): `PtEquiv.lean`: **`ptEquiv`**, **`ptEquiv_map`**, `tmEquiv`, `tgEquiv`,
   `tateEquiv`, **`tateEquiv_act`** (reader B's `TateGroup` is OpenAI's `TateModule`). `TateExists.lean`:
   **`tateData`** (from OpenAI's `Tate.V`, `FFPoly.finite_torsion`, `Tate.finiteT`, `exists_smul_toRat`;
   `module_eq`: the two `ℤ_ℓ`-module structures on `ℚ_ℓ ⊗ T_ℓ` agree), `localPoly_eq_tateData`. `TateChange.lean`:
   `tate_bijective`, `tate_intertwine`, **`changeEquiv`**, `changeEquiv_rho`. `TateClosure.lean`: `onV`,
   **`closureEquiv`**, `j_onBar`, `map_onBar`, **`closureEquiv_conj`**.
   `O/ffbsd/assembly/LocalB.lean`: `towerKΩ` (with OpenAI's own `v.loc` algebra), `Psi`, **`Psi_rho`**, `E`,
   **`E_contra`**, `fixed_iff_contra`, **`mem_inv_iff`**, **`localPoly_eq_rev`**, **`reader_localPoly`**, `comp_inv`,
   `mul_cpow`, **`euler_factor`**; each module
   compiled in one to three loops.
5. Manifest line O-ffbsd-b extended with eleven modules (`check_manifest.py` OK). Route: `O/ffbsd/ROUTE.md`.

## Annex LIV

- Experiments evaluated: (a) run 0827Z's PRIVATE marking and note: this run routed through OpenAI's public
  `LocalSetup`, `residue_action_iff`, `root_of_algebraic`, `FFPoly.finite_torsion`, `bij_torMap` and checked that
  `residueRoot` (private) was not needed (positive: no route through a private proof); (b) run 0627Z's brief note: no
  brief written (not evaluated); (c) run 0427Z's local-objects-as-parameters note: followed in `Residue.lean` (`ι`, the
  integrality transfer and the compatibility are theorem parameters, instantiated in `GalLink.lean`): every module
  compiled in one to four loops, no `whnf` timeout (positive).
- New PROMPT note (oldest moved to `PROMPT_NOTES.md`): never declare a local `Algebra F (AlgebraicClosure K)` instance
  when `Algebra F K` is (locally) an instance: Mathlib already derives one, the two clash (`IsScalarTower` stated with
  one, used with the other); declare only `Algebra F K` and use `IsScalarTower.algebraMap_apply F K Ω`. Second, `γ` and
  `ι` are notations under the opens closures use (rename binders).

## Not done

- The Euler product (route step 1): no reader's rank or leading claim is closed.
- The coverage-only runs 51577217203 and 51579163320 had not finished at the end of this run.
- No message to Alexander: no verified finding against the release and nothing seriously wrong.
