# Run 2026-12-25T0827Z

Scheduled. Lock holder from 08:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): both blind readers' rank claims moved from universe 0
to every universe, with general tools (a universe-free invariance lemma for local Euler factors, the transport of a
reader-B `TateData` along any isomorphism of Tate groups and groups, integrality and Frobenius along completions).

**Also, ShaAV:** blind reader A's ShaAV claim ("for every number field `k` in ANY universe, every abelian variety `A`
over `k` and every choice of embeddings `k̄ → k̄_v`, `Ш(A/k)` is finite") now follows from OpenAI's frozen `SAV.main`
with no bridge: **`SAVUnivA.readerA_claim_univ`**, standard axioms, compiled at the pin; until this run it was closed at
`Type` only. With reader B (closed by run 2026-12-23T0627Z), two of three blind readings of OpenAI's ShaAV claim are
closed at statement level (the third is a reader defect, adjudicated). CI: line O-shaav-univ, pending.

**What a scientist can now trust without checking, that they could not before:** that the universe level is no longer
a gap in either blind reading of OpenAI's FunctionFieldBSD rank claim (`ord_{s=1} L(A,s) = rank A(K)`): for every global
function field or curve in ANY universe, each reader's rank statement follows from OpenAI's frozen `TheoremA` given only
the background facts already named in the records (reader A: integrality of its local factors and the convergence part;
reader B: the convergence part, which run 2026-12-24T0627Z showed in Lean to be outside the claim):
**`FFBSDRankAUniv.reading_ffbsd_rank_A_univ_of_conv`** and **`FFBSDRankBUniv.reading_ffbsd_rank_B_univ_of_conv`**, axioms
`[propext, Classical.choice, Quot.sound]`, compiled at OpenAI's pin against the O-ffbsd-b build
(`O/ffbsd/universe/axioms.txt`, 70 declarations). Until this run both were proved at `Type` only.

**Weakest unchecked step behind it:** the background hypotheses themselves (reader A's `hint`: OpenAI's frozen
`P(q_x X)` has integer coefficients, a statement about OpenAI's objects alone by run 0027Z's `hint_iff`; both readers'
convergence part); and, for this run's modules, the CI's independent compile (coverage-only **51760344996** at
2de516fc, not yet read). The rank claims stay NOT CLOSED at statement level (CI count expected `COVERAGE 2/6`, unchanged);
the row stays **NOT DONE**.

## Environment

Repository reachable (session clone; `add_repo` is not a tool of this session; the local `main` was stale and diverged
in a shallow clone, `git checkout -B main origin/main` moved it, then `start_run.sh`). Lean: elan by `start_run.sh`; pin
environment `/home/claude/ext/pin` by `pin_env.sh` from a two-file directory (toolchain `v4.34.1`, Mathlib d13f23b7);
O-ffbsd-b build fetched from the artifact of run 51735606470 (`fetch_build.sh`, 3,684 oleans; it predates run 0627Z's
modules, so `FFUnivSmoothULift`, `CurveLower`, `CurveFFLower`, `CurveComplLower`, `ShaLowerB` were compiled locally from
their committed sources first). 8 GB container, one compile at a time. CI working.

## CI read by run and job ID

1. Coverage-only 51735606470 (34c1f509, run 0427Z's final), job 159934752486: **`COVERAGE 1/6`**, as expected:
   `ReaderFFBSDA.reading_ffbsd_sha` closed by `FFBSDShaAUniv.reading_ffbsd_sha_A_univ`; reader B's Ш
   `UNIVERSE-SPECIALIZED` (run 0627Z's modules were not yet in it); 28 axiom lists, 0 non-standard. The job's exit 1 is
   the coverage-only marker ("NOT a replay verdict"), not a failure of a module.
2. Judge 51735967812 (189f0eb9): success. 51732702479: completed (failure = coverage-only marker, as its siblings).
3. Coverage-only 51747153065 (e322a2a0, run 0627Z's final), job 159971596378 (finished 09:07Z): **`COVERAGE 2/6`**, as
   expected: both Ш claims closed (`FFBSDShaAUniv.reading_ffbsd_sha_A_univ`, `FFBSDShaBUniv.reading_ffbsd_sha_B_univ`),
   rank and leading NOT CLOSED; every module 0 non-standard. So both blind readings of the Ш claim are now closed at their
   stated universe by the independent CI compile too.
4. Dispatched this run: 51757841190 (793329eb, reader A's modules only; cancelled once the second was dispatched) and
   **51760344996** (2de516fc, all four modules of this run; expect `COVERAGE 2/6`, every module standard axioms).

## Work (`O/ffbsd/universe/`)

1. **`RankLowerA.lean`** (`Closure.FFUnivRankLowerA`, reader A along `FFUniv.lowerAV e A`, `e : K₀ ≃+* K` across
   universes): `localPoly_congr` (general: reader A's `dite` for `det(1 − Fr T | H¹^{I})` is invariant under a linear
   isomorphism that conjugates the endomorphisms and matches the subspaces, `LinearEquiv.charpoly_conj`);
   `kvEquivU_le_one`, `int_iffU`, `max_iffU`, `inertia_iffU`, **`frob_iffU`**, `card_placeEquivU` (`#k(v)`);
   `localEmbD`, `localEmbD_over`, **`lowerChoice`**, **`lowerFamily`** (a whole family of local choices, by
   `Equiv.piCongrLeft`); `ptsKsAdd`, `tateHom`, `tateEquiv`, `tateEquiv_galTate`, `h1Equiv`, `h1Equiv_galH1`,
   `mem_inertiaInv_lower`; **`localPolyQl_lower`**, `localPolyZ_lower`, **`lfun_lower`** (reader A's `Lfun` of the
   lowered variety with the lowered family IS reader A's `Lfun`), `hint_lower`, **`rankAK_lower`**, `ringChar_eq`.
2. **`RankAUniv.lean`** (`Closure.FFBSDRankAUniv`): `rank_order_A_univ` (run 0027Z's `rank_order_A` at
   `(FFUniv.lower Fq K).K0`, carried back), **`reading_ffbsd_rank_A_univ_of_conv`**.
3. **`RankLowerB.lean`** (`Closure.FFUnivRankLowerB`): general `mapRingEquiv_le_one`, `isIntegralElem_congr`,
   `localPoly_congrB`; over VARIABLE curves `qv_congr`, `intIsoV`, `inB_congr`, `inMax_congr`, `inertia_congr`,
   `frob_congr`; over VARIABLE objects `eV`, `rhoLow`, `inclLow`, `spans_low`, `lattice_low`, `inclLow_equivariant`,
   **`lowerTateG`** (a reader-B `TateData` moved along an isomorphism of Tate groups and of groups, on
   `Fin n → ℚ_ℓ`), `h1B`, `dual_lower`, `contra_lower`, `mem_inv_lower`, **`localPoly_lowerTateG`**; concrete
   `kvB_le_one`, `qv_lower`, `inertia_lower`, **`frob_lower`**, `tgB`, `tgB_act`, **`lowerTate`**,
   `localPoly_lowerTate`, **`lfun_lowerB`**, **`rank_lowerB`** (ranks as cardinals across universes, `lift_rank_eq`).
4. **`RankBUniv.lean`** (`Closure.FFBSDRankBUniv`): **`reading_ffbsd_rank_B_univ_of_conv`** (run 1227Z's
   `reading_ffbsd_rank_B_of_conv` at `lowerCurve D`, carried back).

70 declarations, standard axioms (`axioms.txt`), no `sorry`. Manifest line O-ffbsd-b extended with the four modules
(`check_manifest.py` OK).

## Work, second part: ShaAV reader A at every universe (`O/shaav/`)

`UNIVERSE_ROUTE.md` (sized from the library first: (s1)-(s7)), then pieces (s1)-(s5), general, over VARIABLE fields,
Mathlib and the FunctionFieldBSD universe tools only (`O/shaav/universe/`, 34 declarations, standard axioms, `axioms.txt`):
5. **`SAVLowerGen.lean`** (`Closure.SAVUnivGen`): `toF`, `toS`, **`lowerS`** (ShaAV reader A's abelian variety lowered
   through `FFUniv.lowerAV`), `acE` (`IsAlgClosure.equivOfEquiv`), `galAut`, `galAutInv`, `galE`, **`continuous_galE_symm`**
   (through Mathlib's continuous `mapOfAlgebra`, across universes: the reader's own `galRes` is single-universe), `ptsE`,
   `ptsE_map`, `ptsE_act`, `cocLow`, **`h1Low`**, `h1Low_zero`, **`h1Low_injective`**, `jLow`, `galRes_jLow`,
   **`h1Low_res`**.
6. **`SAVInf.lean`** (`Closure.SAVUnivInf`): `small_numberField`, `instNumberFieldShrink`, `infEquiv`, `wabsE`, **`cE`**,
   **`cE_alg`** (completions at infinite places along the lowering).
7. **`SAVFin.lean`** (`Closure.SAVUnivFin`, (s6)): `idealE` (ideals along a ring isomorphism as a `MulEquiv`),
   **`intValuation_transport`**, **`valuation_transport_dd`** (general: the `v`-adic valuation of a Dedekind domain along
   a ring isomorphism at `HeightOneSpectrum.equivOfRingEquiv`, by `multiplicity_map_eq`; Mathlib has none at the pin),
   `withValF`, **`fE`**, `fE_alg`.
8. **`SAVAssembly.lean`** (`Closure.SAVUnivAssembly`, (s7)): `finEquiv`, `fEk`, `jinfLow`, `jfinLow` (`Equiv.piCongrLeft`),
   **`mem_sha_lower`**, **`sha_finite_of_lower`**, **`reading_univ_of_claim0`** (reader A's claim at universe 0 implies it
   at every universe; no OpenAI import).
9. **`SAVUnivA.lean`** (`Closure.SAVUnivA`): **`readerA_claim_univ : type_of% @ReaderShaAVA.reading_shaav_finite.{u}`**
   `:= reading_univ_of_claim0 ShaAVMainA.readerA_claim0`, compiled at the pin against the O-shaav-h1 build (artifact of
   run 51296644307), axioms `[propext, Classical.choice, Quot.sound]`.

54 declarations, standard axioms (`O/shaav/universe/axioms.txt`). **Local statement-level coverage at the pin** (probe
importing readers A, B, C, the closures and `SAVUnivA`): `ReaderShaAVA.reading_shaav_finite` **closed by
`SAVUnivA.readerA_claim_univ`**, `ReaderShaAVB` closed by `ShaAVMainB.readerB_claim`, `ReaderShaAVC` not closed (the
reader defect adjudicated by run 2026-12-23T0627Z, C' closed separately); the three `ReaderFFBSDA` claims also appear
(NOT CLOSED) because the universe tools import `Readings.FFBSDA` (see Annex LIV). New manifest line **O-shaav-univ** (so
O-shaav-h1's count is unchanged); coverage-only dispatched at the final commit.

## Measure

FunctionFieldBSD reading claims derived from OpenAI's frozen theorem at their stated universe, modulo background facts
only: 2/6 (the two Ш claims, outright) → 4/6 (plus both rank claims, modulo background); closed outright at statement
level: 2/6 unchanged (CI count pending). Universe route: Ш (readers A, B) → Ш and rank (readers A, B); ShaAV reader A: closed at its stated universe (local count: ShaAV readings closed at statement level 1/3 → 2/3, readers
A and B; CI pending). Time: about 35
minutes for both rank transports (seven failed compiles in all, five of them in reader B's module: see Annex LIV).

## Annex LIV

- **Found, not fixed (next run):** the coverage count of a line counts every `Readings*` module in the environment
  (`coverage_check.lean`: "a reading claim is a theorem of a module whose name starts with `Readings`"), so a closure that
  imports another line's reading as a TOOL (the FFUniv universe tools import `Readings.FFBSDA` for reader A's
  `AbelianVariety`) adds that reading's claims to the line's denominator (local probe: `COVERAGE 2/6` for three ShaAV
  readings). This run used a separate line (O-shaav-univ, expected `1/4`). Root cause: the universe tools are stated for a
  reader's structure. Fix at the root: restate `FFUniv.lowerAV` and its chain over a neutral structure in a `Closure`
  module (a copy of the four fields), with `toF`-style conversions for each reader; or let `#closure_coverage` take
  the line's own `Readings` modules as the claim set (replay.sh knows them). STATE step 3.

- Experiment (a) of STATE step 7 (run 0627Z's note: instance-sensitive lemmas over a VARIABLE curve): **positive**, and
  the same failure appeared in a new place, now a working note: reader B's residue conditions (`inB_lower`, a `whnf`
  timeout) and the lowered `TateData` (`rhoLow`, `lowerTate`'s fields: `isDefEq` and pending-mvar timeouts) timed out
  over the concrete `lowerCurve D`; restated over variable curves (`inB_congr` for any `E D`, `c : E.Kv y ≃+* D.Kv x`)
  and variable objects (`lowerTateG` for any Tate-group isomorphism `tg` and group isomorphism `gam`), each compiled at
  once and the concrete instances became one-line `exact`s. Also `qv` of the concrete curve: `IsLocalRing` of its
  stalk not found by instance search; over variable curves (`qv_congr`) it is.
- Experiment (e) (sizing from the library): positive again: both transports were sized from existing tools
  (`ptsKs_galPts`, `localEmbU_over`, `galAct_locB`, `kvB`) and Mathlib (`LinearEquiv.charpoly_conj`,
  `Equiv.piCongrLeft_apply_apply`, `Equiv.tprod_eq`, `LinearEquiv.lift_rank_eq`); reader A's rank transport compiled at
  the second attempt (four small fixes).
- Lean facts at the pin (in the working note): `γ` is a token under the `CategoryTheory` opens (again; renamed `gam`);
  a reader's `def Tate … := QZ ℓ →+ …` is not a function type for elaboration (`t x` fails): a one-line `tateHom` with
  the unfolded type; `LinearEquiv.one_apply` does not exist (`LinearEquiv.coe_one`, `id`).
