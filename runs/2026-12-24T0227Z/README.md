# Run 2026-12-24T0227Z

Scheduled. Lock holder from 02:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: part 2 and part 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the first of the two named bridges behind reader B's Ш
claim (P3, the stalk `Bridge`) is now built in Lean, and the general part of the second (P4, restriction to a place) is
proved; what is left of P4 is identifying OpenAI's completions and local points with reader B's.

**What a scientist can now trust without checking, that they could not before:** that OpenAI's étale sheaf of an
abelian variety over `Spec K` (any field, characteristic p included) has, at its geometric point `pt K Ω`, exactly the
textbook stalk `A(K^sep)` with the textbook Galois action, and that OpenAI's restriction map on `H¹` along
`Spec L → Spec K` sends the class of a Galois cocycle to the class of the restricted cocycle (restriction through the
decomposition map). Lean facts, standard axioms, compiled locally at OpenAI's pin against its library
(`O/ffbsd/sha/compile_*.txt`, `O/ffbsd/sha/axioms.txt`: 37 declarations, all `[propext, Classical.choice, Quot.sound]`):

* **`FFBSDLoc.isSepClosure_O`** (general tool, `LocSep.lean`): OpenAI's strict localization `x.O` at any geometric point
  of `Sp K` (a direct limit over an arbitrary, classically chosen basis of étale neighbourhoods) is a field and a
  separable closure of `K`; `val_algebraMap`: its local map to `x.Ω` is a `K`-embedding;
* **`FFBSDGalRes.resEquiv`** (general tool, Mathlib plus run 0027Z's `fixes_of_sep`): `Gal(Ω/K) ≃* Gal(L/K)` for any
  separable closure `L` embedded in an algebraic closure `Ω`, continuous for the Krull topologies
  (`continuous_of_spec`: any group hom compatible with an embedding is continuous);
* **`FFBSDGalPt.rB`**: at `pt K Ω`, `Gal(Ω/K) ≃* Gal(K^sep/K)` (reader B's `Gal(K^sep/K)`), with `rB_spec`, `rO_spec`,
  `rB_toKsep`;
* **`FFBSDStalk.bridge`** (general tool, `GalStalk.lean`): the named structure `FFBSDGal.Bridge` of run 0027Z, built for
  OpenAI's `G.et (𝟙 _)` and reader B's `A(K^sep)` with `galAct`, for any `G : AGp (Sp K)` whose `Over`-object is reader
  B's `AB.X` with the same group object (what OpenAI's `BSD.Covers`, a field of `TheoremA`, gives): `rho_val` (OpenAI's
  action on the stalk is precomposition with `Spec` of the induced automorphism of `x.O`), `stalkEquiv` (through
  OpenAI's `evalOver` and `evalOver_mul`), `stalkEquiv_act`;
* **`FFBSDGen.gen_surj`, `gen_injective`** (general tool): `Gal(Ω/K)` is in bijection with OpenAI's self-generizations
  of `pt K Ω` (so a value along any generization is a Galois translate, whatever OpenAI's `Edge.path` chose);
* **`FFBSDDec.dec`**, `dec_spec`, **`dec_continuous`** (general tool, Mathlib only): the decomposition map
  `Gal(Ω'/L) →* Gal(Ω/k)` along `ι : Ω → Ω'`, for any field extension `L/k` (not necessarily algebraic);
* **`FFBSDArrow.arrow`**, `arrow_app` (general tool): an OpenAI `AbSh.Arrow` of sheaves along `Spec L → Spec k` from an
  additive map of stalks at the base points equivariant along `dec` (OpenAI's `Arrow.ofHom` and its any-characteristic
  `Edge.Gen.hom`, with `push_gen_comp` and `act_pull`);
* **`FFBSDLocal.H1_cls1`** (general tool, `GalLoc.lean`): for any sheaf map `u` from the pullback of `A` to `A'`
  (OpenAI's `Base.resH1` is of this form), `(Arrow.ofHom base u).H 1 (cls1 c) = cls1 (resC u c)`, through OpenAI's
  `ShortExact.conn_arrow` with the map of extension sequences (`arrow_ext_y`, `hf`, `hg`); **`H1_cls1_eq_zero`**.

**Weakest unchecked step:** the local landing (named bridge P4 of `FFBSDGal.readerB_sha_finite_of_bridge`) still needs
(i) the curve link: OpenAI's `Base` from reader B's `CurveData`, its places and its completion `v.K` (a `FractionRing` of
an `AdicCompletion`) against reader B's `D.Kv x`, as `K`-algebras; (ii) the local stalk bridge at `pt (v.K) Ω'` for
`G.et (Sp.map v.loc)` against reader B's `A(K_v^sep)` (`stalkEquiv` over a base other than `𝟙`); (iii) reader B's local
triviality (relational, any embedding `σ_x`) turned into a coboundary of `resC`. No reading claim of FunctionFieldBSD is
closed; the row stays NOT DONE. CI coverage-only 51499885691 (line O-ffbsd-b with all modules) builds them at OpenAI's
pin; 51495582655 (P3 modules only) was cancelled for it.

Environment: repository reachable (no `add_repo` tool in this session; the shallow clone held an unrelated local
`main`, moved to origin/main). Lean 4.35.0/4.34.1 by elan; pin environment `/home/claude/ext/pin` (`pin_env.sh`, Mathlib
d13f23b7); O-tatediv-b build of coverage run 51464585236 fetched (`fetch_build.sh`, artifact 17724327777; no unexpired
O-ffbsd-b artifact, 51478651845 still running); OpenAI's sources by a sparse clone at 25d68c071 (FunctionFieldBSD,
Transcendence/{Geo,Deep,Et,MumfordTate,MixedTate/AV}). Compiles 7-60 s each.

## Bottleneck

STATE step 1: the two named bridges of reader B's Ш closure. A yes on P3 (OpenAI's stalk is the textbook one) removes
one of the two judgment links; a no would have shown OpenAI's `H¹` is about another object. Answer: yes. For P4 the
question was whether OpenAI's restriction can be computed on cocycles without building pullbacks of sheaves by hand;
answer: yes, through `Arrow.ofHom` and `Edge.Gen.hom`.

## What we did

1. P3a `O/ffbsd/sha/LocSep.lean`: stages étale over `K` are reduced and finite (`isReduced_of_field`,
   `finite_of_free`); the limit is reduced, integral over `K` and local, so a field; images of stages are quotients by
   maximal ideals of unramified algebras, so separable (`FormallyUnramified.isSeparable`); OpenAI's `StrictHenselian`
   gives separably closed. Two compile loops.
2. P3b `GalRes.lean` (three loops), `GalPt.lean` (two loops).
3. P3c `GalStalk.lean`: `span_gen`, `rho_val` (first compile), then `stalkEquiv`, `stalkEquiv_act`, `bridge` (four
   loops; OpenAI's `evalOver_mul` found in `MixedTate/AV/CoverageGroupObj.lean`).
4. P4: `GalGen.lean` (two loops), `GalDec.lean` (first compile), `GalArrow.lean` (two loops), `GalLoc.lean` (six loops).
5. Manifest line O-ffbsd-b extended twice; coverage-only 51495582655 (cancelled, superseded) and **51499885691**.
6. CI by job ID: run 2227Z's coverage-only 51464585236, job 159038534473: failure as expected for an incomplete line,
   `UNIVERSE-SPECIALIZED TateBSurface.closure_B_integral` and `…_rational` printed (with the older conditional entries),
   `COVERAGE 0/2`; run 0027Z's coverage-only 51478651845 still running at 03:25Z (job 159085818280).

## Measure

O176 FunctionFieldBSD, Ш link for reader B: named bridges built 0/2 → 1/2 (P3); P4 sub-pieces proved 0/4 → 3/4 of
`ROUTE.md` here (gen_surj, dec, arrow and the restriction theorem; the reader-side identifications remain). General
tools: +8 (`isSepClosure_O`, `resEquiv`, `continuous_of_spec`, `bridge`/`stalkEquiv`, `gen_surj`, `dec`, `arrow`,
`H1_cls1`). Reading claims closed: unchanged (0 of 3 readers).

## Annex LIV

Evaluation of run 0027Z's experiment (a) (search the outside library's OWN API before filing a piece as to be built):
positive and decisive. Run 0027Z sized P3c as needing "LIBRARY piece 3" with group laws "through `AGp.overGrp` (not yet
read)" and P4 as pullbacks of sheaves to build; OpenAI's library had `evalOver`/`evalOver_mul`, `Site.Gen.act_good`,
`act_map`, `push_act`, `ofField_comp`, `liftLocEquiv`, `Arrow.ofHom`, `Edge.Gen.hom`, `conn_arrow`, and each piece took
one to six compile loops. The cost was finding them: the sources of that part were not checked out, `lib_names.sh` loads
the build into Lean (900 s timeout on 3,000-module builds), and the names were found by grepping the `.ilean` files
by hand. Fix: `scripts/external/ilean_decls.py <art> <regex>...` lists every declaration of a build whose name matches,
with module and source line, from the `.ilean` `decls` maps (3 s on the 3,612-module O-tatediv-b build; control:
`'Site\.Gen\.' 'act_(good|map|global)$'` prints the three lemmas of `Deep.Et.Gen` at lines 91, 98, 103, and
`evalOver_mul` prints `MixedTate.AV.CoverageGroupObj:115`, the line read in the source). PROMPT working note.
Experiment: the next run that needs an outside lemma starts with `ilean_decls.py`, and records whether it found it.

One rule kept by a correction: a commit of this run removed a probe file it had committed earlier; the next commit
restored it (no file deletions).

## Next

STATE step 1 (P4 remainder (i)-(iii), `O/ffbsd/ROUTE.md`).
