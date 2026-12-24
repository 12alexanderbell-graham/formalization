# Run 2026-12-24T0427Z

Scheduled. Lock holder from 04:35Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the first reading claim of that family is now derived
in Lean from OpenAI's frozen theorem with no unproved link: reader B's finiteness of Ш, at universe 0.

**What a scientist can now trust without checking, that they could not before:** that OpenAI's frozen `TheoremA`
(FunctionFieldBSD, `TheoremA.functionBSD`) implies the textbook finiteness of the Tate–Shafarevich group as an
independent blind reader wrote it from the brief (reader B, run 2026-12-23T0827Z: continuous Galois cocycles of
`Gal(K^sep/K)` in `A(K^sep)` that are locally trivial at every closed point for any choice of embeddings
`K^sep → K_x^sep`, modulo coboundaries), for every abelian variety over every global function field given as a smooth
proper geometrically integral curve over a finite field, with types in `Type` (universe 0). Lean theorem
**`FFBSDShaB.reading_ffbsd_sha_B`**, standard axioms (`O/ffbsd/curve/axioms.txt`: 28 declarations, all
`[propext, Classical.choice, Quot.sound]`), compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b)
against the O-ffbsd-b build; the statement-level coverage check prints
`COVERAGE NOT CLOSED ReaderFFBSDB.reading_ffbsd_sha [UNIVERSE-SPECIALIZED FFBSDShaB.reading_ffbsd_sha_B]`: the claim is
closed at universe 0, not at every universe (OpenAI's `Base.k : Type`; the known universe pattern of STATE step 3).

New Lean, by piece of `runs/2026-12-24T0227Z/O/ffbsd/ROUTE.md` (all in `O/ffbsd/curve/`):

* P4-i, curve link (`CurveBase.lean`, `Compl.lean`, `CurveLocal.lean`):
  `FFBSDCurve.isProjective_of_isProper_of_isQuasiProjective` (general: proper + OpenAI's quasi-projective gives
  projective), `geometricallyConnected_of_geometricallyIntegral` (general, Mathlib only), **`FFBSDCurve.base`** (reader
  B's PROPER curve is an OpenAI `Base`, which asks for PROJECTIVE, through OpenAI's own
  `GoodCurve.quasiProjective`), `places`, `base_K` (`rfl`); **`FFBSDCompl.theta`** (general tool, Mathlib only, any
  Dedekind domain and height-one prime: Mathlib's topological completion's valuation ring into the algebraic
  `AdicCompletion`, `theta_ofR`, `theta_injective`; Mathlib at the pin has no map between the two), **`FFBSDCurve.psi`**
  (reader B's `D.Kv x` into OpenAI's `v.K`) with `psi_algebraMap` (over `K`: it extends OpenAI's `v.loc`).
* P4-iii, reader side (`Landing.lean`): `FFBSDLand.exists_conj` (general, Mathlib only: automorphisms of a separably
  closed field restrict along any embedding of a normal separable extension), `ptMap_comp`,
  **`coboundary_of_locallyTrivial`** (reader B's relational local triviality becomes a coboundary in ANY field receiving
  `K_x^sep`).
* P4-ii, OpenAI side (`LocStalk.lean`, `LocBridge.lean`): **`FFBSDLStalk.act_val`** (general: any generization acts on
  the stalks of `G.et s` by precomposition with `Spec` of its ring map), `alphaA_val`, `gen_onO`, **`EY`** (OpenAI's
  stalk at `pt L Ω'` of `G.et (Spec L → Spec k)` is reader B's `A(O)`), `EY_alpha`, `EY_rho`, **`land`** (the local
  landing: a reader coboundary kills OpenAI's restricted class).
* Assembly (`ShaB.lean`): `FFBSDShaB.place_zero` (one place; `ι : Ω → Ω'` chosen by `IsAlgClosed.lift` so that OpenAI's
  restriction map is reader B's embedding), **`reading_ffbsd_sha_B`**.

**Weakest unchecked step:** for this claim, the blind reading itself (reader B's statement; refereed in run
2026-12-23T0827Z) and the universe: the closure is at `Type`, reader B's claim is for `Type u`. Neither is a gap in the
Lean derivation. The row O176 stays NOT DONE: readers A and C, the rank and leading-term claims, and the other families
of the line are open; CI has not yet run the new modules (coverage-only 51518183349 dispatched at 172cfb83).

Environment: repository reachable (no `add_repo` tool in this session; the clone held a stale local `main`, moved to
origin/main). Lean by elan (4.35.0 for the repository, 4.34.1 for the pin); pin environment `/home/claude/ext/pin`
(`pin_env.sh`); O-ffbsd-b build of coverage run 51478651845 (`fetch_build.sh`, artifact 17737491260, 3,591 oleans);
OpenAI's sources by a sparse clone at 25d68c071. Run 0227Z's modules recompiled locally (8, all OK). Compiles 20-110 s.

## Bottleneck

STATE step 1: the P4 remainder of the Ш link for reader B (curve link, local stalk bridge, local coboundary). A yes closes
the first FunctionFieldBSD reading claim; a no would have named the missing piece. Answer: yes, in one run.

## What we did

1. Curve link, projectivity: `ilean_decls.py … '(?i)projective'` found OpenAI's `GoodCurve.quasiProjective`
   (smooth separated connected curve over a field); proper + quasi-projective gives projective (two compile loops).
2. Completion map: Mathlib has `HeightOneSpectrum.adicCompletion` (uniform completion) and `AdicCompletion` (inverse
   limit) with no map between them; built `theta` from approximation (`exists_approx`, density of `K` plus
   `exists_valuation_sub_lt_of_integer`), level maps `lev n`, `AdicCompletion.liftRingHom`; then `psi` by
   `IsFractionRing.lift` (five loops; a `whnf` timeout from `(places D).symm x` fixed by a structure literal).
3. Reader side of P4-iii (`Landing.lean`, three loops) and OpenAI side P4-ii (`LocStalk.lean`, one loop after a
   notation clash; `LocBridge.lean`, four loops), with OpenAI's `Site.Gen.onLoc_span`, `ofField_onO`, `val_mapO`,
   `AGp.val_map`, `evalOver_mul`.
4. Assembly (`ShaB.lean`): first version timed out (`whnf`, 1.6M heartbeats) at the final `refine` although each part
   compiled alone (bisected with `sorry` variants); fixed by making the local field a theorem parameter instead of
   `let`-bound locals (annex LIV note). Axioms: 28 declarations, standard. Local coverage as quoted above.
5. Manifest line O-ffbsd-b extended with the eight modules; coverage-only 51518183349 dispatched.
6. CI by job ID: run 0027Z's coverage-only 51478651845, job 159085818280: failure as expected for an incomplete line,
   `COVERAGE 0/3`, axioms `0 non-standard` (three lists); run 0227Z's coverage-only 51499885691 still running at 05:30Z;
   judge 51479668365 (run 0027Z's final commit) success; judge 51500536965 (run 0227Z's final commit) running.

## Measure

O176 FunctionFieldBSD: reading claims derived in Lean from OpenAI's frozen theorem with no unproved link 0/9 → 1/9
(3 readers × 3 claims; reader B Ш, at universe 0). Named bridges of reader B's Ш closure built 1/2 → 2/2. General
tools +7 (`theta`, `isProjective_of_isProper_of_isQuasiProjective`, `geometricallyConnected_of_geometricallyIntegral`,
`exists_conj`, `act_val`, `EY`/`land`, `coboundary_of_locallyTrivial`).

## Annex LIV

Evaluation of run 0227Z's experiment (a) (start every outside-lemma search with `ilean_decls.py`): positive. It found
`GoodCurve.quasiProjective` (the whole projectivity half of the curve link, in a directory nobody had read),
`TheoremA.functionBSD` (a theorem, not an instance), `Site.Gen.onLoc_span`, `ofField_onO`, `OverPoint.val_mapO`, each in
seconds.

Repeated pattern fixed (PROMPT working note): a long tactic proof that builds its objects as `let`/`letI` locals
(`L := v.K`, `Ω' := AlgebraicClosure L`, `O := y.O` with algebra instances from `RingHom.toAlgebra`) and ends in
`refine`/`exact` of a lemma about those objects timed out in `whnf` at the declaration, with no error inside the proof;
every part compiled alone, and `have := lemma …` elaborated. Root cause: the unifier compares the lemma's conclusion with
the goal by unfolding OpenAI's `Base.V.loc` (an `IsFractionRing.map`) against `algebraMap` of the `let`-bound instance.
Fix: state the step for an arbitrary field `L` with its algebra as a theorem PARAMETER (and the morphism `φ` with
`hφ : φ = Sp.map (algebraMap k L)`), instantiate it at the call site with `letI` there. It compiled at once. Experiment:
the next closure with local objects starts in this form; record whether a `whnf` timeout recurs.

## Next

STATE step 1: the universe of reader B's Ш claim (the same open point as the Tate and ShaAV readers), readers A and C of
FunctionFieldBSD on the same route (`O/ffbsd/ROUTE.md`), CI 51518183349.
