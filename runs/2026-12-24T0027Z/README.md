# Run 2026-12-24T0027Z

Scheduled. Lock holder from 00:29Z (no `LOCK` at start; `EXTERNAL_LOCK`: none).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: part 2 and part 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the first two pieces of the Ш link between OpenAI's
étale Ш and a blind reader's Galois-cocycle Ш are Lean facts.

**What a scientist can now trust without checking, that they could not before:** that OpenAI's own étale cohomology of
`Spec k` (Godement cohomology on its `EtSite (Sp k)`), for ANY field k (characteristic p included), receives the textbook
Galois cohomology class of a continuous 1-cocycle and sees it as zero exactly when the cocycle is a coboundary. Lean
facts, standard axioms, compiled locally at OpenAI's pin against its library (`O/ffbsd/sha/compile_*.txt`):

* **`FFBSDGal.realize_sep`** (general tool): every discrete continuous `Gal(Ω/k)`-module is the stalk at `pt k Ω` of an
  abelian sheaf on OpenAI's `EtSite (Sp k)`, equivariantly, in any characteristic. OpenAI's `Edge.realize` has
  `[CharZero k]`; the new step is `fixes_of_sep` (an automorphism fixing `E ⊓ separableClosure k Ω` fixes `E`), giving
  `krull_chart_sep`;
* **`FFBSDGal.shortExact`**: for a family `φ : N →+ (Gal(Ω/k) → M)` of continuous cocycles on the stalk `M` of any
  abelian sheaf `A`, `0 → A → E φ → N → 0` is short exact at every point (stalk `M × N`, twisted action);
* **`FFBSDGal.cls_eq_zero_iff`**: the connecting class `cls φ n` is zero iff `φ n` is a coboundary
  (`∃ m, ∀ σ, ρ σ m + φ n σ = m`), from OpenAI's long exact sequence and its sections lemma; **`cls_add`**.

**Weakest unchecked step:** these modules are compiled locally only (no manifest line builds them on CI yet: they are
not yet a closure of a reading), and the identification of OpenAI's stalk `A.et`-at-`pt K Ω` with reader B's
`A(K^sep)` (piece P3 of `O/ffbsd/ROUTE.md`) and the local compatibility (P4) are not Lean facts, so no reading claim of
FunctionFieldBSD is closed; the row stays NOT DONE.

Environment: repository reachable (no `add_repo` tool in this session; the clone held a stale divergent local `main`,
moved to origin/main by `start_run.sh`). Lean 4.35.0/4.34.1 by elan; pin environment `/home/claude/ext/pin`
(`pin_env.sh`, Mathlib d13f23b7, about 6 minutes); O-tatediv-b build of coverage run 51445162163 fetched
(`fetch_build.sh`, artifact 17717905257; no unexpired O-ffbsd artifact; same OpenAI library); OpenAI's sources by a sparse
clone at 25d68c071 (FunctionFieldBSD, Transcendence/Et, Geo, Deep, MumfordTate). Each compile 15-60 s.

## Bottleneck

STATE step 1: the Ш link of FunctionFieldBSD (OpenAI's étale H¹ of Spec K against the readers' Galois cocycles over
K^sep), filed by run 1227Z as "must be built" (no module of the release references Mathlib's group cohomology). A yes
(OpenAI's own cohomology can be computed in Galois terms with its own lemmas) makes the link a sequence of
identifications; a no names a missing theory. Answer this run: yes for the global part. OpenAI's `AbLES`
(connecting maps, long exact sequence, naturality) and `Edge.Gen` (sections = fixed points, sheaf maps = equivariant
maps) carry it; the only missing tool was `realize` in characteristic p, now proved.

## What we did

1. Read OpenAI's cohomology layer from its sources: `Geo/Topos/AbCohom.lean` (Godement `H`), `AbArrow.lean`
   (`D0`, `D1`, `δ0`, `δ1`), `AbLES.lean` (`clLow`, `clLow_eq_zero`, `Arrow.H_clLow`, `ShortExact.conn`, `les`,
   `conn_natural`, `conn_arrow`), `Deep/Kummer/Torsor.lean`, `MumfordTate/H/AJ/Galois.lean` (`Edge.realize`, char 0),
   `FunctionFieldBSD/EtaleCohomology/Field.lean` (`Edge.Gen`, separable charts). Route and pieces: `O/ffbsd/ROUTE.md`.
2. `O/ffbsd/sha/GalRealize.lean`: `fixes_of_sep`, `krull_chart_sep`, `exists_tuple_sep`, `sheets`,
   `sheets_additive`, `realizeSh`, `realizeSh_act`, **`realize_sep`**. Two compile loops.
3. `O/ffbsd/sha/GalExt.lean`: `rho`, `IsCocycles`, `cocycle_one`, `actE0`, `actE`, `actE_lc`, `E`, `C`; transport
   from `pt k Ω` to every point (`app_path`, `inj_all`, `surj_all`, `exact_all`); `iE`, `pE`, **`shortExact`**;
   `secN`, `cls`, **`cls_eq_zero_iff`**, `secN_add`, `cls_add`. About eight compile loops.
4. CI by job ID: run 2227Z's coverage-only 51464585236 still running at 01:40Z (job 159038534473, in progress; job
   159038202901 `list` success); the judge of run 2227Z's final commit, 51465660022: checked (strict) success
   (159042081026), nanoda shards 0-3 success, leanchecker shards 0-3 success, `work` pending.

## Measure

O176 FunctionFieldBSD: pieces of the Ш link proved in Lean 0/5 → 2/5 (P1, P2 of `ROUTE.md`); reading claims closed:
unchanged (0 of 3 readers). General tools: +2 (`realize_sep`, `cls_eq_zero_iff`).

## Annex LIV

Pattern: OpenAI's library proves a general tool under a stronger hypothesis in one namespace (`Edge.realize`, char 0)
and re-proves its neighbours in a weaker setting in another (`Edge.Gen`, separable charts) without the tool; run
1227Z searched for references to Mathlib constants (`bridge_users.py`) and concluded "must be built", which was true for
Mathlib's group cohomology but missed that OpenAI's own Galois description of sheaves on `Spec k` already carries
the Ш link. Fix this run: PROMPT working note (search the outside library for its OWN cohomology API — `les`, `conn`,
`sections`, `hom`, `realize` — before filing a comparison with Mathlib's as missing; a char-0 tool next to a separable
site is ported by replacing its chart with the separable one). Experiment: the next run that files a comparison
"to be built" lists the library's own API for it first.

Second fix (a defect of this run): the final commit 4d3083c8 put the new PROMPT working note above
`## Standing instructions` (the insertion took the first `- **` line, the goal bullets); the commit hook passed and
CI's goal guard failed after the push (judge 51476394688, job 159078005769: "PROMPT.md:7: a working note above
'## Standing instructions'"). Root cause: the guard runs only on CI. Fix: `start_run.sh`'s commit-msg hook now runs
`goal_guard.py` (0.05 s) before `check_commit_msg.py`; control: a note planted at line 7 makes the hook exit 1 with the
guard's message. The note was moved into the notes list in the next commit.

## Next

STATE step 1 (P2', P3, P4 of `O/ffbsd/ROUTE.md`).
