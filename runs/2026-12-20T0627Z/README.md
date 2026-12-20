# Run 2026-12-20T0627Z

Scheduled; LOCK from 06:45Z (no lock held at start; 0427Z had released).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: part 2 (the system on AI science it did not produce: OpenAI's claimed proofs of 2026-12-19, finiteness of Sha for abelian varieties over number fields, BSD over function fields, Tate for divisors on surfaces) and part 3 (what the gates say about them).

**What a scientist can now trust without checking, that they could not before:** OpenAI's Lean proof that the Tate–Shafarevich group of every abelian variety over every number field is finite (`SAV.AbVar.finite_tateShafarevich`, rev 25d68c071) is machine-checked by our replay: its statement is declaration-for-declaration the challenge's (28 declarations, 0 differences), it uses only the three standard axioms (direct walk of 224,267 constants), and the independent checker nanoda accepted the whole export (74.5 million lines); the second kernel (leanchecker, 16 shards, run 50594124960) is running. Whether the statement says the Tate–Shafarevich conjecture is a judgment link: the main session and two referees of two models (Sonnet, Opus) read it as exactly that, with every definition now printed. Also: every definition the FunctionFieldBSD and Tate statements depend on is now printed and read (no degenerate witness found).

**Weakest unchecked step:** the fidelity of the three O176 statements rests on readings (one main session, two referees per statement, no blind Lean closure possible: Mathlib has no Sha, étale cohomology or Néron models); for ShaAV, Mathlib's own `continuousCohomology` (new, upstream) is trusted as the meaning of H¹. Overall unchanged: the excerpt check of 67 DONE rows (needs the manuscripts) and the 252 declarations of the five kernel-heavy lines only nanoda has checked.

Environment: repository reachable; no `add_repo` tool in this session (ToolSearch found none), so the existing clone was used (detached HEAD at a stale origin/main; `main` checked out and fast-forwarded 29 commits; `start_run.sh` with `nohup`). Lean 4.35.0 (elan, local). Pin environment (Lean 4.34.1, Mathlib d13f23b) built at `/home/claude/ext/pin` from the two-file stub. CI working, read through `gh api`. openai/math not read: every print below is from our own replay artifacts (challenge .oleans, and O-shaav's full build). Auto mode refused nothing.

## Bottleneck

The five O176 replays (OpenAI's newest claims, all open conjectures) were running after run 0427Z's fix; the open fidelity links were 20 unprinted definitions behind FunctionFieldBSD, the place families and Galois topology behind ShaAV, and no referee for Tate. A PASS without those links read would be a kernel fact about a statement nobody had fully read.

## What we did

1. **O-shaav replay PASSED** (50584079620, job 156083519425, 06:41Z): match (`compare_decls`: 28 reachable challenge declarations, 0 differences; 14 auxiliary `_proof_` and instance declarations type-compared), standard axioms (#print axioms and direct walk), nanoda OK. leanchecker: the workflow runs it only after the whole matrix (three lines still building), so it was dispatched on the same build at once (`LC_FROM_RUN=50584079620 LC_SHARDS=16`, run **50594124960**). The proof (`shaav_proof_term.txt`): the comparator group injects into OpenAI's own `A.Sha k`, whose finiteness is `SAV.main : SAV.Theorem1_2` (module `OAI.NumberTheory.ShaAV.Finiteness`); closure 5,494 modules, 694,613 lines, external packages Mathlib and Lean only.
2. **Every unprinted definition printed at the pin** from the challenge .oleans (`O/bsd/frozen_*` of this run, `FROZEN_AUDIT_3.md`): 90 FunctionFieldBSD definitions (Line, Coboundary, orderAt, Component.Fixed, Family0/AlgTrivial/reindex, ResidueAction/Inertia/Geometric/semi, LieBundle, InverseImage.pull, Sheaf.H, ...); the cast `(↑ℓ : Curve.K B) ≠ 0` (ℓ = p excluded); every `B.Generic` instance is `Curve.canonical`; `Projective` is a closed immersion into Y × Proj ℤ[x_ι]; Tate's Gm, Extension, Kummer, InverseImage, `pull` (a definition from the left adjoint), `onSections` (the adjunction transpose); ShaAV's places (`InfinitePlace k`, `HeightOneSpectrum (𝓞 k)`), Krull topology on the absolute Galois group (by `rfl`), discrete A(k̄), Mathlib's continuous cochains.
3. **Three referees of a second model (Opus)**, each shown only printed text (`O/bsd/referee/*_OPUS.md`): FunctionFieldBSD FAITHFUL WITH GAPS (all witnesses pinned; Frobenius convention checked independently: the operator is the pullback along the relative Frobenius, giving det(1 − Frob_geom q_v^{−s})); Tate FAITHFUL WITH GAPS after a second round (its one degenerate witness, `pull := 0`, is impossible: `pull` is a definition; its last three gaps were then printed); ShaAV EQUAL WITH GAPS after a second round (places confirmed; remaining gaps are Mathlib definitions, which would make the statement stronger if wrong).
4. **Lean judge 50588250854** of run 0427Z's final commit: "checked (strict)" PASSED (the `StatementDeps.lean` fix works), leanchecker and nanoda shards of Checked passed; "work" still running at the end of this record.
5. **O-sunflower** (O14): coverage 50559827452 timed out at 320 minutes building `Computability/BorderVNP/*` (up to 9 GB per module), its build uploaded; full replay re-dispatched, resuming (**50591419080**).
6. **Annex LIV: `compile_closure.sh` reads outside options with `lakefile_conf.py`** (`--dflags`: the package's options plus every library option merged, exactly what the replay gives our closure libraries), not a second regular expression; an unreadable lakefile fails the local compile as it fails step 0. Control (7) in `replay_header_test.sh`; checked end to end on a planted lakefile at the pin (autoImplicit off reached the closure).

Not done: no closures of the BSD readings (O-bsd still building, 50586816780); O-shafin, O-ffbsd, O-tatediv still building (50584079620). No reviews or commentary of the release read (blind rule; the statement verdicts are not closures, so the rule still holds).

## Measure

1 outside claim of an open conjecture passed match, standard axioms and one independent kernel (second kernel running); 3 statements of O176 with every definition printed (was 2 of 5 fully printed); 6 referee reports on O176 from two models (was 2 from one); 0 judgment links closed in Lean; 1 duplicate option parser removed from our tools.

## Annex LIV

- Observation: the workflow's leanchecker job waits for every replay of its matrix, so one fast line's second kernel waited on three slow builds (up to five hours). Used `LC_FROM_RUN` by hand this run. Experiment for a later run: if this recurs, make `external.yml` start each line's leanchecker shards when that line's replay ends (per-line jobs instead of `needs: replay` on the matrix).
- `compile_closure.sh`: one parser for outside lakefiles (see 6).
