# Run 2026-12-02T0028Z (external test long run: target O O67–O78, replay gates, pin drift)

**THE RESULT:** part 2 and part 3 (the trust system on AI-produced mathematics it did not make, and what its gates
catch). Nine more families of OpenAI's 6 October release were read blind by three models and closed in Lean against the
frozen statements: Sidorenko counterexample (O67, 3/3, with the frozen exponent 66 proved to be the edge count of the
frozen pattern), Barnette's conjecture (O68, 3/3, three planarity encodings bridged to OpenAI's plane embedding), smooth
isometric immersions into ℝ⁴ (O69, 3/3), dimension reduction in L_p (O70, 8 of 10 reading theorems), the Foulkes–Howe
map (O71, 0: Mathlib gap), the Gotsman–Linial bound (O72, 3/3, replay PASSED), uniform sparsest cut (O73, 3/3, with the
Goemans–Linial minimum proved attained), planar halving lines (O74, Theorem 1.1 3/3) and the finitely presented
periodic group (O75, 5/5, DONE); O76–O78 (Naimark, hot spots, metric-entropy duality) read, O78 reader C closed. No
mismatch of a Lean statement with its claim, but two undisclosed gaps between what OpenAI presents and what its Lean
states: (1) an index overstatement One undisclosed overstatement in OpenAI's index, found by putting the
index's second manuscript in front of the readers and confirmed by a second reader: CONTENTS item 247 presents a
residually finite group with 2-power orders under its Lean link; the Lean states only periodicity (this corrects our
own index check, which had called 247 disclosed); (2) O77's Lean (hot spots) covers only eigenfunctions assumed smooth
up to the boundary, while its scope document says "every" eigenfunction (true by elliptic regularity, which is not
formalized). Undisclosed minor coverage gaps: O67 and O72 corollaries. And the run
found five defects in the trust system's own replay gates (one of them its own, the same run), fixed each generally,
and built a gate for a failure mode no run had checked: a Mathlib name meaning different things in the readers' Mathlib
and at the outside project's pin.

**What can a scientist now trust without checking it themselves, that they could not before?** (1) That the Lean
statements of O67, O68, O69 and O72 say what three independent blind readings of the manuscripts say (Theorem 1.1),
and O70's for reader B and for all but one finite-n existence claim of A and C; each link was a proof, not a glance
(a 22-face table equal to OpenAI's by kernel evaluation; three different plane-drawing definitions each giving
OpenAI's; `MemLp` functions with integral distances carried to `Lp`; Steinberg presentations proved isomorphic; the
Goemans–Linial minimum attained by compactness). O73's, O74's and O75's Theorem 1.1 likewise. O72 is the first family
of the run with its replay complete (match, axioms with the closures, nanoda, leanchecker 4/4). (2) That the replay judge now checks the axioms
of every declaration of a program-written closure module, not only the ones its author printed, and accepts an
instantiation with a frozen theorem only when that theorem is verified on the same line. (3) A generated page,
`validation/EXTERNAL_REPLAY_STATUS.md`, says from the CI record which outside proofs replayed completely: before this run
five days of results (about 40 replays) were in no file.

**Weakest unchecked step:** the "kept (presumed)" pin-drift classifications. The drift gate ran on all 74 target-O
Readings modules (CI workflow `drift.yml`, run 46798081856): one definition changes meaning at OpenAI's pin
(`IsMulTorsionFree`, O45, handled); the rest are Lean core, decidability or class projections (kept) and about a dozen
instances whose differences are presumed proof-only but not yet shown so (needs a proof-erasing fingerprint).

## Start
- 00:28Z. Scheduled firing. `EXTERNAL_LOCK` (run 2026-11-27T1828Z, heartbeat 2026-11-27 20:05Z) and `LOCK` (run
  2026-11-27T2001Z, heartbeat 20:03Z, which never produced a record) were five days old: this run took over the external
  test as the long run (6ed5b50). No run since 2026-11-27 20:05Z.
- Env: repo ok (`add_repo` not exposed; clone present, push works). Local Lean installed (elan, 4.35.0, Mathlib cache).
  openai/math cloned at the pin 3344da5 (`/home/claude/ext/math`, blobless); a second Lean project at OpenAI's pin
  (4.34.1, Mathlib d13f23b, cache) for the drift gate (`/home/claude/ext/pin`). The container was restarted once
  mid-run (a command was killed, exit 137; nothing lost: the work tree survived).
- Bottleneck: run 1828Z left the O67–O69 brief committed with no readers run, and about 40 replays of runs 1628Z and
  1828Z finished after it last looked. A yes (they passed) turns rows to DONE; a no names a defect of OpenAI's or ours.

## What we did
1. O67–O69: readers A (Opus), B (Sonnet), C (Haiku) on run 1828Z's brief; readings committed alone (e843ed4); closures
   compiled locally (`runs/2026-11-27T1828Z/O/{sidorenko,barnette,immersion}/closure/`), standard axioms; replays
   O-sidorenko, O-barnette, O-immersion.
2. Replay reconciliation. Of the failed lines: three failed on the axiom gate (a helper module with no `#print axioms`),
   five on closures instantiated with the frozen theorem's name (in a replay that name is the challenge's `sorry`),
   one (O45) on a Mathlib definition that means something else at OpenAI's pin, one (OstmannComplete) on our step 0
   matching outside libraries by package name only (the library `BernoulliRegular` is a `lean_lib` of AINTLIB: our
   defect, which read like a defect of OpenAI's release), the rest on infrastructure (runner shutdowns, timeouts).
   Fixes: `scripts/external/module_axioms.lean` (every declaration enumerated; verified targets are leaves); step 0
   resolves outside libraries by `lean_lib`; O45 replays without reader C. Re-dispatched every non-PASSED line.
   Results: the eight lines that failed on the gate now pass (CI 46783431424, 46784484141).
3. `scripts/external/replay_status.py` → `validation/EXTERNAL_REPLAY_STATUS.md` (generated from CI).
4. Pin-drift gate: `scripts/external/drift_fingerprints.lean`, `scripts/external/pin_drift.sh`. Control: O45's readings
   report `IsMulTorsionFree` (unique roots at the pin, commuting roots here) among 5 direct differences. Sweep started.
5. O70–O72: brief committed alone (38948f6), readers, readings committed alone (11fa3ae), closures for O70 and O72,
   O71 blocked (Mathlib's `SymmetricPower` has no link to `SymmetricAlgebra`); replays O-lpdim, O-foulkes, O-ptf.
6. A defect of this run's own gate: under `set -e` a failing `module_axioms.lean` stopped `replay.sh` before it printed
   the failing declaration (O-kadison); fixed (34bd6f6), re-dispatched; and the gate now requires the module check's
   summary line, so a crash midway cannot pass on a partial list (6d9419a).
7. O73–O75: brief (32230c1) with both manuscripts of CONTENTS item 247; readers; readings committed alone (2ce94bd);
   closures O73 3/3, O74 Theorem 1.1 3/3, O75 PAPER 1 Theorem 1.1 5/5; replays O-sparsecut, O-halving, O-burnside.
   Index item 247 re-read by an independent Sonnet reader: residual finiteness and 2-power orders are neither stated
   nor disclaimed (row O75; the index check's entry corrected, the old entry kept).
8. Run 2026-12-02T0228Z took the stale `LOCK` for the normal rotation at 02:28Z; from then on this run left `STATE.md`
   to it.

## Measure
- Target O families read this run: 9 (O67–O75). Headline statements closed by every reader: 7 (O67, O68, O69, O72,
  O73, O74 Theorem 1.1, O75 PAPER 1); reading theorems closed: 47 (O70 8 of 10; O71 none, blocker).
- Families DONE (statements closed and replay complete): see the status page; O72 at the time of writing.
- Replay lines PASSED: 69 of 105 at the start of the run (generated page); see the page for the current count.
- Gate defects found and fixed in the run: 4 (axiom gate, frozen-name instantiation, library resolution, silent exit).

## Next
For the run that takes over the external test (`STATE.md` 4e has the same first steps; run 2026-12-02T0228Z held
`LOCK` from 02:28Z, so this run did not update `STATE.md` after that):
1. `python3 scripts/external/replay_status.py`; for every line PASSED whose family's statements are closed and whose
   drift is classified, write DONE in its row. Lines whose leanchecker shards were still queued at the end of this run:
   O-sidorenko, O-barnette, O-immersion, O-sparsecut, O-twoway-*, O-liveness, O-elliott-*, O-turing, O-hochschild,
   O-kadisonkastler, O-thintree-algo, O-ostmann-complete, O-naimark, O-hotspots, O-entropy.
2. O78 readers A and B: transport along `EuclideanSpace.equiv` (inner product = `pairing`; finset covers = `Fin M`
   covers; body, polar, cube preserved), as in reader C's closure (`runs/2026-12-02T0028Z/O/entropy/closure/`).
3. O76 closures (no attempt yet); O77 conditional closure with boundary regularity as an explicit hypothesis.
4. O74 Theorem 1.2 in Lean (tested, 5,895 cases), O71 (isomorphism `Sym[ℂ]^n V ≃ₗ` degree-n part of `SymmetricAlgebra`).
5. Drift: a proof-erasing fingerprint (MetaM `isProof`) to settle the "presumed" entries; run `drift.yml` with
   `only` on each new family before its DONE.
7. Read the Lean judge run 46801060603 (judged push 6e70258 of this run's records; in progress at the end of the run).
6. Next unread scope documents, smallest first (149 mass-action, 215 O(3) continuum limit, 326 cotype, 081, 334, ...).
