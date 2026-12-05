# Run 2026-12-05T0228Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). O155 (OpenAI's Unique Games / optimal-inapproximability release): the Max-Cut paper's thm:gap has no frozen Lean statement in the release (an undisclosed coverage gap, run 2026-12-04T0628Z). This run proved it in Lean, as each of the three blind readers read it, from theorems that OpenAI's library proves. It also closed five more frozen-statement readings for readers A and C.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **"The Max-Cut paper's thm:gap holds for every rational t ∈ (0,1), as three independent readers state it" is now a Lean theorem.** It is proved from theorems in OpenAI's library, not from a frozen stub. The three closures use only the standard axioms, with no `sorryAx` anywhere (`MCB.closure_B_reading_maxcut_gap`, `closure_A_reading_maxcut_gap`, `closure_C_reading_maxcut_gap`). Reader B's line **O-mcgap-b PASSED with leanchecker 4/4** (47471615233). That run rebuilt OpenAI's library from source at its pin, checked every module's axioms (0 non-standard), and ran nanoda on 16,631,764 export lines. So the release's coverage gap is in what it presents as frozen, not in its mathematics. The paper's hypothesis ε < (t − B(t))/4 is never used.
- **The new analytic core, `MCGap.gap_core`** (`runs/2026-12-05T0228Z/O/mcgapB/GapCore.lean`). For every rational t ∈ (0,1) and every ξ > 0, OpenAI's polynomial-time machine (`theorem11` followed by the long-code grid printer) satisfies:
  - completeness: maxCut/scale ≥ (1+t)/2 − ξ;
  - soundness: maxCut/scale ≤ (1+B(t))/2 + ξ;
  - scale ≤ n²;
  - a new edge bound, E ≤ scale·(1+ξ), proved from `pairCutCount_discrepancy`.
  Before this run, OpenAI's library proved these bounds only for the one t that `exists_grid_gap_parameters` picks.
- **Normalisation to total weight 1 needs no gcd.** Every edge and every padding loop gets weight 1/M, where M = max(scale, E). The reader's maximum cut is then maxCut/M (`normB_maxCut`, `normA_Val`, `normC_maxCut`). The graphs are printed by word-level stack machines that emit a pair stream with unary counts (`MCB.genComp`, 200(|w|+1)² steps; `MCB.genEComp`, 400(|w|+1)²), followed by each reader's counting machine.
- **Five more O155 readings are closed from OpenAI's frozen statements** (compiled at the pin; replays dispatched):
  - reader C's `reading_vc_gap` (`O/vcC/`, from `explicit_cover_gap`);
  - readers A's and C's `reading_minuncut_main` (`O/muA/`, `O/muC/`, from `MinUncut.main`);
  - readers A's and C's `reading_dfvs_main` (`O/dfvsA/`, `O/dfvsC/`, from `DirectedFeedback.main`).
- **General tools** (annex LIV):
  - `scripts/external/fetch_build.sh` downloads a replay job's build of an outside library, and `scripts/external/pin_compile.sh` compiles a closure against the library's internal modules in seconds. Until now a claim proved only inside the library was out of reach here, because the library is 372 modules on 2 cores.
  - `check_manifest.py` now rejects a line whose extra files import an unlisted challenge module (O-mcgap-a and O-mcgap-c failed for this reason, 47473717899).

**Weakest unchecked step:** readers A's and C's thm:gap closures and the five frozen-statement closures are not yet replayed. Their lines were in their replay jobs at 04:20Z: O-mcgap-a and O-mcgap-c (47476688233), O-vc-gapc (47474919444; replay job PASSED, leanchecker running), O-minuncut-a and O-minuncut-c (47476615509), O-dfvs-a and O-dfvs-c (47477881901).

## Start
- Scheduled run, 02:28Z (session start 02:31Z). There was no `LOCK` and no `EXTERNAL_LOCK`; this run took `EXTERNAL_LOCK` at 02:32Z (6f1c2c17), with a `heartbeat.sh` loop.
- Environment:
  - The repo was reachable. `add_repo` was not exposed, and the session clone was on a stale `main`, which was reset to origin/main.
  - Lean 4.35.0 and the Mathlib cache came from `start_run.sh`.
  - OpenAI's release was cloned at 3344da5 into `/home/claude/ext/oai`. The pin environment came from `pin_env.sh` (Lean 4.34.1, Mathlib d13f23b).
  - **OpenAI's MaxCut library build** came from O-maxcut-a's replay artifact (15871413566, 360 MB).
  - 2 cores, 7 GB.
- `start_run.sh` reported:
  - `stale_verdicts.py`: CANDIDATE DONE 1 (O5) and RE-DISPATCH 7.
  - `rerun_lost.sh` re-ran the lost shards of O-ugc-c (1, 4) and O-vc-gapa (1). Both runs then PASSED 4/4.

## Bottleneck (and what a yes or a no would change)
Reader B had one open O155 reading, `reading_maxcut_gap` (thm:gap). The release has no frozen statement for it, and run 0028Z's read-only fork found that the library proves its analytic core.
- **Yes:** a claim missing from the frozen statements is closed from the library's own theorems. That changes what an "undisclosed coverage gap" finding means (the statement is missing, not the proof), and the same route serves readers A and C.
- **No:** the exact missing link is named.

## What we did
1. **Library side:** `MCDefs.lean` and `GapCore.lean` (fork C). They give `edge_bound`, `grid_edge_bound`, `scale_le_sq` and `gap_core`, built as `OptimalMaxCut.main` is built, but with t given and `exists_weighted_soundness t`. `InMC.lean` gives `lang_fbits`: reader B's words through `InB.T` land in the library's 3SAT language.
2. **Reader B** (forks A and B, then the glue):
   - `IfaceMCB.lean` defines the pair stream `stream` and the typed domain `Raw` (scale ≤ n²).
   - `NormB.lean` gives `normB`, `normB_total`, `normB_maxCut` and `ub_stream`.
   - `Gen1–5.lean` give `genComp`: 12 stacks; Horner in unary for n and s; E as half the `true` entries; M and P; rows; padding rows.
   - `GlueB.lean` composes `InB.T ; gap_core's machine (re-typed) ; genComp ; ubComp`, with the arithmetic `yes_arith` and `no_arith`.
   - Line O-mcgap-b: **PASSED, leanchecker 4/4**.
3. **Readers A and C** (forks D, E, F):
   - `IfaceE.lean` defines `streamE c`, an edge-list stream with n+1 vertices and the P loops on vertex n.
   - `GenE1–5.lean` give `genEComp c`.
   - `NormA.lean` and `GlueA.lean` give reader A's side (`langA` through `UGA.inA`); `CNorm.lean`, `CIn.lean` and `CGlue.lean` give reader C's side (`langC` through `UGC.inC`).
   - The bindings are `BindA.lean` and `BindC.lean`. The lines are O-mcgap-a and O-mcgap-c; they were re-dispatched after the manifest fix (item 6).
4. **Reader C's VC gap** (fork G, `O/vcC/`): `VCC.convC = ubC 0 ∘ gS ∘ VCA.F` reuses run 0028Z's converter from the frozen word to reader A's code, plus `tau_toSC` and `encFormula_eq_VCC`. Line O-vc-gapc.
5. **Min-UnCut and DFVS for readers A and C** (forks H, I, J, K):
   - `O/muA/` and `O/muC/`: a prefix machine for K, edge-list converters, and `optUncut` transport.
   - `O/dfvsA/` and `O/dfvsC/`: NP transport into the challenge's `InNP`, unary-to-pair-stream converters, and `dfvs` transport. Reader C's converter is total, by a potential argument.
   - Lines O-minuncut-a, O-minuncut-c, O-dfvs-a and O-dfvs-c.
6. **Annex LIV:**
   - `fetch_build.sh` and `pin_compile.sh`, tested end to end (fetch, link, compile `GapCore`).
   - A PROMPT working note on the route for claims that are proved only in the library.
   - `check_manifest.py`: every import under the challenge's root must be the line's challenge or listed with `@`. Over 263 lines it found exactly the two broken lines.

## Measure
- O155 readings closed in Lean: +8 (thm:gap for A, B and C; reader C's VC gap; Min-UnCut main for A and C; DFVS main for A and C).
- Reader B's open O155 readings went from 1 to 0. Every reading of reader B is now closed; all but `reading_maxcut_gap` were already replayed, and that one replayed this run (O-mcgap-b).
- Claims the release proves but does not state as frozen, now closed in Lean: 0 → 1 (thm:gap, three readers).
- New Lean: 13 Lean files from forks A–C plus the glue (`mcgapB`), 13 for readers A and C (`mcgapAC`), and 3 + 6 + 6 + 3 + 5 in `vcC`, `muA`, `muC`, `dfvsA` and `dfvsC`. All use standard axioms with no `sorry`; the binding modules on frozen stubs carry only the stub's `sorryAx`.
- Time:
  - 02:31Z–02:50Z: start, environment, library artifact.
  - 02:50Z–03:12Z: forks A–C and the glue (reader B closed at 03:13Z).
  - 03:13Z–03:30Z: readers A and C.
  - 03:35Z–04:15Z: forks G–K.
  - 04:15Z on: records.

## Next
- Read the replays: O-mcgap-a and O-mcgap-c (47476688233), O-vc-gapc leanchecker (47474919444), O-minuncut-a and O-minuncut-c (47476615509), O-dfvs-a and O-dfvs-c (47477881901). Record each in the O155 row; a failure gets its cause fixed and the line re-dispatched.
- O155 is still open for readers A and C:
  - `reading_vc_hardness` and `reading_vc_hardness_unless` / `reading_vc_2eps`;
  - `reading_minuncut_approx` / `reading_minuncut_C` and `reading_minuncut_2cnf`;
  - `reading_dfvs_approx`.
  All need a checker that counts the distinct vertices of the algorithm's output list (`toFinset.card`; readers A and C return lists that may repeat vertices) and Cook–Levin in the reader's model (`bridgeA_cookLevin` exists; reader C's must be checked). Build that distinct-count checker once as a general machine, then do the six readings.
- O-sqdiff (nanoda out of memory, named), O-sunflower 47447531212, and the 47461021919 second attempts.

## End
- `EXTERNAL_LOCK` was released at the final commit and the heartbeat loop stopped. Message to Alexander (L.2): none. These are closures; no mismatch or false claim was found.
