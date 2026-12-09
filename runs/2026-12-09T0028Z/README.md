# Run 2026-12-09T0028Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). O155, OpenAI's Unique Games / optimal-inapproximability release (five papers, 38 blind readings by three readers): this run closed the last three open readings in Lean, so every reading of every reader is now proved from OpenAI's frozen statements or library theorems.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **Every one of the 38 O155 readings is a Lean theorem.** These cover the UG conjecture form, Max-Cut main and gap, VC gap/hardness/2−ε, Min-UnCut main/approximation/2CNF corollary, and DFVS main/approximation, for readers A (12), B (14) and C (12). Each is proved from OpenAI's frozen theorems or library proofs, plus our machines and Cook–Levin in the reader's model.
- **Closed this run:**
  - reader C's `reading_minuncut_2cnf`;
  - reader A's `reading_minuncut_2cnf` (the release has no Lean statement of this corollary);
  - reader C's `reading_maxcut_main`, which no earlier record listed as open.
  All three compile at OpenAI's pin with the standard axioms. The binding modules' only other axiom is the challenge stub's `sorryAx`, which the replay replaces with OpenAI's proof.
- **Replays read this run, all PASSED with leanchecker 4/4:** O-mcgap-a, O-mcgap-c, O-vc-gapc, O-vc-hardc, O-vc-harda2, O-dfvs-a, O-dfvs-c, O-dfvs-apxa, O-dfvs-apxc, O-minuncut-a, O-minuncut-c and O-minuncut-capxa. Readers A's and C's thm:gap closures, which rest on theorems inside OpenAI's library, are therefore replayed.

**Weakest unchecked step:** four lines are not yet replayed: O-minuncut-2cnfa and O-minuncut-2cnfc (48209442652), O-maxcut-c (48211428308), and O-minuncut-capxc (re-dispatched as 48209854404 after its re-run shard found its build artifact expired). Until all four pass, O155 is a DONE candidate, not DONE. A judgment point also remains: readers A's and C's simple-graph readings are weaker than the paper because of the curried `Sym2.mk` reader defect (proved on 2026-12-04). Reader B's faithful readings are closed and replayed.

## Start
- Scheduled run, 00:28Z. Both locks were dead, so this run took both and recorded the takeover (77b60158).
  - `EXTERNAL_LOCK`: run 2026-12-05T0228Z, heartbeat 05:02Z.
  - `LOCK`: run 2026-12-05T0428Z, heartbeat 04:37Z. That run left nothing but its lock commit.
- **No run had happened between 2026-12-05 05:10Z and 2026-12-09 00:28Z** (four days; nothing in the repository says why).
- Environment:
  - The repo was reachable; `add_repo` was not exposed, and the clone was already on origin/main.
  - Lean 4.35.0 came from `start_run.sh`.
  - OpenAI's release was cloned at 3344da5, and the pin environment was built with `pin_env.sh` (Lean 4.34.1, Mathlib d13f23b; about 10 min).
  - Every replay build artifact had expired (two-day lifetime). O-minuncut-capxa was re-dispatched to get one (48198190134), and it was fetched at about 01:50Z.
  - 2 cores, 7 GB.
- Run 0228Z's README said "lock released", but that run committed eight more closures after its records (04:35Z–05:10Z) and then ended. `EXTERNAL_O.md` did not have them; this run recorded them in the O155 row.

## Bottleneck (and what a yes or a no would change)
Three O155 readings were still open: reader C's 2CNF corollary (one converter missing), reader A's 2CNF corollary, and reader C's Max-Cut main. A missing converter or decider is a named NOT DONE link.
- **Yes:** the whole family moves to a verdict that rests on replays only.
- **No:** the exact machine that cannot be built is named.

## What we did
1. **Reader C's 2CNF converter** (`O/mu2cnfC/Conv.lean`, `MU2CC.convComp2`).
   - Pipeline: frozen `Output.bits` → run 0228Z's pair stream → `TM2Dup.dup` → one finite-state transducer → `UGC.ubCComp`.
   - On the pair-coded first copy, the transducer skips the vertex count, doubles the edge count, writes sign `false` before every endpoint and drops the threshold. On the plain second copy it writes sign `true`.
   - `conv_spec` proves that the output is reader C's `encTwoCNF (cnfC (toC G))`.
   - The binding `MU2CBind` was compiled at the pin with the O-minuncut-capxa build.
2. **Reader A's 2CNF corollary** (`O/mu2cnfA/`, worker 1):
   - `cnfA`, `optDel_le` and `optUncut_le_card`;
   - the converter `MU2AC.convA`;
   - the decider glue `MU2A.inP_of_approx`, which imports none of OpenAI's library (helpers copied);
   - the closing module through `VCHB.inP_threeSAT` and `bridgeA_cookLevin`, and the binding.
3. **Reader C's Max-Cut main** (`O/maxcutC/`, worker 2):
   - the converter `MaxCutC.convComp`, which drops the scale frame and then reuses run 0228Z's Min-UnCut converter;
   - `cross_toCM` and `maxCut_toCM`;
   - an indicator decider with reader B's cut checker, then `closure_C_GWconst` and `bridgeC_cookLevin`.
4. **Records:** the O155 row now carries run 0228Z's unrecorded closures, today's replays and the three closures. The status page was regenerated. Lines O-minuncut-2cnfc, O-minuncut-2cnfa and O-maxcut-c were added and dispatched.
5. **Annex LIV:**
   - **`rerun_lost.sh`:** it prints `RE-DISPATCH <run>: scripts/external/dispatch.sh <lines>` for a re-run shard that failed on an expired build artifact. Re-running such a shard can never pass.
   - **Silent-test fix:** `grep -q` inside a pipeline under `pipefail` reads a hit as a miss when the writer dies of SIGPIPE, which made the new test silently false. The same pattern sat in two refusal checks of `restore_checked_build.sh` (symlinks/empty oleans; archive paths outside `.lake/build`); all three are fixed.
   - **`start_run.sh`:** it lists a dead lock holder's commits made after its README, so unrecorded results are found the next time.
   - **PROMPT working note:** after a gap of more than two days, dispatch first, compile library-free modules meanwhile, and keep Cook–Levin in a small closing module.

## Measure
- O155 readings closed in Lean: 35 → 38 of 38. The count of 35 includes run 0228Z's eight late closures, now recorded.
- O155 lines replayed 4/4: +12 read this run. Four lines are pending.
- New Lean this run: 2 + 5 + 3 modules, about 1,300 lines. All use the standard axioms, apart from the stubs' `sorryAx` in the three bindings.
- Time:
  - 00:28Z–01:00Z: start, locks, environment, pin env, and the reader C converter written.
  - 01:00Z–02:00Z: compile chain (one ordering mistake in `compile_closure.sh` usage cost a rebuild); worker 1 ran 00:55Z–02:05Z.
  - 02:00Z–02:15Z: worker 2 (10 min), manifest lines and dispatches.
  - 02:15Z on: records.

## Next
- Read 48209442652 (O-minuncut-2cnfa, O-minuncut-2cnfc), 48211428308 (O-maxcut-c) and 48209854404 (O-minuncut-capxc). If all four pass with leanchecker 4/4, write the **O155 verdict**:
  - Statement level: every reading closed and replayed.
  - Findings: the undisclosed coverage gaps (thm:gap and cor:min-2cnf-deletion have no frozen statement but are derivable, and are now derived; the P = NP sentences need Cook–Levin, which the release proves but does not connect), plus the reader defect for A and C.
  - Decide DONE / NOT DONE under the item-2 rule: at least one faithful reading (B) per link, closed. Then message Alexander (L.2) with the verdict.
- Then the stale rows of `stale_verdicts.py` (RE-DISPATCH 5) and the next target-O family.
