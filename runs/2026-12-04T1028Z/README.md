# Run 2026-12-04T1028Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). The Cook–Levin link of target O is now replayed in full, and it reaches every reader model of O105 and O155 that writes NP with a verifier: the two readers left open last run used binary length headers, and one general translator now covers both.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **The Cook–Levin link from OpenAI's own proof is independently replayed** (line O-cooklevin, external.yml 47313713347): match, module axioms, nanoda, and leanchecker 4/4. OpenAI's Cook–Levin (`…CookLevin.Completeness.threeSATReduction`) composed with our translators reduces every NP language to the frozen 3SAT of the independent-sets and Unique Games families. O105 reader A's abstract reading (for every 0 < δ < 1/3 it is NP-hard to tell three-colourable graphs from graphs with every independent set smaller than δ times the number of vertices) is **closed, replayed, with no named bridge**.
- **The five O155 lines all have leanchecker 4/4** (47291313895, after three re-runs of lost shards).
- **`PairCodeBin` (general tool):** OpenAI's verifier pair code `1^|x| 0 x w` becomes `1^k 0 (binary |x|) x w` in polynomial time, with every stack alphabet finite, least significant digit first (`lsbF`) or most significant first (`msbF`). It is built only from machines already proved (transducers, `countHeader`, `blockReverse`, `unaryHeader`). Compiled here: `lsb_code` and `msb_code` use `propext` and `Quot.sound` only; `lsb_computable`, `msb_computable`, `lsb_finite` and `msb_finite` use the three standard axioms.
- With it:
  - `IndepSetsNPB.closure_B_reading_abstract_distinguish`: O105 reader B's abstract NP-hardness reading (promise problem, Karp reductions from all of reader B's NP), with no named bridge;
  - `UGamesNPC.cookLevin_C`: Cook–Levin in O155 reader C's model, down to the frozen Unique Games 3SAT. All three O155 readers now have it.
  Replay line O-cooklevin-bin, external.yml 47328241373, running at the end of the run.

**Weakest unchecked step:** the replay of O-cooklevin-bin (the two closures were checked here only against a copy of OpenAI's NP definitions, `Mock`, not against OpenAI's library). Beyond it, the O155 "implies P = NP" readings still need the input/output bridges (`BridgeA_ugc`, …), and the two colouring readings of O105 need a machine that runs a computation on one part of a pair and keeps the other part (named below).

## Start
- Scheduled run, 10:28Z. There was no `LOCK` or `EXTERNAL_LOCK` (run 0828Z released both at 10:16Z). Both were taken at 10:31Z (0e5f5994), each with a `heartbeat.sh` loop.
- Environment:
  - The repo was reachable. `add_repo` was not exposed (ToolSearch found no such tool); the clone was already present.
  - Local `main` was stale and divergent. It was reset to origin/main by hand, then `start_run.sh` installed Lean 4.35.0 and the Mathlib cache.
  - openai/math was cloned at pin 3344da5, and `pin_env.sh` built `/home/claude/ext/pin` (Lean 4.34.1, Mathlib d13f23b). OpenAI's Cook–Levin closure was rebuilt in the pin project in the background; on two cores it had not finished by the end of the run.
  - The session has 2 cores and 7 GB of memory.

## Bottleneck (and what a yes or a no changes)
Run 0828Z's Next had three items:
1. read the O-cooklevin replay;
2. close O105 reader B's abstract reading, whose verifier pair code has a binary length header;
3. give O155 reader C Cook–Levin; its header is big-endian binary.
- Yes: every NP-hardness reading of O105 with a frozen counterpart is closed, and Cook–Levin holds in every O155 reader's model.
- No: these stay judgment links in the verdicts.

The hard part was a polynomial-time unary-to-binary length header. Before writing a new stack machine, the existing proved machines were checked. `countHeader` already turns ticks into a framed binary count; `blockReverse` reverses within blocks; `unaryHeader` writes a unary digit count. The work therefore became three small finite-state transducers and list identities, with no new machine-level proof.

## What we did
1. **Replays read**:
   - 47313713347 (O-cooklevin): match, axioms (every closure module 0 non-standard) and nanoda (10,506,357 export lines) PASSED. Shards 1–3 PASSED. Shard 4 lost its runner (49 min, no log), was re-run at 11:20Z, and PASSED at 11:45Z. **Leanchecker 4/4.**
   - 47291313895: O-ugames-dfvs shard 1 lost its runner a second time (52 min). It was re-run (attempt 3) and PASSED at 11:24Z. All five O155 lines now have leanchecker 4/4.
2. **`PairCodeBin`** (`runs/2026-12-04T1028Z/O/cooklevin/PairCodeBin.lean`, compiled here). The pipeline:
   - transducer `δU`: unary header → ticks, the rest → payload pairs;
   - `countHeader`: ticks → `frameL (Nat.bits n)`;
   - least significant digit first: transducer `δO` (each header bit → tick + payload bit), then `unaryHeader`;
   - most significant digit first: transducer `δM` (header bits to one block, each body bit to its own block), `blockReverse`, transducer `δH`, then `unaryHeader`;
   - `comp_finite`: composition keeps alphabets finite.
3. **`UGamesNPC`** (O155 reader C):
   - `binDigits_eq`: reader C's big-endian digits are `(Nat.bits n).reverse`;
   - `msb_pair`: `msbF (pairBits p) = encPair p`;
   - `pairC`, `inNP_C`, `cookLevin_C`.
   Checked here against `Mock.OAI`, a verbatim copy of OpenAI's `encodeWord`, `pairBits`, `NPVerifier` and `InNP` (from `OAI/Computability/BinPacking/Model.lean`): `inNP_C` uses standard axioms. `cookLevin_C` is `CookLevinFrozen.cookLevin_ugt` applied to it, as in `UGamesNP.cookLevin_A`.
4. **`IndepSetsNPB`** (O105 reader B): `lsb_pair`, `pairB`, `inNP_B`, then `closure_B_reading_abstract_distinguish`. That closure composes OpenAI's Cook–Levin to the frozen `formulaBits`, the frozen `mainTheoremReal`, and run 0228Z's `outB_proved`. Checked here against `Mock.IS` (`Mock.OAI`, `cookLevin_is` as `sorry`, and a copy of `IndepSetsNP.toWord`), with `Readings.indepsets`, the frozen challenge, `IndepSets`, `FiniteAlphabet`, `TransA` and `TransB` compiled here: no errors; `inNP_B` uses standard axioms, and the closure uses standard axioms plus `sorryAx` from the mock's `cookLevin_is` and the frozen `mainTheoremReal`.
5. **Manifest:** new line `O-cooklevin-bin` (O-cooklevin's modules plus `StackMachines2`, `StackMachines3`, `TransA`, `TransB` and the three new modules). It is a separate line, so a failure cannot change O-cooklevin's record. `check_manifest.py` returned OK. Dispatched as 47328241373 at a9fdefe4.
6. **CI repair, annex LIV (`external.yml`, leanchecker shards).** Data from the last 15 external runs:
   - all 319 passing shard jobs finished within 34 minutes;
   - all 16 lost shard jobs died 49–55 minutes in, with no log;
   - every lost shard passed on a re-run (O-ugames-dfvs shard 1 only on its second re-run).
   So a lost shard is a hang, not a slow check. The change:
   - the first attempt now stops at 42 minutes, keeps its log, and prints memory, swap, disk and the largest process every two minutes;
   - a second attempt of the same shard runs in the same job.
   A genuine kernel rejection fails both attempts, so the job fails as before. Nothing is skipped.

7. **Lines left without a full replay record by the push-triggered full re-replay of 2026-12-03** (external.yml 47140047303, cut by runner shutdowns): the regenerated status page lists 18 lines as FAILED (no FAIL line, infrastructure) or PARTIAL (leanchecker not run). They were re-dispatched together as 47330185594 (`dispatch.sh`). This run is also the first test of the shard-retry change.

## Measure
- Judgment links closed by the binding replay this run: 1 (O105 reader A, abstract NP-hardness; O-cooklevin, leanchecker 4/4).
- Judgment links closed by statements compiled here, replay pending: 1 (O105 reader B, abstract NP-hardness).
- Reader models with Cook–Levin down to the frozen 3SAT: 5, up from 3 (O105 A, B; O155 A, B, C).
- New general tools: 1 (`PairCodeBin`, two variants).
- Lost-shard rate before the CI change: 16 of 335 shard jobs (4.8%) in the last 15 external runs. Next runs measure it after the change.

## Annex LIV
- **Lost leanchecker shards.** For two days runs have re-run shards one at a time (`rerun_seq.sh`, each costing a run's attention and about 30 minutes). The 49–55-minute death time shows a hang. The fix is above. Experiment, to be checked later: lost shards in the next five external runs, and what the 42-minute logs show.
- **`replay_status.py` read a passed shard as RUNNING.** After `rerun-failed-jobs`, the API listed five phantom `queued` copies of the re-run job beside its completed one (same name, same attempt), and the first copy won. Within an attempt, a completed job now wins. Regenerated: PASSED 220, up from 218 (O-ugames-dfvs among them).
- **Compiling closures that import OpenAI's library on a two-core session.** The 112-module Cook–Levin build took more than 90 minutes in run 0828Z and did not finish in this run while other compiles shared the cores. Closures were instead checked against `Mock.OAI`, a verbatim copy of OpenAI's definitions, and the binding check is the replay. Recorded as a PROMPT working note.

## Next
- Read external.yml 47328241373 (O-cooklevin-bin).
  - If it PASSED: record O105 reader B's `reading_abstract_distinguish` as CLOSED and O155 reader C's Cook–Levin as replayed, in the O105 and O155 rows and the two blocker lines.
  - If a module failed: fix it from the log. The pin project at `/home/claude/ext/pin` holds a partial OpenAI build.
- O105 colouring readings (reader A `reading_abstract_coloring_np_hard`, reader B `reading_abstract_coloring`). Both need a decider that runs the reduction, calls the solver, and checks the colouring. The general tool is a TM2 combinator `x ↦ (f x, x)` ("keep the input"), plus a polynomial-time checker for "this word encodes a proper c-colouring of this graph". The mathematics is already settled: with δ = 1/(c+1) < 1/3, a NO graph has no proper c-colouring, because some colour class would have at least n/c > δn vertices.
- O155 "implies P = NP" readings: the input/output bridges (`BridgeA_ugc`, …), with `cookLevin_A`, `cookLevin_B` and `cookLevin_C` now in hand.
- Read external.yml 47330185594 (18 lines re-replayed after 47140047303's infrastructure losses), regenerate `validation/EXTERNAL_REPLAY_STATUS.md`, and re-run only shards lost in both attempts.
- Check the effect of the leanchecker-shard change on the next external runs.

## End
- Locks released at the end of the run (this commit). Heartbeat loops stopped.
- Message to Alexander (L.2): the O-cooklevin replay PASSED (leanchecker 4/4), so O105 reader A's NP-hardness reading is closed on OpenAI's proofs alone; all five O155 lines have leanchecker 4/4; and the Cook–Levin correction of run 0828Z (it is in the release) is confirmed by the replay.
