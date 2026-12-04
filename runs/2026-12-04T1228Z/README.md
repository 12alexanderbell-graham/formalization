# Run 2026-12-04T1228Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). Every reading of OpenAI's independent-sets family (O105) that has a frozen counterpart is now closed in Lean with no named bridge, including the two "finding a colouring is NP-hard" readings. Those readings were the last links of O105 resting on judgment. The two colouring closures are compiled here; their replays are pending.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **O105 reader B's abstract NP-hardness reading is closed and replayed.** Line O-cooklevin-bin, external.yml 47328241373, PASSED match, axioms, nanoda and leanchecker 4/4. The same replay confirms O155 reader C's Cook–Levin (`UGamesNPC.cookLevin_C`).
- **"Finding a proper c-colouring of a three-colourable graph is NP-hard" is closed for both readers who stated it, on OpenAI's proofs plus our machines.** Both closures use `δ = 1/(c+1)`:
  - Reader A: `ColorA.coloring_of_distinguish`.
  - Reader B: `ColorB.coloringB_of_distinguish`.
  - The step from the colouring claim to the distinguishing claim is no longer a sentence in a record. It is a Lean proof built from polynomial-time machines.
  - Both are compiled here with standard axioms. The one-line binding modules (`IndepSetsColor`, `IndepSetsColorB`) were checked against a mock of the replayed closures.
  - Replays: O-coloring-a 47342154707 PASSED match, axioms (every closure module 0 non-standard) and nanoda at 14:02Z, so reader A's reading is closed on OpenAI's library; its leanchecker shards were still running at the end of the run. O-coloring-b 47345235963 was still running.
- **Four new general tools.** Each compiles with standard axioms, has no `sorry`, and works for any outside result:
  - `TM2Keep.keep`: runs any polynomial-time TM2 machine on the first half of a pair code and keeps the second half. This lets a checker see both an input and a function of it.
  - `TM2Dup.dup`: writes a word twice as a pair.
  - `ColorCheck.computable`: a proper-colouring checker in polynomial time, `(2c+20)(|u|+1)²` steps.
  - `ColorConvB.convB`: translates reader B's codes into the checker's codes.

**Weakest unchecked step:** the replay O-coloring-b. Until it passes, reader B's binding module has been compiled only against a mock of `IndepSetsNPB`. O-coloring-a passed match, axioms and nanoda; its second kernel (leanchecker) was still running. Beyond O105, the weakest step is the O155 "implies P = NP" readings. They still need input/output bridges: the readers' graph and game encodings, and polynomial-time evaluation of the returned cut or labelling.

## Start
- Scheduled run, 12:28Z. Neither `LOCK` nor `EXTERNAL_LOCK` was held (run 1028Z released both at 12:22Z). Both were taken at 12:29Z (7e86c0de), each with a `heartbeat.sh` loop.
- Environment:
  - The repo was reachable. `add_repo` was not exposed; the clone was already present.
  - `start_run.sh` installed Lean 4.35.0 and the Mathlib cache.
  - The session has 2 cores and 7 GB of memory.
  - No OpenAI build was made this run. Closures were compiled against this repository's Mathlib, and the binding modules against mocks.

## Bottleneck (and what a yes or a no changes)
Run 1028Z's Next named two items: the O-cooklevin-bin replay, and the O105 colouring readings. The colouring readings needed a machine that keeps its input and a polynomial-time colouring checker.
- Yes: O105 has no reading left on judgment.
- No: two NP-hardness claims of the abstract stay "true by the paper's citation".

The hard part was the checker: a stack machine that halts on every word with exactly `chk c u`, malformed inputs included. It was split into three files with fixed interfaces, so they could be written in parallel:
- the function (`Model.lean`);
- its meaning for reader A's encodings (`Sem.lean`);
- the machine (`Machine.lean`).

## What we did
1. **Replays read.**
   - 47328241373 (O-cooklevin-bin): replay job PASSED, leanchecker shards 1–4 PASSED. No lost shard: the first external run since the shard-retry change of run 1028Z.
   - 47330185594 (18 re-dispatched lines): still running at 13:20Z. O-sqdiff's replay job died at 68 minutes on a runner shutdown (`##[error]The runner has received a shutdown signal`), which is infrastructure.
   - Status regenerated: PASSED 221.
2. **`TM2Keep`** (`runs/2026-12-04T1228Z/tm2/Keep.lean`).
   - Machine: stacks `M.K ⊕ Bool`. Phases: split the pair code, load `x` into `M`, run `M` lifted, then write `enc y ++ [false, false] ++ w`.
   - `kf_enc`: `kf f (enc x ++ [false,false] ++ w) = enc (f x) ++ [false,false] ++ w`.
   - Time `2(X+1) + T + 2(X + C·T + 1)`, where `T` is the inner machine's time and `C` its push constant.
3. **Colouring checker** (`runs/2026-12-04T1228Z/O/coloring/`):
   - `ColorModel.chk`: split the pair code, decode one-hot colours, check row by row.
   - `ColorSem`: `chk_proper` (a proper colouring is accepted) and `colorable_of_chk` (anything accepted against `encodeGraph G` yields a proper colouring of `G`).
   - `ColorCheck.computable`: six stacks, unary colour codes, and a drain chain so that every stack is empty when the machine halts.
4. **Reader A** (`ColorA`):
   - `no_coloring_of_small`: if `c` colour classes cover `n > 0` vertices and each class has fewer than `n/(c+1)` vertices, contradiction.
   - `coloring_of_distinguish`: `g u = chk c (kf f u)`.
   - `IndepSetsColor`: applies it to `IndepSetsNP.closure_A_reading_abstract_distinguish_np_hard`.
5. **Reader B** (`ColorB`, `IndepSetsColorB`):
   - Reader B's statement quantifies over a polynomial-time solver `A`, so the decider is `chk ∘ convB ∘ keep A ∘ dup ∘ f`.
   - `convB_graph` holds for every answer of `A`, so soundness never depends on the solver.
6. **O155, first step toward the "implies P = NP" readings** (`runs/2026-12-04T1228Z/O/ugames/SameSAT.lean`).
   - `SameSAT.binary3SAT_iff_language`: the Max-Cut challenge's `binary3SAT` and the Unique Games challenge's `BinaryLanguage.language` accept exactly the same words.
   - They are written separately, over separate copies of the formula types and the decoder. The proof maps the types and shows the decoders agree.
   - So `cookLevin_A/B/C` (stated for `language`) reach `ClosureOptimalMaxCut`'s `BridgeX_cookLevin` 3SAT unchanged.
   - Compiled against the two frozen challenges at the pin text (`compile_closure.sh`); axioms `propext`, `Quot.sound`. Not yet on a replay line.
7. **O155 reader A's `BridgeA_cookLevin` proved** (`runs/2026-12-04T1228Z/O/ugames/BridgeCL.lean`, `BridgeCLA.lean`).
   - The bridge is `ReaderA.InP binary3SAT → ReaderA.PEqNP`, named by `ClosureOptimalMaxCut`.
   - `NP ⊆ P`: `cookLevin_A`, then `SameSAT`, then the decider, composed with `compPoly`.
   - `P ⊆ NP`: a three-state transducer `proj` recovers `x` from reader A's `encBoolPair (x, c)`. `ofWordIn` re-encodes a machine's input.
   - `bridgeA` takes Cook–Levin as a hypothesis. It is compiled here against the frozen challenges, with standard axioms.
   - The binding `UGamesBridgeCLA.bridgeA_cookLevin` was checked against a mock of `UGamesNP`. Replay line O-ugames-bridgea 47348303614.
   - Reader B likewise (`BridgeCLB.lean`, `BridgeCLBB.lean`): a four-state projection for B's `flatMap [b,b] ++ [true,false]` pair code. Replay line O-ugames-bridgeb 47349375474.
   - Reader A's `reading_maxcut_main` still needs bridge (ii): the decider built from the frozen reduction, the adjacency-table translation and the evaluation of the returned cut.
8. **Manifest:** new lines O-coloring-a (O-cooklevin's modules plus the new ones) and O-coloring-b (O-cooklevin-bin's plus the new ones). `check_manifest.py` returned OK. Dispatched with `dispatch.sh`.

## Measure
- Judgment links closed by the binding replay this run: 1 (O105 reader B, abstract NP-hardness; O-cooklevin-bin, leanchecker 4/4).
- Judgment links closed by the binding replay (match, axioms, nanoda) this run: 1 more (O105 reader A's colouring reading, O-coloring-a). Leanchecker pending.
- Judgment links closed in Lean, compiled here, replay pending: 1 (O105 reader B's colouring reading).
- Named bridges proved, replay pending: 2 (O155 `BridgeA_cookLevin`, `BridgeB_cookLevin`).
- O105 readings with a frozen counterpart still on judgment: 0, down from 2. This holds once both replays pass.
- New general tools: 4 (`TM2Keep`, `TM2Dup`, `ColorCheck`, `ColorConvB`), about 2,300 lines, standard axioms.
- Lost leanchecker shards after the retry change: 0 of 4 in 47328241373. Count so far toward the five-run check of run 1028Z's experiment: 1 run.

## Annex LIV
- **Parallel forks need fixed interfaces, sent in one message.** An Agent call blocks the orchestrator until it returns. Two forks sent in one message ran together and finished in 7 and 20 minutes. Each had exact signatures to meet, and the shared definitions were compiled first (`Model.lean`). A single fork with an open design took 13 minutes for one file. This is recorded as a PROMPT working note.

## Next
- Read external.yml 47342154707 (O-coloring-a leanchecker shards) and 47345235963 (O-coloring-b).
  - If both PASSED: write O105's verdict line. Every reading with a frozen counterpart is closed. The remaining gap is the disclosed and undisclosed coverage in `EXTERNAL_O.md`'s O105 row (scope document 106 does not say the NP-hardness corollaries rest on Cook–Levin). Then message Alexander (L.2).
  - If a module failed: fix it from the log. The binding modules are one line each, and the mocks are described in this README.
- Read 47330185594 once it completes. Re-run O-sqdiff (runner shutdown) with `rerun-failed-jobs`, then regenerate the status page.
- Read 47348303614 (O-ugames-bridgea). Read O-ugames-bridgeb too. Then do `BridgeC_cookLevin` the same way: C's `encNum |x| ++ x ++ c` needs a one-counter projection (`counterTransducer`).
- O155 "implies P = NP" readings: the input/output bridges. `TM2Keep` and `TM2Dup` are the tools those deciders need: run the frozen reduction, keep the graph, run the reader's algorithm, evaluate the answer. Start with `ClosureOptimalMaxCut`'s `BridgeX_cookLevin` (P ⊆ NP needs a pair-code projection machine per reader; NP ⊆ P is `cookLevin_X` composed with the 3SAT decider). The 3SAT side is settled (`SameSAT.binary3SAT_iff_language`); put SameSAT on the BridgeX line's manifest entry.

## End
- Locks released at the end of the run. Heartbeat loops stopped.
