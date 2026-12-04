# Run 2026-12-04T1428Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). OpenAI's independent-sets family (O105) is DONE at statement level: every reading with a frozen counterpart is closed and replayed with two kernels. Reader B's reading of the Max-Cut paper's main theorem ("an α-approximation in polynomial time implies P = NP") is closed in Lean with every machine built. And the gates found a reader-side defect that a closure had marked clean.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **O105 is DONE at statement level.** O-coloring-b (47345235963) PASSED match, axioms, nanoda and leanchecker 4/4, and O-coloring-a (47342154707) finished leanchecker 4/4. So both colouring readings are closed on OpenAI's proofs plus our machines, and every O105 reading with a frozen counterpart is replayed by two kernels.
- **O155, reader B's `reading_maxcut_main` is closed in Lean, compiled here with standard axioms.** It rests only on OpenAI's `OAI.OptimalMaxCut.main` and on `BridgeB_cookLevin`, which is replayed (O-ugames-bridgeb, PASSED with leanchecker 4/4).
  - The decider is `chk ∘ keep (f ∘ conv) ∘ dup ∘ construct`: OpenAI's reduction, the reader's algorithm, and two new machines.
  - `MaxCutB.conv` turns the frozen adjacency table into reader B's upper-triangle encoding. It halts in `40|w| + 31` steps on every word.
  - `MaxCutB.chk` is a cut checker. It decides `a·Q ≤ b·cut` with `Q` in binary, never written in unary. Time `(2a+2b+40)(|u|+1)³`.
  - The binding module `MaxCutBBind` was checked against mocks. Replay line O-maxcut-b 47363858563 is pending.
- **O155, `BridgeC_cookLevin` proved** (`UGamesBridgeCLC.bridgeC`). The certificate bound is `0`, so the verifier only has to strip reader C's binary length header, which a one-counter transducer does. Replay O-ugames-bridgec 47356163837 PASSED match, axioms, nanoda and leanchecker 4/4. Cook–Levin now reaches P = NP in all three readers' models.
- **Reader defect found** (`runs/2026-12-04T1428Z/O/ugames/Sym2Defect.lean`).
  - In this Mathlib `Sym2.mk` is curried. So readers A's and C's "simple graph" conditions, and readers A's and B's "simple" Unique Games instances, only require the ordered pairs to be distinct.
  - Proved: reader A's `SGraph` and reader C's `VGraph.WF` admit the edge `{0,1}` listed twice (`readerA_double_edge`, `readerC_double_edge`).
  - Run 0628Z's closure had recorded "no reader defect" for these readers.
  - Consequence: A's and C's Max-Cut readings ask the algorithm to work on doubled-edge multigraphs too, so their closures prove a weaker statement than the paper's. Reader B's (adjacency-matrix) reading has no such defect, which is why it was closed first.

**Weakest unchecked step:** the replay O-maxcut-b. Until it passes, reader B's binding module has been compiled only against mocks of `UGamesNP` and of the frozen theorem. Beyond it: readers A's and C's Max-Cut readings, which are weaker than the paper (above) and still need an edge-list converter. Then the VC, Min-UnCut and DFVS "implies P = NP" readings.

## Start
- Scheduled run, 14:28Z. Neither lock was held (run 1228Z released both). Both were taken at 14:31Z (2fa0e040), each with a `heartbeat.sh` loop.
- Environment:
  - The repo was reachable. `add_repo` was not exposed; the clone was present, on a stale local `main` with 50 commits not on origin, all dated 2026-12-03. The branch was renamed to `stale-local-main` and is unpushed and untouched.
  - `start_run.sh` installed Lean 4.35.0 and the Mathlib cache.
  - OpenAI's release was cloned at the pin, for its challenge files only.
  - Everything was compiled with `compile_closure.sh` and `lean` against this repository's Mathlib. Modules that need OpenAI's library were checked against mocks.

## Bottleneck (and what a yes or a no changes)
Run 1228Z's Next: read the colouring replays (O105 verdict), `BridgeC_cookLevin`, then the O155 "implies P = NP" input/output bridges.
- Yes: O105 is closed, and one Max-Cut P = NP reading has no named bridge left.
- No: the "implies P = NP" sentences stay "true by composition, in prose".

The hard part was two polynomial-time machines that must halt on every word, not just well-formed ones: the graph converter and the cut checker, whose threshold `Q` may be exponentially large.

## What we did
1. **Replays read.**
   - O-coloring-a and O-coloring-b PASSED, leanchecker 4/4.
   - O-ugames-bridgeb PASSED, leanchecker 4/4.
   - O-ugames-bridgea: replay job PASSED; leanchecker shards 2 and 4 lost their runners (log `BlobNotFound`), so failed jobs were re-run.
   - 47330185594: still running. O-sqdiff failed on a runner shutdown and can only be re-run once the run completes.
2. **`BridgeC_cookLevin`** (`O/ugames/BridgeCLC.lean`, `BridgeCLCB.lean`): proved as above. Manifest line O-ugames-bridgec.
3. **Reader B's Max-Cut main reading** (`O/maxcutB/`). The interfaces were fixed first (`Iface.lean`: `toWB`, `Conv`, `Chk`). Then three forks were sent in one message:
   - `Glue.lean` (151 lines, 3 min): `inP_of_approx`, `closure_B_maxcut_main`. It restates `GapReduction.decides` with `0 < β` and turns `β·Q ≤ c` into `a·Q ≤ b·c` over ℕ.
   - `Chk*.lean` (896 lines, 20 min): counts ordered pairs, which is twice the cut. The comparison `cmp` subtracts `2a` per bit of `Q` and halves `T`.
   - `ConvMachine.lean` and `Conv.lean` (867 lines, 33 min). They contain the new general tools `halts_of_potential`, `done_unique` and `runs_inv`: a machine's function can be defined as its output, so no closed form is needed for malformed words. `n` is built in unary by Horner's rule, each tick paid for by one table entry.
   - `Final.lean` and `Bind.lean` assemble them. All files were recompiled in order by the orchestrator: standard axioms, no `sorry`.
4. **Reader A's Max-Cut main reading, started** (`O/maxcutA/`).
   - The glue is done (`GlueA.lean`), with a new general tool `TM2Swap.swap` that swaps the two halves of a pair code.
   - The answer normalizer is done (`Norm*.lean`, `MaxCutA.norm`, `12|w| + 81` steps).
   - The graph half of the edge-list converter is done (`ConvAGraph.lean`: `toS`, `cut_eq`, `convOf`).
   - Pass 1 of the edge-list machine is done (`ConvAP1Machine.lean`, `ConvAP1.lean`: frame of `n` copied, one row marker and one `[true, x]` token per entry `j ≥ i`, `40|w| + 31` steps, `p1_valid`). `ConvAAssemble.lean` reduces `MaxCutA.conv` to one value of `MaxCutAConv.Pass2`.
   - Still missing: pass 2 (tokens to reader A's edge list with two binary counters). Its output is `O(log n)` per edge, so a linear potential cannot bound it (see Next).
5. **Annex LIV:** `compile_closure.sh` now warns on `Sym2.mk` applied to a pair and on `map Sym2.mk` (`sym2warn`). This is the second family where blind readers wrote the old uncurried form (O-planarl1 reader C, run 2026-12-03T0428Z). The warning flags every known occurrence.

## Measure
- Families DONE this run: 1 (O105).
- Judgment links closed by the binding replay this run: 1 (O105 reader B's colouring reading; O-coloring-b, leanchecker 4/4).
- Named bridges proved and replayed this run: 1 (`BridgeC_cookLevin`, O-ugames-bridgec, leanchecker 4/4).
- "Implies P = NP" readings closed in Lean, replay pending: 1 of 12 (reader B's Max-Cut main).
- Reader defects found: 1, proved in Lean (curried `Sym2.mk`; affects 4 definitions of 3 readers).
- New general tools: `halts_of_potential`/`done_unique`/`runs_inv` (machines defined by their output), `TM2Swap.swap`, the cut checker, the matrix-to-triangle converter, and the answer normalizer. About 3,100 lines, standard axioms.
- Lost leanchecker shards after the retry change: 2 of 8 this run (O-ugames-bridgea). Count toward run 1028Z's five-run check: 2 runs.

## Annex LIV
- **Curried `Sym2.mk`:** a repeated reader defect (two families), now a compile-time warning (`scripts/external/compile_closure.sh`, `sym2warn`). Experiment: later runs check whether any new reading trips it, and whether closures record it.
- **Machines defined by their output** (`ConvMachine.lean`): the potential-function halting bound plus determinism let a fork skip writing a closed-form model for malformed inputs. The converter and the normalizer were both built this way. Recorded as a PROMPT working note.

## Next
- Read O-maxcut-b 47363858563.
  - If PASSED (and later leanchecker 4/4): mark reader B's `reading_maxcut_main` CLOSED in `EXTERNAL_O.md`'s O155 row.
  - If FAILED: fix it from the log. The binding module is one line; the line's target is `OAI.OptimalMaxCut.main`, so the closure's use of it is a verified leaf.
- Read the re-run shards of O-ugames-bridgea 47348303614. Once 47330185594 completes, re-run O-sqdiff with `rerun-failed-jobs` and regenerate the status page.
- **The reader defect.** Recorded in the O155 row and `EXTERNAL_BLOCKERS.md`: A's and C's simple-graph readings (and A's and B's simple UG instances) are weaker than the paper. Their closures prove weaker statements, so B's closure is the faithful one for Max-Cut. Re-check the UG closure's "no reader defect".
- **Reader A's pass 2** (`ConvAAssemble.lean`: a value of `MaxCutAConv.Pass2`, i.e. `F (MaxCutAP1.p1Out G) = ReaderA.encSGraph (toS G)`, polynomial on every word). Copy the frame of `n`; two LSB-first binary counters `I` (row) and `J` (column), `J := I` at each row marker; on `[true, true]` write `true :: frame i.bits ++ frame j.bits`; increment `J` per token (`incL`, `inc_runs`). The time bound needs a potential that includes a budget for counter lengths (counters ≤ input length), or a direct step count. Then `MaxCutA.conv := convOfPass2 P`, a binding module (`OAI.OptimalMaxCut.main`, `UGamesBridgeCLA.bridgeA_cookLevin`) and a manifest line including `Closure.TM2Swap`. Remember that A's reading is weaker than the paper (curried `Sym2.mk`).
- Then the VC, Min-UnCut and DFVS P = NP readings, reader B first.

## End
- Status page regenerated at 16:12Z: PASSED 224, RUNNING 14, FAILED 5, NONE 1. O-maxcut-b 47363858563 was still in its replay job (52 min) at 16:13Z.
- Locks released at 16:14Z. Heartbeat loops stopped.
