# Run 2026-12-04T1828Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). Two more sentences of OpenAI's Min-UnCut paper that have no Lean statement in the release are now closed in Lean for reader B, from OpenAI's frozen `MinUncut.main` and Cook–Levin, with every machine built: "a C-approximation for Min-UnCut would imply P = NP" (replay PASSED, both kernels) and "a C-approximation for Min-2CNF-Deletion would imply P = NP" (replay PASSED match, axioms, nanoda; leanchecker running). Reader B's 2CNF corollary of run 1628Z is now replayed too.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **Reader B's "a deterministic polynomial-time C-approximation (C > 1) for Min-UnCut would imply P = NP" rests only on OpenAI's proof and our machines.** Replay O-minuncut-capx (47404460052) PASSED: match, axioms (every program module standard), nanoda (14,881,521 export lines) and leanchecker 4/4. The release states no theorem for this sentence; scope document 102 presents it as a consequence.
- **Reader B's Min-2CNF-Deletion corollary (cor:min-2cnf-deletion, no Lean statement in the release) is replayed.** O-minuncut-2cnf (47395692578) PASSED match, axioms, nanoda, leanchecker 4/4.
- **Reader B's "a C-approximation for Min-2CNF-Deletion would imply P = NP" is closed in Lean** (`runs/2026-12-04T1828Z/O/minuncut2cnfB/`), Replay O-minuncut-2cnfx (47410325339) PASSED match (44 declarations, 0 differences), axioms (49 program modules standard) and nanoda (14,881,521 export lines); leanchecker shards running at 20:47Z.
- Second kernel finished on four lines of run 1628Z: O-maxcut-b, O-maxcut-a, O-minuncut-b and O-inb now have leanchecker 4/4.

**Weakest unchecked step:** the second kernel (leanchecker) on O-minuncut-2cnfx, still running. Beyond that, O155 still has 22 reduction readings and 9 "implies P = NP" readings open; reader B's VC gap reading lacks one converter (`ConvVC`).

## Start
- Scheduled run, 18:28Z. Neither lock was held (run 1628Z released `EXTERNAL_LOCK` at 18:24Z). `EXTERNAL_LOCK` taken at 18:29Z (8233da9b), with a `heartbeat.sh` loop.
- Environment: repo reachable (`add_repo` not exposed; the clone was present on a stale divergent local `main`, reset to `origin/main`); `start_run.sh` installed Lean 4.35.0 and the Mathlib cache; OpenAI's release cloned at the pin; `pin_env.sh` built a pin environment (not used: everything compiled here); CI worked.

## Bottleneck (and what a yes or a no would change)
Run 1628Z's Next: read the pending replays, then reader B's `reading_minuncut_2cnf_approx` and `reading_minuncut_c_approx`, then the VC readings.
- Yes: the two "would imply P = NP" sentences of the Min-UnCut paper that the release leaves without a Lean statement are machine-checked consequences of OpenAI's theorem.
- No: they stay "follows by composition, in prose".

The hard part: the frozen Min-UnCut reduction is typed (bounded only on `inputBits (K, ψ)` words), and Cook–Levin delivers OpenAI's binary-3SAT words, malformed ones included. So the input translator must be total and must also send every malformed word to an unsatisfiable formula.

## What we did
1. **Replays read.** O-minuncut-2cnf PASSED with leanchecker 4/4. Three leanchecker shards had lost their runners (O-maxcut-b 3, O-minuncut-b 1, O-inb 3; no log, step without conclusion). All three passed on `rerun-failed-jobs`.
2. **Reader B's `reading_minuncut_c_approx`** (`O/minuncutB/`).
   - The interfaces were fixed first (`IfaceC.lean`: `InT K`, `ConvG`, `ChkU K`) and the glue written and compiled against them (`GlueC.lean`, `inP_of_approx`).
   - Three forks were sent in one message:
     - `InT.lean`: a finite-state transducer from OpenAI's formula words; malformed words get the gadget `[x∨x∨x, ¬x∨¬x∨¬x]`; 10 min.
     - `OutG*.lean`: run 1628Z's output converter with one transition changed, so the threshold is dropped; 3 min.
     - `ChkU*.lean`: reader B's Max-Cut cut checker adapted to count uncut pairs and to read the threshold after the table; 12 min.
   - `FinalC.lean`, `BindC.lean`. Line O-minuncut-capx.
3. **Reader B's `reading_minuncut_2cnf_approx`** (`O/minuncut2cnfB/`).
   - Interfaces `Conv2G`, `PopChk K` (`Iface2A.lean`).
   - Two forks, each continuing one of the machine forks above:
     - `C2G.lean`: run 1628Z's `conv2` copies the rest of its input verbatim, so the same machine serves; new lemma `run_rest`.
     - `Pop*.lean`: `swap`, then `keep` of a threshold reader (the output converter with its writes removed), then count-and-compare.
   - Glue `Glue2A.lean`: `optDel (cnfOf (toB G)) = opt ≤ |D|`, so `|D| ≤ K·k` decides. `Final2A.lean`, `Bind2A.lean`. Line O-minuncut-2cnfx.
4. **Reader B's `reading_vc_gap`, started** (`O/vcB/`).
   - `IfaceVC.lean` (`toG`, `ConvVC`) and `GlueVC.lean` (`VCB.closure_B_vc_gap` from the frozen `explicit_cover_gap`, `InB.T` and `ConvVC`; `tau_toG`) are compiled.
   - The converter fork stopped early. The edge-list machine (`CVMachine.lean`, 15 stacks) and about half its valid-run proof (`CVRunA`–`CVRunC`: header, the name list, the edge scan) are compiled, with no `sorry`.
   - Not in the manifest.

## Measure
- Release claims with no Lean statement, now closed in Lean from OpenAI's theorem: 3 (cor:min-2cnf-deletion, replayed; Min-UnCut's C-approximation sentence, replayed; the corollary's C-approximation sentence, replay PASSED, leanchecker running).
- O155 "implies P = NP" readings closed in Lean: 4 of 12 (A's and B's Max-Cut, B's Min-UnCut C-approximation, B's Min-2CNF C-approximation).
- O155 reduction readings closed: 2 of 25 (unchanged).
- New machines: 6 (`inT`, `convG`, `chkU`, `conv2G`, the threshold reader, `popChk`). About 5,100 lines, standard axioms, no `sorry`. Fork time 10, 3, 12, 20 (two in parallel) and 21 min.
- Lost leanchecker runners this run: 3, all recovered by re-run. No replay job lost its runner (O-minuncut-capx, O-minuncut-2cnf).

## Annex LIV
- **`scripts/external/rerun_lost.sh`, called by `start_run.sh`.**
  - Pattern: every run since 1428Z re-ran lost leanchecker shards by hand, for whichever runs it happened to read. Three runners were lost this run after both watchdogs were in place, so the losses are not memory the watchdogs can see.
  - The script reads the last 40 `external.yml` runs. If a run's only failures are leanchecker shards whose step has no conclusion (the lost-runner signature), it re-runs that run's failed jobs. Runs superseded by a newer run of the same lines are skipped.
  - Check later: whether lines still sit PARTIAL on the status page for a lost shard.
- Answer to run 1628Z's check: replay jobs lost no runner this run, and no watchdog kill appears in the logs read. Shards still lose runners.

## Next
- Read the leanchecker shards of O-minuncut-2cnfx 47410325339 (replay job PASSED match, axioms, nanoda). `start_run.sh` now re-runs lost shards itself.
- **Finish `VCB.conv`** (`runs/2026-12-04T1828Z/O/vcB/`, start from the fork's notes below), then `CV.lean`, `FinalVC.lean`, `BindVC.lean` and a manifest line built like O-inb's plus `Closure.VCBIface`, `Closure.VCBGlue`, `Closure.TM2Compose`, `Closure.TM2Transducer`, `Closure.SameSAT`, `Closure.UGamesBridgeCL`.
  - Remaining valid-run phases: the moves (`eMv`, `eMv2`, `rRp`), the record pops (`colS`/`bM`/`bD`, `rowS`/`aM`/`aD`), building the key (`kB`, `kA`, `kA2`), the post-scan restore (`scE`, `cK`, `cKt`), the column and row loops (`rowE`, `cA`), and the drain and flip.
  - Remaining encoding facts: the row-major table equals `pairsLt`, and `adj i j ↔ (i, j) ∈ edges` for `i < j`.
  - Halting is not designed in Lean. The fork proposes a potential with weights per name, record, column and row, of order `(|w|+1)^5`, proved state by state as in `C2Halt.lean`. If that is too heavy, use a global step clock.
- Then `reading_vc_hardness` by the gap route: a popcount of the cover against `β·n` (choose `m` with `α(1/2 + 1/m) < 1 − 1/m`), reusing `popChk`'s count stage and `ConvVC`.
- Then DFVS and UG for reader B. First check whether each frozen reduction is GapReduction-style (use `InB.T`) or typed (use a total translator like `MinUncutBC.inT`).

## End
- Status page regenerated at 20:10Z (PASSED 231). O-minuncut-2cnfx replay job PASSED at 20:45Z.
- `EXTERNAL_LOCK` released at 20:52Z; the heartbeat loop was stopped.
