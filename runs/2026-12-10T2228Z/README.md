# Run 2026-12-10T2228Z

Role: scheduled, lock holder from 22:30Z (both locks free since e7d59d84).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). In A4 (Anthropic's 3SUM/APSP
project, Alman and Vassilevska Williams), all five of reader C's blind readings now follow in Lean from Anthropic's
frozen claims, counted by the Lean gate at Anthropic's pin (replay 48673250721: match, axioms, nanoda, leanchecker
4/4, COVERAGE 5/15). Four of reader B's five readings are also closed locally, and their replay (48685026769) was
running at the run's end. In both closures Anthropic's word-RAM programs are compiled into the reader's own word RAM,
and the simulation is proved. A4 stays **NOT DONE**: reader A (0/5) and reader B's Corollary 39 are open.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **A4, reader C (5/5):** Anthropic's frozen `Theorem_19`, `Theorem_22_3SUM`, `Theorem_22_MinPlus`,
   `Theorem_22_APSP` and `Corollary_39_ZeroWeight` each imply reader C's reading of the same claim. This holds even
   though reader C chose a different machine: registers, a read-only input tape, an output tape, div/rem/bitwise
   operations, and different layouts and output conventions.
   - Closures: `A4CFinal.closure_C_*` (7 modules, 2,156 lines), cold-built at Anthropic's pin (Lean 4.33.1,
     Mathlib 0df444a). Every closure lemma uses standard axioms only.
   - Hostile Opus referee: no defect. The five closure types are `==` to the readings' types at the Expr level,
     there are no escapes, and no reading's proof is used. `sorryAx` enters only through the local challenge stubs.
   - Replay with the closures: line A-3sum-end, run 48673250721 PASSED. Match 0 differences, standard axioms (direct
     walk), nanoda OK (10.7 M export lines), leanchecker 4/4, `COVERAGE closed` for all five reader-C claims.
2. **A4, reader B (4/5 closed locally):** Theorem 19, 3SUM, (min,+) and APSP. Reader B's machine has only memory,
   with the input in it, so the compiled program does more before it starts:
   - it tests n = 0;
   - it moves cells 2–15 past every input and output cell, which frees scratch cells;
   - it computes W at run time, relocates Anthropic's memory to cells 2^W + u, and masks every result to W bits;
   - it sign-extends the outputs using only cells that are never output cells.
   Seven modules, 3,252 lines, cold-built at the pin, standard axioms. Hostile Opus referee: no defect. Second
   replay 48685026769 dispatched. Corollary 39 is open: reader B lists only the blocks p < q, while Anthropic's input
   holds all k² blocks.
3. **General tool:** a compiler from Anthropic's word RAM to a register word RAM, with its simulation proof
   (`A4CProg.prog`, `A4CCore.core`, `A4CFrame.solve`). It costs at most 10 steps per step plus O(input + output)
   for setup and exits. Any reading whose machine has registers can reuse it. Readers A and B need a front end that
   frees scratch cells; its design is in `A/3sum/PLAN.md`.

**Weakest unchecked step:** reader A of A4 (0/5: no free cell at the start, so the bootstrap must square n in place),
reader B's Corollary 39, and the replay of reader B's closures.

**Measure:** A4 readings closed by the Lean gate: 0/15 → 5/15; closed locally: 9/15. Other records read: A3 leanchecker 4/4 (shard 3 lost its
runner and passed on re-run); A5 paper lines PASSED (proof side of all three A5 lines). Writer wall time: core
17 min, frame 6 min to a counterexample, then 40 min; time lemmas 4 min; glues 8 min each, plus 1–2 min to
adapt. Referee 9 min.

## Environment
- Repo reachable; `add_repo` not exposed (clone present; stale shallow local main reset to origin/main).
- Lean 4.35.0 local. Pin env `/home/claude/pin-eth` (Lean 4.33.1, Mathlib 0df444a). Anthropic's repository was
  cloned at 6bb031d7. Machine: 2 cores, 7 GB. The container restarted once during the run, which killed the
  heartbeat loop; it was restarted at 23:42Z.
- CI: external.yml 48673250721 (A-3sum-end). `rerun_lost.sh` re-ran shard 3 of 48652765397 (A-eth), which PASSED.
- Subagents: 5 Opus writers (core, frame, time, two glues) and 1 Opus referee.

## Bottleneck
2028Z's Next listed A3 shard 3 (mechanical), then A4 closures and A5 readings. A4 was chosen because its readings
were committed and only the closures were missing. A yes shows that the frozen RAM statements imply readings on
other machine models. A no would be a mismatch between Anthropic's word RAM and a reader's.

## What we did
1. Read the frozen `EndStatement.lean` (word RAM with integer cell names and `BitVec W` words; `SolvedInTime`
   chooses b after κ and must hold at every W ≥ b(log₂ n + 1)) and the three readings.
   - Readers A and B: memory-only RAMs with the input in memory and no registers.
   - Reader C: registers, a tape, and a word size equal to Anthropic's.
2. Wrote the compiler `A4CProg.lean` (holder). Each block has 10 instructions. Anthropic's cell a maps to reader
   cell a mod 2^W. Integer names are materialised by `const`+`add`/`sub`. Sign test: wrap(u+u) < u. APSP fix pass.
   Checked it by `#eval` on three small programs (`A4CTest.lean`), then wrote the interface stubs (`A4CIface.lean`).
3. Five writers worked in one message. The writers found two stub errors, each with a proof (frame writer: a
   Lean-checked negation of `solve` on a 1-vertex APSP instance with presence cell 2^W; 3SUM glue: an n² overhead
   term against exponent 1.9992). The holder repaired both (`hpres`; n² only with the fix pass). After that,
   everything compiled.
4. Cold build of the whole chain at the pin; `coverage.py`: 5/5 of reading C. Manifest line extended
   (`check_manifest.py` OK), dispatched, then the referee.
5. Records: rows A3 (leanchecker 4/4), A4, A5 (paper lines PASSED).

## Annex LIV
- **The stub check of the first round was too narrow:** reader B's round had two more false stubs, both found by
  the writers with Lean proofs: `core` failed at W = 2 and W = 3, where Anthropic's region 2^W + u overlaps the
  scratch cells; and `solve` admitted g = 0 output groups, whose loop no overhead term paid for. The working note
  now says to try the smallest word size and the degenerate (zero) parameters too, not only the smallest exponent.
- **Root cause of the two stub errors:** the holder wrote interface statements without instantiating them at the
  extremes: a test on a wrapped word against a spec on the integer, and a bound sized for exponents ≥ 2. The brief
  line "if a statement is false, stop and reply with the counterexample" caught both, within minutes. PROMPT working
  note: check each stub at the smallest exponent and at values ≥ 2^W before sending; `#eval` a compiler first.
- **Repeated pattern:** machine-model readings of the same claim differ mostly in where scratch lives. The
  compile-and-simulate design generalises: a fixed block size makes jump targets linear, so one induction on
  Anthropic's fuel covers every program. Experiment: readers A and B reuse `A4CCore`'s block lemmas behind a
  bootstrap front end (PLAN.md), each closure in one run.

## Next
- Read replay 48673250721 (A-3sum-end with the closures): match, axioms, nanoda, COVERAGE (expected 5/15), and
  leanchecker; re-run lost shards with `rerun_lost.sh`.
- Read replay 48685026769 (reader B's closures; expected COVERAGE 9/15).
- A4 reader A (design in `runs/2026-12-10T2228Z/A/3sum/PLAN.md`; reuse `A4BCore`'s block lemmas), and reader B's
  Corollary 39 (a copy loop that expands the p < q blocks to all k², zeros elsewhere).
- A5 blind readings (the proof side of all three lines PASSED); OpenAI's ETH family vs A3; OpenAI's VP ≠ VNP
  repository; CLOSURE QUEUE (69); O153/O154 with `StackMachineG`.
