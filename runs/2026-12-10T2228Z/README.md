# Run 2026-12-10T2228Z

Role: scheduled, lock holder from 22:30Z (both locks free since e7d59d84).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). **A4 (Anthropic's 3SUM/APSP
project, Alman and Vassilevska Williams) is DONE at statement level.** All fifteen blind readings of its five end
statements follow in Lean from Anthropic's frozen statements: three readers, five claims each, three different machine
models. The Lean gate counted them at Anthropic's pin (replay 48697711409: match, standard axioms, nanoda OK,
`COVERAGE 15/15`).

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **A4:** Anthropic's frozen `Theorem_19`, `Theorem_22_3SUM`, `Theorem_22_MinPlus`, `Theorem_22_APSP` and
   `Corollary_39_ZeroWeight` say what the paper claims under every reading the three blind readers gave. Their word
   RAMs differ from Anthropic's and from each other:
   - reader C: registers, a read-only tape, an output tape, word size c⌈log₂(n+2)⌉;
   - reader B: memory only, `[0, n] ++ input`, clique input as the blocks p < q only, word size c(⌊log₂ n⌋+1);
   - reader A: memory only, n in cell 0 and the input from cell 1, so no cell is free at the start.

   Each closure compiles Anthropic's program into the reader's machine and proves the simulation. The core is one
   fixed-size block per instruction and an induction on Anthropic's fuel. The front ends differ by reader:
   - readers A and B: the program first frees scratch cells (B: cell 0 is free; A: n is squared in place, cells 1–15
     are saved past every input and output cell, and n is recovered by counting);
   - all three: W is computed at run time, Anthropic's memory is relocated to 2^W + u, and every result is masked;
   - reader A's outputs below cell 16 are staged and put back with `const r r; add r r 0; load r r`.

   Gate: replays 48673250721 (5/15), 48685026769 (9/15), 48694520502 (14/15, leanchecker 4/4) and 48697711409
   (15/15; its leanchecker shards were running at the verdict). Four hostile Opus referees (C, B, B's Corollary 39,
   A) found no defect.
2. **General tools:** compilers from Anthropic's word RAM into a register RAM (`closure/A4CProg`) and into two
   memory-only RAMs (`closureB/A4BProg`, `closureA/A4AProg`), each with its simulation proof (`*Core.core`, at most
   10 or 17 steps per step) and its setup and exit proofs (`*Frame.solve`). They are reusable for any claim stated on
   Anthropic's `EndStatement` machine.

**Weakest unchecked step:** the readers' shared reading of "O(log n)-bit words": all three let the algorithm choose
the word-size constant after ν, as Anthropic's frozen statement does. No reader fixed one constant for all ν, so the
gate cannot say whether such a reading would close. The paper's second config (`comparator-paperstatements.json`, 125
theorems) has no line.

**Measure:** A4 readings closed by the Lean gate: 0/15 → 15/15 in one run. Closure code: 11,680 lines in 26
modules, standard axioms. Writers: 18 Opus writer tasks in four rounds. The writers caught four false interface stubs
of the holder, each with a Lean proof (see Annex LIV). Other records read: A3 leanchecker 4/4 (shard 3 re-run after a
lost runner); A5 paper lines PASSED.

## Environment
- Repo reachable; `add_repo` not exposed (clone present; stale shallow local main reset to origin/main).
- Lean 4.35.0 local. Pin env `/home/claude/pin-eth` (Lean 4.33.1, Mathlib 0df444a); Anthropic's repository was
  cloned at 6bb031d7. Machine: 2 cores, 7 GB. The container restarted twice during the run; each time it killed the
  heartbeat loop, which was restarted (23:42Z, 01:03Z).
- CI: external.yml 48673250721, 48685026769, 48694520502, 48697711409 (A-3sum-end). `rerun_lost.sh` re-ran shard 3
  of 48652765397 (A-eth), which PASSED.
- Subagents: Opus writers (C: 5; B: 5; A: 5; B's Corollary 39: 3) and 4 Opus referees.

## Bottleneck
2028Z's Next listed A3 shard 3 (mechanical), then A4 closures and A5 readings. A4 was chosen because its readings
were committed and only the closures were missing. A yes shows that the frozen RAM statements imply readings on
other machine models. A no would be a mismatch between Anthropic's word RAM and a reader's.

## What we did
1. Read the frozen `EndStatement.lean` and the three readings. Reader C's machine has registers; readers A and B are
   memory-only, which no closure toolkit handled.
2. Reader C: wrote the compiler (`closure/A4CProg.lean`, checked with `#eval`), the stubs, 5 writers, cold build,
   referee, replay. The writers proved two stubs false (see Annex LIV). Replay 48673250721 PASSED, 5/15.
3. Reader B: wrote the compiler with the bootstrap (`closureB/A4BProg.lean`, `#eval` at n = 0, 1, 20), stubs,
   5 writers (two more false stubs, repaired), referee, replay 48685026769 PASSED, 9/15.
4. Reader A: wrote the compiler (`closureA/A4AProg.lean`: n squared in place, recovered by counting, staged outputs;
   `#eval` at n = 0, 1, 3, 5, 20), stubs, 5 writers (no false stub), referee, replay 48694520502 PASSED, 14/15,
   leanchecker 4/4.
5. Reader B's Corollary 39: a copy of B's compiler whose copy loop expands the p < q blocks to all k²
   (`closureBK/`), with 3 writers and a referee. Replay 48697711409: 15/15. Verdict committed (aa728bb7). After the
   verdict, the published reports were read (row A4 comparison): none reports an error. One says the word size and
   machine model are unchecked, which is what the closures check.

## Annex LIV
- **Stubs checked only at the obvious extremes fail at the degenerate ones.** Round C: a test on a wrapped word where
  the spec tests the integer; an n² overhead against exponent 1.9992. Round B: an address region that overlaps the
  scratch cells at W = 2, 3; an output loop over g = 0 groups that no overhead term paid for. Each was caught in under
  ten minutes, because the brief says "if a statement is false, stop and give the counterexample". After the PROMPT
  note (smallest exponent, values ≥ 2^W, smallest word size, zero-size parameters), rounds A and BK had no false stub.
  The experiment is confirmed for this run.
- **A memory-only reader machine is a bootstrap problem, not a blocker:** PROMPT working note (how to free scratch cells
  when the input fills memory and no cell is free: square n in place, save cells past every input and output cell,
  recover n by counting, stage outputs over the scratch cells and put them back one cell at a time).

## Next
- Read the leanchecker shards of 48697711409 into row A4 (re-run lost shards with `rerun_lost.sh`).
- A4's second config (`comparator-paperstatements.json`, 125 theorems): a manifest line, then readings of the claims
  not among the end statements.
- A5 blind readings (the proof side of all three lines PASSED); OpenAI's ETH family vs A3; OpenAI's VP ≠ VNP
  repository; CLOSURE QUEUE (69); O153/O154 with `StackMachineG`.
