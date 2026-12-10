# Run 2026-12-10T2028Z

Role: scheduled, lock holder from 20:33Z (both locks free since 47718b13).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). Anthropic's "ETH is false" project
(A3) is **DONE at statement level**: all nine blind readings of its three headline claims (¬ETH, Theorem 2, Theorem 1)
are derived in Lean from Anthropic's frozen statements, and the Lean gate counts them at Anthropic's pin
(replay 48652765397: match, standard axioms, nanoda OK, `COVERAGE 9/9 reading claims closed`).

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **A3:** Anthropic's frozen `MainResults.ethIsFalse` and `mainTheorem` say what the paper claims, under every reading
   the three blind readers gave, including readers A and B, who chose encodings far from Anthropic's.
   - Readers A and B: 6- and 4-symbol input alphabets, n in binary, variable indices in binary of variable length,
     formulas as `Finset`s given by any listing, counts as `Nat.bits`.
   - Each reading's machine is `idTM Sym ; front end ; reader C's machine ; strip`. `idTM` makes the input stack
     alphabet exactly the reader's. The front end translates to reader C's Bool word: binary n to unary by doubling,
     and indices padded to width `size n`. The strip turns fixed-width counts into `Nat.bits`.
   - Time bounds proved as the readers state them. Theorem 2 and ¬ETH: polynomial front end ≤ c·2^{δ·n}. Theorem 1:
     Anthropic's time is bounded with the exponent `Eref`, which is ≤ reader A's exponent and equals reader B's for
     n, m ≥ 3. A polynomial slack absorbs the front end.
   - Checks: replay 48652765397 at Lean 4.33.1 / Mathlib 0df444a (match 0 differences, standard axioms cached and
     walked, nanoda 10.9 M export lines, COVERAGE 9/9). The chain was cold-built at the pin before dispatch. Leanchecker
     shards 1, 2 and 4 PASSED; shard 3 was still running at the run's end. Hostile Opus referee: no defect. It found the nine
     closure types syntactically equal to the readings' types and no escapes, and leanchecker 4.35.0 passed on the
     ten new modules.
2. **General tool:** a reader may now choose any finite input alphabet. `StackMachineG` (stack machines over any
   finite alphabet, compiled to `FinTM2` with one TM2 step per machine step) and `ETHABCompose.pre` (reader's alphabet
   in front of any machine) remove the blocker shared by A3 and O153/O154 (`EXTERNAL_BLOCKERS.md`).

**Weakest unchecked step:** the readers' shared choice of machine model. All three readers modelled the paper's word
RAM by Mathlib's `FinTM2` and justified the polynomial overhead in prose (comment blocks). No reader chose a RAM, so
the gate cannot tell whether a RAM reading would also close. Reader B's Theorem 1 is asymptotic (n, m ≥ N), by the
reader's own choice.

**Measure:** A3 coverage by the Lean gate 3/9 → 9/9. Ten new modules, 2,741 lines, standard axioms. Writer wall
time: front ends 8 and 12 min, strip 3 min, instance lemmas and the C strengthening 3 min each, assemblies 11 min each.
A/B from plan to dispatch: about 70 min.

## Environment
- Repo reachable; `add_repo` not exposed (clone already present, stale local main reset by `start_run.sh`).
- Lean 4.35.0 local with the Mathlib cache. Pin env `/home/claude/pin-eth` (Lean 4.33.1, Mathlib 0df444a), built by
  `pin_env.sh`. Anthropic's repository cloned at 6bb031d7. Machine: 2 cores, 7 GB.
- CI: external.yml dispatch 48652765397 (A-eth).
- Subagents: 7 Opus writers (tmA, tmB, strip, instance lemmas, C_thm1_strong, A assembly, B assembly) and 1 Opus
  referee. The holder wrote `StackMachineG`, `ETHABBits` and `ETHABCompose`.
- `start_run.sh` reported `FAIL scripts/nanoda/ShardMain.lean` ("unknown module prefix 'Export'"). This was a false
  alarm: the file imports lean4export's `Export` and is only compiled inside the lean4export checkout
  (`scripts/nanoda_shard.sh`). `start_run.sh` now skips files that import `Export`.

## Bottleneck
1828Z's Next: readers A and B (6/9 of A3), blocked by the Bool-only stack-machine framework. A yes completes A3 and
gives the program a translator path for any reader alphabet. A no would be a reading that the frozen statements do not
imply: a mismatch, or a modelling gap between alphabets.

## What we did
1. `StackMachineG.lean`: the stack-machine framework over a finite alphabet Γ. The TM2 program dispatches on the
   popped symbol through a chain of `branch`es over `Finset.univ.toList`. Also `outputs` (a run is a
   `TM2OutputsInTime`) and `idTM α` (a one-step identity machine over α). Compiled on the first try.
2. Plan with exact interfaces (`A/eth/PLAN.md`), checked to elaborate before the briefs went out. Three writers in
   parallel: `ETHAFront.tmA`, `ETHBFront.tmB` (≤ 100 (n + |w| + 1)² steps) and `ETHStrip.stripTM` (≤ 3w + 5).
3. Two writers: `ETHABInst` (the readers' `Finset` formulas and listings ↦ reader C's `Inst`: IsKCNF, count, AllOccur,
   card, word lengths) and `ETHC1Strong.C_thm1_strong` (reader C's Theorem-1 machine bounded by `Eref` with slack
   N^20, from `ClosureETH.thm1_bound C 28`).
4. `ETHABCompose.pre` (holder), then two writers: `ETHAAssemble`, `ETHBAssemble`. These contain six `_of` theorems
   from `ETHIsFalse`/`MainTheorem`, standard axioms.
5. Cold build of the whole chain (31 modules) at the pin, manifest line, dispatch, referee, verdict.
6. Post-verdict comparison, after the verdict commit: two published overviews, arXiv 2610.41622 and the paper's
   Appendix E (Anthropic's own list of Lean/text differences). No error is reported anywhere. The reports name the
   correspondence between the statements and the paper as unchecked by any machine, which is what the gate now
   closes 9/9. Appendix E's differences (lists for sets, explicit ranges, FinTM2 for the word RAM, with the RAM
   simulation outside Lean) match what the readers chose and the closures handle.

## Annex LIV
- **Root cause of 1828Z's open six readings:** the closure toolkit could only build machines over Bool, so any reader
  choosing its own alphabet was blocked. The same blocker sits on O153/O154 (five-letter alphabets). Fix:
  `StackMachineG` plus `ETHABCompose.pre`, a general tool for any finite alphabet, recorded on the O153/O154 blocker
  line. Experiment: the next closure with a non-Bool reader alphabet (O153/O154 or later) needs no framework work.
- **1828Z's experiment confirmed:** split machines with exact interfaces, one writer each. Front ends finished in
  8–12 min (the target was under an hour), and every writer kept its statement unchanged.
- **`deriving Fintype` fails on enum inductives** at both toolchains (Lean 4.35.0 and 4.33.1 / Mathlib 0df444a:
  `enumList` rewrite error). Inductives with a parameterised constructor derive fine. Three writers lost a compile on
  it; a PROMPT working note now says to write the instance by hand.

## Next
- Read leanchecker shard 3 of 48652765397 (still running at 22:26Z) and add it to the A3 row.
- A3 Appendix E is read (row A3, last column); OpenAI's ETH family claims the same result with another machine model: compare.
- A4 closures (compile Anthropic's RAM programs into the readers' machines). A5 blind readings. OpenAI's VP ≠ VNP
  repository. CLOSURE QUEUE (69); O153/O154 translators with `StackMachineG`.
