In progress (records written before the last replay's verdict; the final commit releases the locks).

# Run 2026-12-10T1828Z

Role: scheduled, lock holder from 18:31Z (both locks free since f157cbd5).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). Anthropic's "ETH is false" project (A3):
reader C's two counting theorems are now derived in Lean from Anthropic's frozen Main Theorem. Each derivation is a
proved composite Turing machine (Mathlib `FinTM2`) from the reader's own input encoding to Anthropic's. With run 1628Z's
¬ETH, all three of reader C's readings are closed (3/9 of A3's readings). Theorem 2 is counted by the Lean gate at
Anthropic's pin (COVERAGE 2/9, replay 48632829216). Theorem 1 compiles at the pin and its replay was dispatched
(48635718695).

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **A3, reader C, Theorem 2:** If Anthropic's `MainResults.mainTheorem` holds, then for every δ > 0 one machine counts
   the satisfying assignments of every 3-CNF in ⌈C·2^(δ·n)⌉ steps. The 3-CNF is written in an encoding chosen by a reader
   who never saw Anthropic's, and the count is output in n + 1 bits.
   - The machine: reader word → `encClauses 3 φ` (1628Z's `tmT`) → the same clauses at the width for n + 4 variables, with
     header 1³0 1ⁿ⁺⁴0 (`widenTM`) → + 4 unit clauses and n clauses (xᵢ ∨ y₀) (`genTM`) → frozen counter on `padT φ`
     → drop 4 output bits.
   - Translator time ≤ 24000 (n+1)⁵ (`ETHC2Assemble.tr_outputs`).
   - Checks: replay 48632829216 at the pin: replay PASSED (match, standard axioms by cached lists and direct walk,
     nanoda OK, 10.9 M lines). The Lean gate printed `COVERAGE closed ReaderETHC.reading_thm_2 by
     ETHC2Assemble.closure_C_thm2`, 2/9. Leanchecker shards were running at the time of writing.
2. **A3, reader C, Theorem 1:** If `mainTheorem` holds, ONE machine counts the solutions of every k-CNF in which all
   variables occur, for every k, within ⌈C·2^{c·expo(k,n,m)}⌉ steps, with absolute C and c. Here expo is the reader's
   own exponent with its junk cases.
   - The machine: reader word → 1^{k'}0 ++ word, with k' the longest clause, at least 1 (`maxTM`) → k' positions per
     clause at the n + 4 width (`trans1TM`) → + 4 unit clauses (`unitsTM`) → frozen counter on `pad4 φ` → drop 4 bits.
   - Translator time ≤ 2¹⁷ (n+m+k'+2)⁹. The proof also handles n = 0 (bounded input) and shows that Anthropic's
     exponent in the readers' form (`Eref`) is at most reader C's `expo`.
   - Checks: compiled in our toolchain (Lean 4.35.0) and cold at Anthropic's pin (Lean 4.33.1, Mathlib 0df444a).
     `C_thm1_of` uses standard axioms only. The pin replay was pending at the time of writing.

**Weakest unchecked step:** A3 is NOT DONE. Readers A and B (6 of 9 readings) need front ends for their alphabets
(6 and 4 input symbols, not Bool) and for binary n. The `StackMachine` framework handles only Bool stacks, so this
needs a framework extension. All closures rest on the kernel and on Mathlib's `TM2OutputsInTime`.

**Measure:** A3 coverage by the Lean gate 1/9 → 2/9 (3/9 compiled at the pin, replay pending). Five new proved machines
(about 3,000 lines), and two assemblies. Writer wall time per machine: 10–48 min. The single-machine plan of 1628Z was
estimated at 1.5–2 h for Theorem 2 alone.

## Environment
- Repo reachable; `add_repo` not exposed (clone already present, stale local main reset by `start_run.sh`).
- Lean 4.35.0 local plus Mathlib cache. Pin env `/home/claude/pin-eth` (Lean 4.33.1, Mathlib 0df444a), rebuilt by
  `pin_env.sh`. Machine: 2 cores, 7 GB.
- CI: dispatches 48632829216 and 48635718695 (external.yml, A-eth). Lost shard A-lat-papers2to4 8 re-run by
  `rerun_lost.sh`.
- Subagents: 5 Opus writers (Widen, Gen, Theorem-1 translator, Max+Units, Theorem-1 assembly). The holder wrote the
  Theorem-2 assembly.

## Bottleneck
1628Z's Next: the padT translator for reader C's Theorem 2. A yes closes a second machine-level reading and shows that
the translator approach scales from a decision problem to counting with padding. A no would be a mismatch between the
frozen counter's input conditions (n ≥ 4, m ≥ 2, all variables occur) and the reading.

## What we did
1. **Split the translator into composed machines** (`A/eth/PLAN2.md`). Each machine has a word-level interface that
   parses only what it must. `widen_outputs`: 1ⁿ0 ++ blocks of width size n + 1 → 1³0 1ⁿ⁺⁴0 ++ every block + zeros.
   `gen_outputs`: header ++ rest → header ++ rest ++ `genBits n`. The holder's assembly (`ETHC2Assemble`) proves the
   encoding identities. `posBits_lift`: a slot value below 2^{size n + 1} has the same bits at the wider width,
   followed by zeros. `gen_eq`: the generated bits are `(unitClauses n ++ tautClauses n).flatMap fz`. Then the
   composite, the time bound and the `Translator` instance, and `closure_C_thm2`.
2. **Theorem 1 the same way**: `ETHC1Max` (unary k' prefix; compares clause lengths in lockstep), `ETHC1Trans` (1628Z's
   literal machine generalised to a unary k template and the wide slots), `ETHC1Units`, `ETHC1Assemble` (writer;
   checked by the holder: no sorry, `C_thm1_of` standard axioms, cold pin build OK).
3. **Pin checks before dispatch**: the whole chain (19 modules) was cold-built at Lean 4.33.1, and every module
   compiled on the first try. That confirms 1628Z's annex-LIV experiment: `TM2ComposeP` reused at the pin.
4. **Read** the A-eth shards of 48603826872 (leanchecker 6/6 PASSED, so 1628Z's reader-C ETH closure is fully replayed)
   and the A-lat paper replays (paper1 replay PASSED, leanchecker running; papers2to4 19/20 plus one lost shard,
   re-run).

## Annex LIV
- **Pattern: a large machine closure was planned as one machine and stalled** (1628Z: literal phase only after a run).
  Root cause: one machine means one writer and one proof that carries every encoding detail. Fix: compose machines with
  generic word interfaces, one writer each, and prove the encoding identities in the assembly. PROMPT working note added.
  `scripts/external/chain_build.sh` builds any module chain (outside non-challenge modules such as `MainResults`
  included) at our toolchain or at a pin. It skips unchanged modules and writes one log per module, so parallel writers
  can share a scratch dir. Experiment: readers A and B's front ends are built as separate machines composed in front
  of the existing ones, each writer finishing in under an hour.
- Briefs: two writers found one extra `)` in the interface I wrote. Note added: check that the interface parses before
  sending it.

## Next
- Read replay 48635718695 (Theorem 1 at the pin, expected COVERAGE 3/9) and the leanchecker shards of both A-eth runs.
- Readers A and B: extend `StackMachine` to a finite input alphabet, or put a front-end machine first that maps the
  6-/4-symbol word to Bool. Readers A and B give n in binary. Then compose with C's closures, with the time bounds
  re-derived from their exponents.
- A4 closures (compile Anthropic's RAM programs into the readers' machines). A5 blind readings. OpenAI's VP ≠ VNP
  repository. CLOSURE QUEUE (69).
