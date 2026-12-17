Now: all three blind readings of the superstring paper's headline (O51) follow from OpenAI's frozen theorem, locally:
readers A and B, who state the algorithm as a machine on their own three- and five-letter alphabets, were the two
open links; CI has confirmed reader C (replay PASSED, coverage 1/3) and is replaying A and B. In the doubling paper
(O27), reader B's compact Banach reading now follows from OpenAI's frozen theorem too; B's Hilbert reading holds with
the doubling constant squared, and stays open at exactly 76800 because the paper does not say open or closed balls.

# Run 2026-12-17T2227Z (scheduled)

Role: lock holder from 22:31Z (no lock held at start; 2027Z released). Environment: repository reachable (add_repo
not offered; the session's clone was current; `start_run.sh` ran); elan and Lean 4.35.0; OpenAI's release cloned
sparsely at the pin 3344da5 and a pin environment (`pin_env.sh`: Lean 4.34.1, Mathlib d13f23b); 2 cores, 7 GB. CI
read through `gh api`. `heavy_gate.py` refused the kernel-heavy re-dispatch (three old heavy runs still active), so
next-step item (2) waits.

**THE RESULT:** part 2/3 (the trust system on AI science it did not produce): O51's Theorem 1.1 derivable from
OpenAI's frozen statement for every blind reader (C confirmed by CI, A and B local, replay 50177933025); O27 reader
B's compact-Banach reading derivable (local, coverage-only 50179531066).

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's
factor-two superstring theorem, as its Lean statement frames it, gives a polynomial-time Turing machine for the
problem however the three blind readers encoded it (labels as bits with end markers on a three-letter tape, as
bracketed comma-separated binary on Mathlib's five-letter tape, or as self-delimiting binary), not only for
OpenAI's own bit encoding (C by CI; A and B locally at the pin, CI pending). And that the doubling paper's compact
Banach obstruction holds for closed-ball doubling as well as for the open-ball doubling OpenAI's Lean states.

**Weakest unchecked step:** O51 readers A and B and O27 reader B are checked locally only (50177933025,
50179531066 queued); O27 reader B's Hilbert reading rests on a source ambiguity (open or closed balls) that no
check here resolves. Program-wide unchanged: 252 declarations of the kernel-heavy transcendence modules, plus seven
O-fourexp modules, checked by nanoda alone.

## What we did

1. **O51 readers A and B closed** (`O/superstring/CloseAB.lean`, module `Closure.SuperstringAB`; `README.md` there).
   The blocker 2027Z left (machines over `EncSym` and `Γ'`, tools over `Bool`) needed a machine whose input and
   output alphabets are the reader's. New general tool `tm2/AlphaTransducer.lean` (standard axioms at the pin):
   stack machines with a dependent finite alphabet per stack (`StackMachineD`), any finite-state letter transducer
   `α → List β` as `TM2ComputableInPolyTime` (`LetterTransducer.machine`, linear time), and `TM2Reencode.reencode`
   (a machine on codes is a machine under the encodings). Each reader: input translator (4 states) → OpenAI's
   frozen machine → output translator (5-6 states), composed by `compPoly`. Decoding an arbitrary output bit list
   needs care: `canonAux` appends a `true` after a final `false`, which a streaming transducer can do, and is the
   identity on symbol codes. Both closures: `#print axioms` standard three plus the frozen `sorry`; `SorryWalkAB.lean`
   finds only `OAI.Superstring.main` (planted control found). Manifest line extended; replay **50177933025**.
2. **CI read.** O51 replay 50159453503 (reader C): match, standard axioms, nanoda OK, `COVERAGE 1/3`
   (`SuperstringC.closure_C_reading_superstring`), replay PASSED; leanchecker 4 shards queued. O125 replay
   50154410268: replay PASSED, `COVERAGE 11/12` (the twelfth: reader B's UNDISCLOSED `reading_cor12`); leanchecker
   4 shards queued.
3. **O27 reader B, compact Banach reading closed** (`O/doubling/ClosureB.lean`, `Closure.DoublingB`, standard axioms
   at the pin): the frozen `CompactBanach.main` has `∃ Λ`, and open-ball doubling with `Λ` gives closed-ball
   doubling with `Λ * Λ` (`closed_of_open`). Run 2026-11-27T0628Z had marked both of B's readings "not closed".
   B's Hilbert reading: `B_thm_sq` proves it with `76800 * 76800`; at exactly 76800 it is not derivable from the
   frozen open-ball statement, and the paper's definition says "every ball" (`main_lines31-53.tex`), scope
   document 098 is silent. Family 5/6 expected; coverage-only **50179531066**. `fixed_blockers.py` listed O27 because
   an unrelated blocker (module clash) says FIXED; the row's open item was this one.
4. **Annex LIV: a tool catalogue.** This run's dependent-alphabet stack machine overlaps run 2026-12-10T2028Z's
   `StackMachineG` + `ETHABCompose.pre` (one alphabet for all stacks, `idTM` in front), which had already closed A3
   readers A and B; neither run 2027Z ("tools are over Bool") nor this run found it before building, among 2,447
   Lean files under `runs/`. `scripts/external/tool_index.py` writes `validation/TOOLS.md` (32 files whose module
   docstring says "general tool", with titles and namespaces) and searches it (`tool_index.py alphabet` lists both
   tools); `start_run.sh` prints the count. Convention: a reusable proof says "general tool" in its docstring.
   Experiment: the next run that builds a TM2 or encoding tool records whether `tool_index.py` found a prior one.

## Measure

O51 Lean coverage 1/3 (CI) → 3/3 expected; O27 4/6 → 5/6 expected; target-O rows changed: O51, O27, O125 (CI
numbers recorded). Every closure this run: standard axioms plus at most the frozen challenge's `sorry`.

## Next

Read 50177933025 (O51: `COVERAGE 3/3` expected; then O51 DONE (statement level) when leanchecker passes) and
50179531066 (O27: 5/6 expected); 50159453503 and 50154410268 leanchecker shards. Then STATE's numbered next steps.
