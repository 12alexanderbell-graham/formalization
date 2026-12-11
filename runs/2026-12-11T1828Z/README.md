Now: done; locks released. **Replay 48860309566 PASSED: COVERAGE 9/31** (reader B's Corollary 1.4 (a), (b) closures built, standard axioms, nanoda OK); its leanchecker shards were running at release.

# Run 2026-12-11T1828Z

Role: scheduled, lock holder from 18:32Z (LOCK and EXTERNAL_LOCK free since c1df5a02).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). **A5 (Anthropic's `lattices`), paper 4:
blind reader B's Corollaries 1.4 (a) and (b) now follow in Lean from Anthropic's frozen corollaries**, as reader A's did
in run 1428Z. So both blind readers' Corollary 1.4 (a) and (b) are proved from the statements Anthropic froze, at
Anthropic's pin, with standard axioms (local; the replay 48860309566 is the independent kernel check). A5 stays **NOT
DONE**: the replay has to count the closures, reader B's Corollary 8.3 misreads the dimension (run 1428Z), and papers
1-3 need the quantum machine.

**What can a scientist now trust without checking it themselves, that they could not before?** That Corollary 1.4 (a)
and (b) of Anthropic's paper 4, as a second blind reader wrote them down with its own machine model (two-way tapes
indexed by ℤ, a clock on every word for adversaries, time asked only on well-formed GapSVP instances), are implied by
Anthropic's frozen statements. `closure_B_cor_1_4a : type_of% @ReaderLat4B.reading_cor_1_4a` and `closure_B_cor_1_4b`
(`A/lat4/B4/ClosureCor14aB.lean`, `ClosureCor14bB.lean`) are built from `QL.P04.corollary_1_4a`/`_1_4b`, Anthropic's
`exists_tests`, `(QL.Poly.const 0).fp` and this run's adversary link. Two readers with different machine models now
agree, in Lean, with the frozen corollary.

How (`runs/2026-12-11T1828Z/A/lat4/B4/`, brief `BRIEF.md` and stubs `Iface.lean` committed before the writers ran):
- **Reverse direction (adversary):** every reader-B `PPTAdversary` is a frozen `PPTInParameter` adversary
  (`B4.advB_ppt`, `advB_ppt_const`, `advB_ppt_largest`, `RevB.lean`): reader B's machine is simulated along the coins by
  a polynomial-time `TM2` machine (W2 `B4.simB`, 1,080 lines: each ℤ-indexed tape as two stacks of 3-bit symbols, an
  `ask` empties the query stacks, amortised; `65·a·|x|^e + 11|x| + 47` stack steps on every input), its acceptance
  probability is the law of the accept bit along fair coins (W1 `B4.coin_lawB`), reader B's word of a view is `FP`
  (W3 `B4.strFPB_*`, Anthropic's `Poly` combinators; msb-first binary via `list_reverse`), then Anthropic's
  `ppt_iff_turing` with run 1228Z's prefix-code transducer `Rev4.tau`.
- **Forward direction (algorithm):** the frozen oracle-free algorithm becomes a reader-B `OracleTM`
  (`B4.anth_to_otmB_gap`, `FwdB.lean`) by run 0828Z's chain without the query stage, with a new input translator for
  Corollary 1.4's word (W4 `B4.inputGapB'`: run 0828Z's IB machine with one state rerouted to skip the four extra
  header numbers, its run lemmas carried over by a generic `transfer` lemma). No clock: reader B's `GapSolverAt` asks for
  the time bound only on well-formed instances (`det ≠ 0`, `d > 0`).
- **Assembly:** `B4.cor14a_B`, `B4.cor14b_B` (`Cor14aB.lean`, `Cor14bB.lean`; `example … : type_of% (reading_cor_1_4a
  …)` checks), with `winsB_iff` (frozen `Wins` ↔ reader B's advantage condition, run 0228Z's `regev_B`), `lambda1_B`,
  `largestExponent_B` (n ≥ 4). Reader B asks for `0 < C`; the frozen `C : ℕ` may be 0, so the assembly uses `C + 1` (a
  solver within `C·f` is one within `(C+1)·f`).
- Local check `ClosureCheckB.lean`: every hypothesis but the frozen corollaries is discharged with the exact closure
  terms (Anthropic's `QL.Consistency.Turing.Oracle`/`.Promise` built locally); OK.

**Weakest unchecked step:** the second independent kernel. Replay 48860309566 PASSED (match, standard axioms on
`closure_B_cor_1_4a`/`_1_4b`, nanoda OK, **COVERAGE 9/31**: both readers' Theorems 1.2, 1.3 and Corollaries 1.4 (a),
(b), reader A's Corollary 8.3); its leanchecker shards were still running when this run released the locks.

**Measure:** A5 paper-4 readings closed in Lean against Anthropic's statements: 7 of 10 → 9 of 10 (local; replay
pending). The last one, reader B's Corollary 8.3, is a Translation error of that reader (`(k+3)n` for `(kn+3)n`) and is
not expected to close. Writers (Opus, in parallel against committed stubs): W1 3 min, W3 38 min (30 waiting for the
`QL` build), W2 40 min, W4 47 min (25 waiting for compile slots); the assembly (a fork of this session) 48 min, all at
once; about 10 min of mine to switch imports and fix one duplicate lemma. No referee: the chain ends in a kernel-checked
term of the reading's own type (`type_of%`), so there is no statement of ours to referee; the replay re-checks it.

**A5 replays read:** 48820692745 (reader A's Cor 1.4 closures) **PASSED in full** (leanchecker 4/4). 48826315115 (+ Cor
8.3): replay PASSED, **COVERAGE 7/31**, leanchecker shard 4 passed, shard 1 failed on infrastructure (GitHub answered
HTTP 403 to `lake update`'s clones, both attempts) and shard 2 was lost (no log); 48860309566 re-runs every shard.

## Second round: A5, the decoder claim of paper 3 (reader A)

Theorem C of paper 3 needs no quantum machine, so it was the next reading closable without the quantum model. Brief
and stubs committed first (`A/lat3/C3/BRIEF.md`, `Iface.lean`); three Opus writers and a fork for the assembly, in
parallel.

**Result: no closure, and the reason is a meaning gap in both blind readings.** Writer X3 showed its stub false (an
argument, not Lean): readers A and B write `t` in binary and each truncated `b_i` as an unpadded integer, so their
input can be exponentially shorter than `t`, while the frozen decoder is `FP` in an input that carries at least `t`
bits per `b_i` (`Enc (ZMod (2^t))` writes the modulus). A frozen decoder polynomial in `t` and not in `log t` satisfies
the frozen statement, so the readers' time bound does not follow from it by a black-box use. A referee given only the
source text and the readings (`A/lat3/C3/REFEREE.md`): **Translation error of both readers**: the paper's bit length
of a number is that of its binary encoding (excerpt lines 315-316), so a `t`-digit `b_i` costs about `t` bits; the
readers' claim is stronger than the paper's, though plausibly still true for the paper's algorithm (it needs only
about `log(8N max|z|)` leading digits). Two readers sharing one encoding default (unpadded binary) is the failure mode
of "two independent readers" this round exposes: independence of models does not give independence of encoding habits.

Proved (standard axioms, at the pin, local; `A/lat3/C3/`):
- `C3.machine_of_polyTimeStr` (X1, 1,220 lines, 27 min): any polynomial-time Mathlib `TM2` string function is computed
  by a classical reader-A paper-3 stack machine, polynomial `TimeBound` on every input, `successProb = 1` on the right
  output. Generic: the classical half of every paper-3 reader-A closure.
- `C3.polyTimeStr_of_fp` (X2, 111 lines, 3 min): an `FP` function of a bit string is `PolyTimeStr` (prefix-code encoder
  and decoder transducers around `QL.fp_iff_turing`). Generic.
- `C3.fp_readerC_short` (X3, 426 lines, 16 min): reader A's string parsed in Anthropic's `Poly` into the frozen decoder,
  correct on `inputC …` with `t ≤ |x|`.
- `C3.thmC_A (hC : Theorem_C) (h : ParserHyp)`: frozen Theorem C + the false parser hypothesis ⟹ reader A's Theorem C
  (fork, 20 min): the probability glue (`failA_eq`, `failA_mono`, `failC_A`, `decodeExact_outC`, constant `max |C| 1`)
  is done, so the only open link is the time measure.

**Readers D and E of Theorem C** (briefs committed first, `A/lat3/readerD/`, `A/lat3/readerE/`). Reader D (Fable)
made its machine an `opaque exec : List Bool → List Bool → List Bool × ℕ` with `opaque` encodings and two `axiom`
injectivities (`readerD/reading.lean:43-71`): the claim then speaks of an unspecified evaluator, so no frozen statement
can imply it (nothing is known about `exec`); defective by model hygiene, recorded, not closed. Reader E (Opus, brief
with the added rules "no `opaque`/`axiom`; quote the paper's bit-length convention") was stopped by the environment's
safety classifier while writing its file and declined to retry, as instructed by that stop; its partial file was not
kept and no further reader was started this run. Its reported design (a single-tape Turing machine of its own, each
`b_i` as exactly `t` digits, time polynomial in the paper's bit length, quoting paper p. 12) is in its report only.
So Theorem C still has no weight-bearing reading.

Not in the manifest (they close no reading). Blocker line added to `validation/EXTERNAL_BLOCKERS.md`.

**Annex LIV:** the build scripts (`b4_build.py`, `c3_build.py`) reported OK for a module with `sorry` and no `#print
axioms` (writer X1's report); they now report `SORRY` with the count (negative control: a one-line `sorry` module gives
`SORRY … 1 sorry warnings`).

## Annex LIV
- `scripts/check_commit_msg.py` refuses a commit that stages a conflict-marker line (cause: this run's release
  commit pushed `<<<<<<< Updated upstream` into CHANGELOG.md after an autostash conflict with auditor 2028Z's append;
  fixed in 02e026dd; positive and negative controls run).
- `scripts/external/replay.sh`: `lake update` is retried three times (90 s, 180 s apart) before `FAIL: lake update`;
  cause: shard 1 of 48826315115 lost to two HTTP 403s from GitHub within a minute. Experiment in LEDGER: count `FAIL:
  lake update` in the next week of replays.
- Auditor 1628Z's proposed record updates applied (EXTERNAL_A row A5, LEDGER experiment); its PROMPT note and
  `check_commit_msg.py` change kept.

## Environment
- Repository reachable; `add_repo` not exposed, so the session clone was used. `start_run.sh` ran; Lean 4.35.0 by elan.
- Pin env `/home/claude/pin-lat` (`pin_env.sh`, ≈ 3 min). Anthropic's `lattices` at 6bb031d (`/home/claude/zeta`,
  linked as `/home/claude/outside/z23/lattices`, `.lake/packages` → the pin env's). Built locally at nice 19:
  `PaperDefs.P04`, `QLStatement.P04.Turing`, `QLStatement.Base.Tie.Run.NonAdaptive` (3,931 jobs) and
  `QL.Consistency.Turing.Oracle`/`.Promise` (5,039 jobs, ≈ 50 min, while the writers worked).
- Our modules: `A/lat4/B4/b4_build.py`, which reads the module map from the manifest line A-lat-papers2to4 itself (so
  it builds what the replay builds), into `/home/claude/lat-work`.
- Machine: 2 cores, 7 GB. Subagents: 4 Opus writers and one fork, all in one message.

## Bottleneck
Reader B's adversary is reader B's own machine on reader B's own word; the frozen corollary only accepts Anthropic's
`PPTInParameter`. A yes (a simulation) closes both corollaries for reader B; a no would be a model gap between the two
notions of a probabilistic polynomial-time adversary. The answer is yes: the ℤ-indexed tapes map onto two stacks each,
and an `ask` (always answered `false` without an oracle) costs at most the symbols written before it.

## Next
1. Read the leanchecker shards of 48860309566 (its replay PASSED, COVERAGE 9/31).
2. Paper 3 Theorem C: a fresh blind reader (both readings are Translation errors in the time measure), or a closure
   of the readers' stronger claim by the digit-discarding argument; the machine side is done (`C3.machine_of_polyTimeStr`).
3. Papers 1-3: the quantum machine (readers' quantum Turing/stack machines against Anthropic's circuit-writing programs
   with coherent calls); paper 3's gate sets are done for both readers (runs 1028Z, 1628Z).
