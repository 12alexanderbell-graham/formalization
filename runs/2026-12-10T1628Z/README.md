Finished (17:42Z; locks released at the final commit).

# Run 2026-12-10T1628Z

Role: scheduled, lock holder from 16:35Z (both locks free since bc325429).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). First closure of a blind reading of a
complexity claim stated about machines: Anthropic's "ETH is false" (A3). Reader C's reading is a different Turing-machine
encoding of 3-SAT. It is now derived in Lean from the frozen statement by building and proving a translating machine,
and the replay's Lean gate counts it (1/9). Also new targets: Anthropic's 3SUM/APSP paper (A4) has three blind readings,
and Anthropic's lattice-cryptography project (A5) has its first proof replay.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **A3, reader C:** If Anthropic's Lean theorem `MainResults.ethIsFalse` holds, then ETH is false in an encoding
   written by a reader who never saw Anthropic's. In that encoding n is in unary, literals are continuation, sign and a
   fixed-width index, and clauses are lists with no two equal as sets.
   - The derivation is a machine, not prose. A stack machine translates the reader's word into Anthropic's word in at
     most 30(n+1)²(m+1) steps, and the composite with Anthropic's decider meets the reader's ⌈C·2^(δ·n)⌉ bound.
   - Checks: replay 48603826872 at Anthropic's pin. Match, standard axioms (by the cached lists and by the direct walk),
     nanoda OK (10.9 M lines), COVERAGE 1/9. The six leanchecker shards were running at the end of the run.
2. **A5 machine config:** Anthropic's 63 theorems relating its machine model to the textbook classes (P, BPP, BQP,
   PSPACE, Turing machines) are proved with standard axioms.
   - Checks: replay 48594828030, match 0 differences, nanoda OK, leanchecker 20/20.
   - That says nothing yet about what they mean (no blind reading).

**Weakest unchecked step:** A3 is NOT DONE. 8 of 9 readings are still open, among them every reading of the Main
Theorem and of Theorem 2, and both other readers' encodings (6- and 4-symbol alphabets, n in binary) need their own
front-end machines. Reader C's ETH closure rests on the kernel and on Mathlib's `FinTM2`/`TM2OutputsInTime`, whose
step count is one block per step.

**Measure:** A3 coverage 0/9 → 1/9 (Lean gate, replay at the outside pin). Outside lines with a proof-side replay
PASSED: + A-lat-machine. Blind readings: + 15 (A4, three readers, five claims). Annex-LIV experiment of run 1428Z
confirmed: the axiom direct walk runs and agrees with the cached lists on Lean 4.33.1 (A-eth, 72,360 constants) and
4.34.1 (A-lat-machine).

## Environment
- Repo reachable; `add_repo` not exposed. The clone was shallow, detached, with a stale local `main`. That `main` was
  an ancestor of origin/main, so it was reset to it, and then `start_run.sh` ran.
- Lean 4.35.0 is the repository's toolchain. The pin environment `/home/claude/pin-eth` (Lean 4.33.1, Mathlib 0df444a)
  serves Anthropic's eth and 3sum-apsp. Machine: 2 cores, 7 GB.
- Subagents: 3 blind readers (Opus, Sonnet, Haiku) and 2 Opus closure writers. Web reads: only after verdicts (O161, A2).

## Bottleneck
1428Z's Next put the A3 eth closure first. The machine model is the place where a weaker statement could hide, and every
reading needs a machine to bridge it. A yes (a closed reading) shows the frozen statement implies an independent
machine-level reading of "ETH is false". A no would be a reading the frozen statement cannot reach, which is a finding
or a reader error.

## What we did
1. **A3 eth closure** (`A/eth/PLAN.md`, `A/eth/closure/`). The holder read the three readings and found all true given
   the frozen statements: no reading is refuted. The route: reader word → translator (stack machine) → frozen machine
   → output map. Theorem-2 readings use `padT`: four fresh variables forced true, plus (xᵢ ∨ y₀) for every i, so every
   variable occurs and the count is unchanged. Theorem-1 readings use `pad4` with the longest clause k'.
   - `EthPad`, `EthBounds` (writer F1, about 40 min, no statement false):
     - the padding facts;
     - `pow_le_exp`;
     - `eth_small` (s₃ = 0 gives `InTime 3 δ'` for some δ' < δ);
     - `timeMin_three_le`;
     - `thm1_bound`: timeMin C k' (m+4) (n+4) + poly ≤ 2^{C'(E+1)} with the readers' exponent, junk cases checked,
       C' = 400C + 20d + 1.
   - `ETHCMachine`, `ETHCTrans`, `ETHCBounds`, `ETHCClosure`, `ETHCFinal` (writer F2, about 21 min). `C_eth_of :
     ETHIsFalse → ¬ ReaderETHC.ETH`. The literal (i, p) becomes the slot `!p :: bits(i+p)` at width size n + 1 (incremented
     on the fly), and empty positions come from a binary counter of n. `closure_C_eth : type_of%
     @ReaderETHC.reading_eth_false`.
   - Holder's checks: a cold build of the whole chain at Anthropic's pin (`/home/claude/ethpin`). The old
     `runs/2026-12-04T0028Z/tm2/Compose.lean` did NOT compile there (`dite_eq_left` is absent from Lean 4.33.1). The
     portable copy `TM2ComposeP.lean` changes only that simp lemma and compiles under 4.33.1 and 4.35.0.
   - Then replay 48603826872 at that pin: PASSED, COVERAGE 1/9.
   - Reader C, Theorem 2: `ETHC2Closure.C_thm2_of_translator` proves the reading from `mainTheorem` given a translator
     `encInst I ↦ encInput 3 (padT …)`. The output machine `ETHC2Drop` drops the last 4 bits. The translator is not
     built: `ETHC2MachineOpen.lean` has the literal phase only (compiles; not a closure). These are compiled in our
     toolchain only, not yet at the pin.
2. **A4 3sum-apsp blind readings** (`A/3sum/`). Brief 9d7143a3 and verbatim TeX excerpts (arXiv:2610.06783v1: model,
   Theorem 2, Exact Triangle, Theorems 19, 21, 22, Corollary 39) were committed before any reader. Readings 8e09a0f2 were
   committed alone:
   - Reader A (Opus): one program per ν, w = c·clog₂(n+2), time ≤ C n^r for n ≥ N.
   - Reader B (Sonnet, namespace `ReaderB3S`, not the brief's `Reader3SB`): memory ℕ → ℕ, w = c(⌊log₂ n⌋+1).
   - Reader C (Haiku): ∀ᶠ n.
   - All three read 3SUM as three distinct positions, and all chose instruction sets richer than a minimal RAM (div,
     shifts, bitwise). So a closure must compile Anthropic's machine programs into theirs; it cannot shrink a reader's
     machine.
   - lint_binders: no hit.
3. **A5 lattices**: three manifest lines (A-lat-machine, A-lat-paper1 with 190 theorems, A-lat-papers2to4 with 140).
   Each was dispatched alone with 20 shards.
   - A-lat-machine PASSED: 328 files, match 0 differences over 63 declarations, standard axioms (cached and walked),
     nanoda OK, leanchecker 20/20.
   - Paper lines: still replaying at the end of the run (48594877271, 48594905902).
   - The project precompiles tactic modules to native code, which its own files run during elaboration. The kernel
     re-checks every term and nanoda found no error, so a verdict does not rest on that native code.
4. **Post-verdict report comparison** (blind rule lifted). O161: trackers and news found the same coverage limit and
   axioms, no statement error; the system added the independent kernels, the C^∞ check and three closed readings.
   A2: reports ask whether "every field" is formalized and give no constant; the system answers both (frozen theorems
   over every field, c = 1/1600²). Lead: OpenAI's rival "VP and VNP are different" (23 November) has no line. Written in
   `validation/EXTERNAL_O.md` (section O161 after the verdict) and `EXTERNAL_A.md`.

## Annex LIV
- **A shared tool module must compile at every outside pin it is used with.** `Compose.lean` was written at OpenAI's
  pin and broke at Anthropic's older one. That was caught here only by a cold pin build before dispatch, not by any gate.
  Fix: `TM2ComposeP.lean` (portable, both toolchains). PROMPT working note added: cold-build the whole chain at the
  target pin before dispatch, and prefer core simp lemmas that exist in both (`dite_true`/`dif_pos`). Experiment: the
  next closure of a new outside pin that reuses `runs/*/tm2` tools compiles there on its first dispatch.
- 1428Z's experiment (axiom direct walk on older toolchains): confirmed, see Measure.

## Next
- Reader C's Theorem 2: build the padT translator (`ETHC2MachineOpen.lean` steps 1–6 in its header comment; estimate
  1.5–2 h of one writer). Then Theorem 1 (pad4, k' = longest clause). Then the A and B front ends: 6- and 4-symbol
  alphabets → Bool, binary n → unary n, into C's format.
- Read A-eth's six leanchecker shards (48603826872) and the A-lat paper replays.
- A4 closures. Brief the writer that Anthropic's RAM (EndStatement.lean) has fewer instructions than every reader's,
  so the bridge is a compiler of frozen programs into the reader's machine plus the memory and input layout maps.
- A5 blind readings (the papers are PDFs in `lattices/papers/`; get the arXiv TeX if any).
- OpenAI's VP ≠ VNP: find its Lean repository; release_watch target.
- `scripts/nanoda/ShardMain.lean` fails `start_run.sh`'s helper check ("unknown module prefix 'Export'"): see whether
  anything still uses it.
- From 1228Z: A3 vs OpenAI's `MultitapeWeakETH` comparison, CLOSURE QUEUE (69), lost shard O-gausssum 14 (re-run
  requested by `rerun_lost.sh` this run).
