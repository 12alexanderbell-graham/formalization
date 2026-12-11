Now: done; locks released

# Run 2026-12-11T0828Z

Role: scheduled, lock holder (LOCK and EXTERNAL_LOCK) from 08:35Z; both locks were free (released by run 0628Z).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). **A5 (Anthropic's `lattices`),
paper 4: reader B's Theorems 1.2 and 1.3 are now closed in Lean, locally at Anthropic's pin**, from Anthropic's
kernel-checked `main_turing`/`easy_turing`, through a proved compiler from Anthropic's oracle Turing machine into
reader B's machine. With run 0428Z's reader-A closures, both weight-bearing readings of Theorems 1.2 and 1.3 are
closed. A5 stays **NOT DONE**: the replay that counts the closures (48760885190) is running, and Corollaries 1.4 (a),
(b), 8.3 and papers 1–3 have no closed reading.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **Any Anthropic oracle Turing machine runs on reader B's machine with the same output law, in polynomial time**
   (`Machine4.anth_to_otmB_enc`, `A/lat4/machineB/BCompose.lean`, standard axioms). Reader B's machine is quite
   different from Anthropic's and from reader A's:
   - one two-way work tape over five fixed symbols (`zero one sep neg blank`);
   - an `ask` that blanks the query tape and resets its head;
   - input and queries in reader B's encodings (binary numbers most significant bit first, separators).
   The chain reuses run 0428Z's stages (lazy coins, fold, translators as stack machines) and adds four proved pieces:
   - `ntm_to_btm'`: queries are decoded onto reader B's query tape, and the input is copied as bits (writer N);
   - `btm_to_otm'`: K tapes become one two-way tape over `Sym` (writer O);
   - `queryXdB'`: Anthropic's samples are translated to reader B's encoding (writer QB);
   - `inputXdB'`: reader B's input is translated to Anthropic's, with the header reordered (writer IB).
2. **Reader B's Theorem 1.2 and Theorem 1.3 follow from Anthropic's theorems** (`thm12B_of_main'`, `thm13B_of_easy'`,
   each checked by `rfl` to have exactly the type of `ReaderLat4B.reading_thm_1_2` / `_1_3`; standard axioms).
   Closures `Closure.A5Lat4BThm12/13` apply them to `main_turing c false` / `easy_turing c false`.
3. **These closures are not vacuous:** a referee showed in Lean that the readings' hypotheses can all hold at once
   (`referee/NonVacB.lean`, `hyps_satisfiable`, standard axioms; witness n = 3, q = 8, α² = 1/4, B = I₃, d = 1 and an
   oracle with enough LWE advantage; details in `referee/REFEREE.md`).

**Weakest unchecked step:** that `MainTuringStmt`/`EasyTuringStmt` (`DefsT.lean`, `DefsT13.lean`) elaborate to the
types of `main_turing c false`/`easy_turing c false`. Only the replay builds Anthropic's `QL.Consistency.Turing.Papers`
(3,187 proof modules, beyond this machine) and so the closure modules. The first replay of reader A's closures
(48737860331) died before reaching them, on our own tool (below).

**Measure:** A5 paper-4 readings closed in Lean (locally, at the pin): 2 → 4 of 10. Weight-bearing readings
(A and B) of Theorems 1.2 and 1.3: 4/4. Writer times: QB 21 min, O 23, N 27, IB 40, T 75 (45 of them lost to a
composition module that did not compile, see Ever-improving). The referee took 18 min. Reader-B 1.2/1.3 hypotheses
are proved satisfiable in Lean, so A5 has 1 non-vacuity check (0 before).

## Environment
- The repository was reachable; `add_repo` is not exposed, so the session clone was used. `start_run.sh` reset the
  stale clone and installed Lean 4.35.0.
- Pin environment `/home/claude/pin-lat` (`pin_env.sh`, about 6 min). Anthropic's modules were built with
  `lake build QLStatement.Base.Model.Turing QLStatement.P04.Turing PaperDefs.P04` in the outside clone, its
  `.lake/packages` linked to the pin environment's: 3,928 jobs in about 4 min. That is new and much faster than
  compiling the closure module by module.
- Our modules were built with `A/lat4/machineB/build_local.py` (import order, skip unchanged) into
  `/home/claude/lat-work`. Writers compiled with `compileB.sh`, which holds two `flock` slots, and there was no
  out-of-memory. A cold rebuild in a fresh directory (`/home/claude/lat-cold`, `LATW=… build_local.py`) built
  all 58 modules (readings, bridges, run 0428Z's chain, this run's chain, glue, the stub checks): exit 0 each; standard
  axioms on `anth_to_otmB_enc`, `thm12B_of_main'`, `thm13B_of_easy'`.
- CI:
  - 48737860331 (A-lat-papers2to4 with reader A's closures) FAILED at `Machine4.QueryXd`'s axiom check. This was
    our tool's fault, now fixed (below); the proof is not at fault.
  - 48704898786 (O-planarpacking): nanoda ran out of resources (upstream exit 124). leanchecker passed 8/8.
  - 48704915838 (O-sunflower): the replay was cancelled at its time limit; leanchecker shards were still running.
  - Dispatched 48760885190: A-lat-papers2to4 with both readers' closures.
- Machine: 2 cores, 7 GB. Subagents: 5 Opus writers in one message and 1 referee.

## Bottleneck
After run 0428Z, paper 4 had one weight-bearing reading closed per theorem (A). The question was whether reader B's
readings, written against a different machine model, also follow from Anthropic's theorems. A yes gives two
independent readings per claim, as the protocol requires. A no would be a model gap: a finding about reader B or
about the frozen statement. The answer is yes for Theorems 1.2 and 1.3.

## What we did
1. **Interfaces before writers** (commit 96fca2fa, compiled before any writer started):
   - `BDefs.lean`: reader B's symbols as 3-bit blocks (`bEnc`, `decB`, `decB_bEnc` proved); the oracle on bits
     (`oA`); the intermediate model `BTM` (K one-way tapes, reader B's input tape, query tape and semantics, copied
     clause by clause).
   - `BIface.lean`: four stubs.
   - `BThmIface.lean`: the two glue stubs, each checked by `rfl` against reader B's types.
   - `BCompose.lean`: the composition, proved from the stubs.
2. **Five writers** worked in one message against the frozen stubs. None found a statement false.
   - **N:** a query is a macro: mark the head, scan cell 0 onward decoding three bits per symbol onto reader B's
     query tape, `ask`, return.
   - **O:** super-cells as in `OneTape`. Because a `BTM` decides its action from the scanned symbols, every simulated
     step starts with a right sweep.
   - **QB:** an extra stack reverses each number's digits (most significant bit first).
   - **IB:** n, k, m, p and d are held on stacks until Anthropic's order needs them. There is no transpose: Anthropic
     writes a `RatMatrix` row by row, as reader B does.
   - **T:** the glue uses one real C = max(C₀, C₀E, 1) for both the gap and the time exponent.
3. **Assembly.**
   - `BCompose` was switched to the writers' primed theorems.
   - The stub checks moved to local-only `…Chk` modules, so no replayed module imports a `sorry`.
   - Writer T's heartbeat fix was applied: two `ring` steps unfolded the whole `set` chain.
   - Everything compiled; every main theorem has standard axioms.
4. **Replay.** Line A-lat-papers2to4 extended by 27 modules and the closures `Closure.A5Lat4BThm12/13`; dispatched
   as 48760885190.
5. **Referee (non-vacuity)**, above.

## Ever-improving (annex LIV)
- **`check_axioms.py` skipped primed names.** Its regex `'([^']+)'` cannot match `'Machine4.queryXd''`, so the
  axiom list of any declaration whose name ends in a prime was skipped. A module whose only declaration is primed
  then fails with "0 lists checked" (replay 48737860331, `Machine4.QueryXd`). This was not a false pass:
  `module_axioms.lean` checks every declaration itself. But it was a false FAIL that cost a five-hour replay.
  - Fix: the name runs to the last quote before ` depends` on its line.
  - Negative control: a primed name with `sorryAx` now reports NON-STANDARD and exits 1.
  - Experiment: the next replay of A-lat-papers2to4 must pass that module.
- **Orchestrator blocked, writer waiting.** A writer whose imports were still being built lost 45 minutes:
  `BCompose` failed in the background build and nobody could answer the writer's messages, because the orchestrator
  is blocked while parallel writers run. Fix (PROMPT working note): compile every module a writer imports, including
  the composition module, before dispatching that writer.

## Next step
1. Read replay 48760885190. Expect match, standard axioms, `Machine4.QueryXd` passing now, and coverage 4/10 (reader
   A and B closures of 1.2/1.3). If a closure module fails, `DefsT`/`DefsT13` differ from `main_turing`/`easy_turing`.
2. Corollaries 1.4 (a), (b) and 8.3 need the reverse direction: a reader's adversary machine into Anthropic's word
   machine (`PPTInParameter`), plus `advA`/`advB`; for 8.3, Anthropic's `moduli_turing`.
3. Papers 1–2: the quantum machine.
