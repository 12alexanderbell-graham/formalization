Now: done; locks released. Replay 48907152573 (reader F's Theorem C closure) and O-koebe's leanchecker running.

# Run 2026-12-11T2228Z

Role: scheduled, lock holder from 22:33Z (LOCK and EXTERNAL_LOCK free since c978a502).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). **A5 (Anthropic's `lattices`), paper 3:
Theorem C now has a weight-bearing blind reading, and it follows in Lean from Anthropic's frozen statement**
(`F3.thmC_F : QL.P03.Theorem_C → type_of% @ReaderLat3F.reading_thm_C`, standard axioms, local at the pin). And the
first half of the quantum machine, the link that keeps about 20 of A5's 32 readings open, is proved: **every frozen
template over reader A's gates, compiled to one reader-A circuit, has exactly the frozen oracle's outcome law**
(`QA.compile_prob`, standard axioms, local).

**What can a scientist now trust without checking it themselves, that they could not before?** That Theorem C of
Anthropic's paper 3 (a classical polynomial-time algorithm recovers the LWE secret from truncated samples and an SIVP
solution, except with probability ε + 2^(−N/8)), as a blind reader wrote it from the paper alone with its own machine
model and input encoding, is implied by the statement Anthropic froze and proved. Four earlier readings of this claim
had failed (A and B: compressed encoding, a Translation error; C: defective; D: undefined machine); reader F's was
judged weight-bearing by a source-only referee before its closure was attempted.

**Weakest unchecked step:** the second kernel. The closure (`Closure.A5Lat3FThmC.closure_F_thm_C := F3.thmC_F
QL.P03.theorem_C`) is built locally at the pin against Anthropic's own proof (`QL.Papers.P03Ranks`, 6,342 jobs) with
standard axioms; the replay that re-checks it with nanoda and leanchecker is in the Status section. Theorem C now has two weight-bearing readings (F, G), and they differ on one point the paper leaves open: reader G
gives the algorithm only the `b_i` as numbers, not the digit count, which its referee says is the stronger and
literal claim (Def. 3.1(a)); the frozen statement hands the decoder the digit count, so reader G's reading may not
follow from it. That is the next question.

## What we did

### 1. A5 paper 3 Theorem C: reader F, referee, closure

- **Reader F** (Opus, blind, brief `A/lat3/readerF/BRIEF.md` = reader E's brief with letter and paths changed,
  committed first, 7ae0261d; reading committed alone, 37e24315). Its model: Mathlib `TM2` machines with finite
  alphabets on **every** stack (stricter than `FinTM2`), a stack of uniform coins, time polynomial in the length of a
  self-delimiting binary word on every input and every coin string; the word writes `q, k, N`, each `a_i` as residues,
  **each truncated `b_i` as exactly `t` digits**, then the `z_j`; probability over an arbitrary space carrying
  `(A, e, Z)` with the law fixed on rectangles and conditional independence of `Z` and `e` given `A`. No `opaque`, no
  `axiom`. Reader E's stop by the safety classifier (run 1828Z) did not recur.
- **Referee** (source only, `A/lat3/readerF/REFEREE.md`): **weight-bearing**; two Underspecified points, neither makes
  the reading stronger than the paper (the header `q, k, N`; trailing zero digits of a `b_i` count in reader F's length
  and not in a rational's bit length).
- **Closure** (`A/lat3/F3/`, brief and stubs committed before the writers, a4b2e5e1): R1 `fp_readerF` (parser of
  reader F's word in Anthropic's `Poly`, then the frozen `secret`; 470 lines; no length hypothesis needed, unlike reader
  A's), R2 `machineF` (any polynomial-time Mathlib `TM2` function on reader F's machine: alphabets restricted to the
  finitely many symbols the program can push, a coin stack never read, step-by-step simulation; 361 lines) and
  `outputs_unique`, R3 `contGauss_eq`, `hyps_B`, `sivp_B` (reader F's space in reader B's form so that run 1028Z's
  `failC_B`, `condSIVP_B` apply; 117 lines), R4 `thmC_F` (160 lines, after run 1828Z's `thmC_A`: constant `max |C| 1`,
  `failFrac ≤ 1[F w ≠ out]`, measurable fibres of the word, the frozen `Z` as the conditional law of `Z` given `A`).
  Writers 3–56 min in parallel. `Closure.A5Lat3FThmC.closure_F_thm_C := F3.thmC_F QL.P03.theorem_C` added to the
  A-lat-papers2to4 line with its modules (Readings.Lat3F, F3.*, the C3 modules it uses).

- **Reader G** (Sonnet, blind, same brief with letter changed, committed first; reading committed alone): a second
  reading from another model. It encodes each truncated `b_i` as a **rational in lowest terms**, the paper's own
  bit-length convention for rationals (p. 12), so the number `d` of digits is **not in its input** when the `b_i` end in
  zeros. The frozen `secret` is promised correct only with `p = d` digits and may depend on `p`, so a black-box closure
  would have to guess `d` (the largest denominator exponent is `d` except with probability about `2^(-N)`, and the
  bound `ε + 2^(-N/8)` leaves no room for it). Not attempted in Lean this run; blocker line in EXTERNAL_BLOCKERS. This
  is the Underspecified point reader F's referee named (trailing zeros), now with a reading that takes the other side:
  whether "truncated to at least log(CN/α) binary digits" puts `d` in the input is a question the paper's text leaves
  open. Its source-only referee (`readerG/REFEREE.md`): the paper gives only the `b_i` as numbers (Def. 3.1(a), p. 19:
  "this truncation is omitted from the notation"), the stronger reading; its verdict "defective" rested on a claim that
  the reading does not elaborate, which is false at the pin (checked by compiling; note appended to the referee file).
  So reader G is weight-bearing too.

### 2. A5 quantum machine, first half: the template compiler (reader A, papers 2–3)

The frozen quantum claims speak of programs that write templates (gates, coherent calls of `C°`/`(C°)ᴴ` on chosen
qubits and a register, tests of a register for `|0⟩`, controlled exchanges of registers) and get their measured outcome
from an oracle (`PolyOracleProgram.Coherent`); reader A's machine writes its own circuits and runs them. `A/lat3/Q/`:
interface `Iface.lean` (layout: template qubits, one block of `a+o+h` qubits per register, `h` ancillas; `emb`, the
template state as a reader state; `compile`; `toFrozen D`, reader A's circuit as a frozen circuit), stubs and brief
committed before the writers (5180c39f). Five Opus writers in parallel, 6–23 min, 2,825 lines:
- `Perm` (NOT, CNOT, Toffoli, SWAP, Fredkin as permutations of basis strings), `swap_step`;
- `zero_step` (NOT layer, Toffoli ladder into ancillas, CNOT, uncompute);
- `unitary_eq` (`unitaryOf D` = frozen `circuitOperator (toFrozen D).gates`), `unitary_input` (a well-formed `D` never
  changes its input qubits), `gate_step`;
- `call_step` (exchange the call's qubits into the register's block, call, exchange back; equals the frozen call
  matrix; needs `WellFormed D` only through `unitary_input`);
- frame lemmas and **`compile_prob`**: `outProb (some D) (compile …) 0 y = T.prob (toFrozen D) y` for every
  well-formed `D` and every template well formed for it.
All statements were checked by hand before dispatch; none was found false; all compile with standard axioms
(`qa_build.py`). Not yet in a replay (no reading is closed by it alone).

What is left of the quantum machine: (i) simulate the frozen classical program (`Bounded (Adjoin (Adjoin Empty))`,
Anthropic's word machine) on reader A's stack machine, issuing `run` on `compile T` for each template and feeding the
outcome back (the law of the interaction, Anthropic's `Runs` semantics against reader A's `reach`); (ii) time and call
accounting (reader A's `runCost` charges `D.size + 1` per call; the frozen bounds count template size and calls);
(iii) the same for reader B's Turing machine (the compiler's statement is reader-A specific; the method carries over);
(iv) measurement semantics of `toFrozen` (distinguisher probabilities) for Theorems A and B.

### 3. Records and replays

- Auditor 2028Z's O-koebe manifest line applied and dispatched: **replay 48889774313 PASSED, COVERAGE 9/9 COMPLETE**
  (match, standard axioms, nanoda); O100 row → **DONE (statement level)**; leanchecker shards running at release.
- Replay 48860309566 (A-lat-papers2to4, coverage 9/31): leanchecker shards 2 and 4 PASSED, shards 1 and 3 lost their
  runners (no log, ~52 min, the known pattern); superseded by the new dispatch, which re-runs every shard.

## Measure

A5 readings closed in Lean against Anthropic's statements: 9 of 31 → **10 of 32** (reader F added and closed; local,
replay pending). Theorem C: weight-bearing readings 0 → 2 (F closed; G open). Quantum machine: 0 → 1 of its two halves (the quantum half;
the classical interaction half remains). Writers: 5 (template compiler, 6–23 min) + 4 (Theorem C, 3–56 min) + reader F
(6 min) + referee (3 min), in two parallel rounds; then reader G (Sonnet, 4 min) and its referee (8 min).

## Annex LIV

- **Parallel writers compile against a fixed snapshot** (`A/lat3/Q/qcheck.sh`, `A/lat3/F3/qcheck.sh`, after auditor
  2028Z's `kcheck.sh`): one file against read-only stub oleans, two `flock` slots. No writer's build broke on another's
  half-written file in either round (the earlier pattern, run 0828Z, lost 45 minutes).
- **A background build a writer waits for must build every outside module the import chain needs, checked by a
  dry compile of the stub chain before dispatch**: R4 waited 16 minutes on `C3.FPStr`, whose chain
  (`Rev4.Tau` → `Closure.Bridge4Defs`) needs `PaperDefs.P04`, which the background `lake build` targets did not
  include. PROMPT working note added.

## Environment

- Repository reachable; `add_repo` not exposed, so the session clone was used; `start_run.sh` ran (Lean 4.35.0).
- Pin env `/home/claude/pin-lat` (Mathlib d13f23b, Lean 4.34.1), Anthropic's `lattices` at 6bb031d in
  `/home/claude/zeta` (`.lake/packages` → the pin env's); built: `PaperDefs` (3,424 jobs), `QL.Consistency.Turing.Basic`,
  `.Papers` (5,976), the `QL.Close.*`/`QL.Data.*` modules of the parser (4,599), `QL.Papers.P03Ranks`.
- Machine: 2 cores, 7 GB.

## Status at release

- Released both locks at about 01:10Z. Running: replay **48907152573** (A-lat-papers2to4 with reader F's closure;
  expected COVERAGE 10/32; then leanchecker shards), O-koebe leanchecker shards of **48889774313**.
- `Closure.A5Lat3FThmC` compiled locally against Anthropic's `QL.Papers.P03Ranks`: standard axioms.
- Reader G's closure not attempted (see blocker line); next run: STATE.md, exact next step.
