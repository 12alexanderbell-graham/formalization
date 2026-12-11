# Run 2026-12-11T0428Z

Role: scheduled, lock holder from 04:30Z (both locks free since 1b29c6dc). An auditor (run 2026-12-11T0628Z) worked
on A5 paper 1 bridges alongside; no overlap.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). **A5 (Anthropic's `lattices`),
paper 4: the machine gap is closed in Lean for reader A's Theorems 1.2 and 1.3.** Anthropic's own kernel-checked
theorems for probabilistic oracle Turing machines (`main_turing`, `easy_turing`) now imply blind reader A's readings,
through a proved compiler from Anthropic's machine into reader A's machine and through the bridges of run 0228Z.
This holds locally at Anthropic's pin. A5 stays **NOT DONE** until a replay counts the closures.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **Any Anthropic oracle Turing machine runs on reader A's machine with the same output law, in polynomial time.**
   This is `Machine4.anth_to_potm_enc` (`A/lat4/machine/Compose2.lean`), proved with standard axioms and cold-built
   in a fresh directory. The two machine models differ as follows:
   - **Anthropic's machine:** k + 3 two-way tapes, τ coins drawn up front, and a call that replaces the query tape.
   - **Reader A's machine:** one work tape, a fresh coin per `flip`, and a coin per oracle call. Its input and
     queries use reader A's own encodings.
   The compiler is five proved pieces:
   - `stageA'`: lazy coins and the oracle, with the output law equal;
   - `ztm_to_ntm`: two-way tapes folded onto one-way tapes;
   - `ntm_to_potm`: K tapes onto one tape, quadratic time;
   - `ztm_query'` with `queryXd'`: Anthropic's sample encoding translated to reader A's;
   - `ztm_input'` with `inputXd'`: reader A's input translated to Anthropic's, including the transposed basis.
2. **Reader A's Theorem 1.2 and Theorem 1.3 follow from Anthropic's theorems.**
   - `Machine4.thm12A_of_main'` and `thm13A_of_easy'` prove them from the verbatim statements of `main_turing` and
     `easy_turing`, standard axioms.
   - The closures `Closure.A5Lat4AThm12` and `Closure.A5Lat4AThm13` apply them to Anthropic's proofs. Only the
     replay builds those, because it builds Anthropic's `QL.Consistency.Turing.Papers`.

**Weakest unchecked step:** that `MainTuringStmt` and `EasyTuringStmt` (`DefsT.lean`, `DefsT13.lean`) elaborate to the
types of `main_turing c false` and `easy_turing c false`. They are copied verbatim, in the same namespace and opens.
The replay's build of the two closure modules checks this; it has not run yet. After that: reader B (no machine
closure yet), and Corollaries 1.4 (a), (b) and 8.3, which need the reverse direction (a reader machine into Anthropic's
word machine).

**Measure:** A5 paper-4 readings closed in Lean (locally, at the pin) went from 0 to 2 of 10. The A-lat-papers2to4
replay of the bridges PASSED in full (48703365003: match, standard axioms, nanoda, leanchecker 4/4, coverage 0/10 as
expected). Ten Opus writers each proved their stub with no remaining gap, taking 6–51 minutes each (B1 6, B2 43, A 39,
Q 40, I 28, F 22, G 51, T 23, T13 9). Two hostile Opus referees reviewed the work:
- the first found one defect: my own composition `Compose.lean` used the wrong bound and did not compile. It was
  fixed, then cold-built;
- the second found no defect.

## Environment
- The repository was reachable; `add_repo` is not exposed. The stale shallow local main was reset to origin/main.
  `start_run.sh` installed Lean 4.35.0.
- Pin environment `/home/claude/pin-lat` (`pin_env.sh`). The import closures of `QLStatement.Base.Model.Turing`,
  `QLStatement.P04.Turing` (156 modules) and the bridges were compiled in `/home/claude/lat-work`, in this container
  only. Fresh cold build of the whole Machine4 chain, the stub checks (`StubCheck`, `StubCheck13`) and Theorem 1.3: `/home/claude/lat-verify2`, all OK, standard axioms.
- CI: 48703365003 PASSED in full. 48704898786 (O-planarpacking) and 48704915838 (O-sunflower) were still running
  at 07:30Z.
- Machine: 2 cores, 7 GB. Subagents: 10 Opus writers and 2 Opus referees.

## Bottleneck
The open part of A5 was the machine: the frozen theorems are about Anthropic's machines, and the readings are about
each reader's machine. A yes would mean that the readings carrying weight (A and B) can be closed at all. A no would
mean a model gap, which would be a finding about the readings or about the frozen statements. The answer, for reader
A's 1.2 and 1.3, is yes.

## What we did
1. **Interfaces before writers.** Commit ee7433ea froze the two intermediate models and the stage stubs:
   - `NTM` and `ZTM` (`Model.lean`): reader A's input tape, query tape and semantics clause by clause, with K work
     tapes;
   - `IfaceA`, `IfaceB`.
   I checked the composition of the stubs in Lean before dispatch. Round 2's stubs (`IfaceC`, bf9af325), `Thm12Iface`
   and `Thm13Iface` were committed before their writers started, and each was checked by `rfl` against reader A's
   reading type.
2. **Round 1** (writers B1, B2, A): the fold, the one-tape compiler (a one-hot alphabet reduction, then super-cells of
   3K+1 cells with sweeps) and stage A.
   - Coins: the tape-1 frontier is visited in the order 0, 1, 2, …, so lazy coins equal the up-front coins.
   - Oracle: `Kof` ignores the log, so `law` reduces to `call`.
   - Calls: the visited interval of tape 2 is erased.
3. **Round 2** (writers Q, I, F, G): the translators, written as deterministic stack machines (`Spec`, the model of
   the A3 front ends).
   - F works in linear time and interleaves the matrix rows with b.
   - G works in time 517(N+1)² and builds a clock stack, so it halts on any input. It transposes the basis with
     binary counters.
4. **Glue** (writers T, T13). The constants and the instance are set up as follows:
   - One real C = max(C₀, C₀·E) serves both the gap factor and the time exponent.
   - x : Numbers is built from reader A's numbers, with α = √a2.
   - 𝒪 := testA O mapped to `some`; `Good` comes from `lwe_A`.
   - The referee's lemma `obeysT` shows that `Kof (ocomp O f)` obeys `𝒪.spec`.
   - The yes and no cases go through `lambda1_A` / `ndmin_A`.
   - The time bound uses u = n·log n^k ≥ 2 (respectively n^k).
5. **Layout for the replay.** `module_axioms.lean` requires standard axioms for every declaration of every non-reading
   extra module. So the definitions moved to stub-free modules (`DefsA`, `DefsC`, `DefsT`, `DefsT13`). The stubs and
   the `type_of%` equalities live in `IfaceA`, `IfaceC`, `Thm12Iface`, `Thm13Iface`, `StubCheck` and `StubCheck13`,
   which are local only and not in any replay line. Manifest line A-lat-papers2to4 was extended by 37 Machine4
   modules and the two closures.

## Annex LIV
- **Repeated pattern (from A3/A4 and now A5): machine-model gaps between a frozen statement and a blind reading are
  closed by compilers, and every compiler so far was written from scratch.** Root cause: there was no shared target
  library. Fix started this run: `runs/2026-12-11T0428Z/A/lat4/machine/` is a reusable chain that takes any
  multi-tape oracle TM to reader A's model (`ZTM`/`NTM` → `POTM`), plus `Spec` translators and composition lemmas
  for queries and input. The PROMPT working note records it.
- **Working note (PROMPT):** stubs must live in modules that no replayed module imports, because `module_axioms`
  rejects a closure module whose imported definitions sit next to a `sorry` stub. So put definitions in `Defs*`
  modules, and stubs and `type_of%` checks in `Iface*`/`StubCheck*`.

## Next
- Read the A-lat-papers2to4 replay with the closures: **run 48737860331** (dispatched 07:45Z at 8f6f3955, 8 leanchecker shards; expect COVERAGE 2/10).
  If `Closure.A5Lat4AThm12/13` fails to elaborate, `DefsT`/`DefsT13` do not match `main_turing`/`easy_turing`: fix
  the copy.
- Reader B, Theorems 1.2 and 1.3: the same chain targeting reader B's `OracleTM` over `Sym` with `pOut`. Only the last
  stage (`ntm_to_potm`'s analogue) and the glue are new.
- Corollaries 1.4 (a), (b) and 8.3: the reverse direction (a reader's adversary machine or `PolyTimeComputable` into
  Anthropic's `PPTInParameter` / `FP unary`). Plan it first: look for Anthropic's own Turing→word-machine theorem
  (`Crypto.Complexity.polyTimeStr_iff`, line A-lat-machine, relates Anthropic's machine to Mathlib's TM2).
