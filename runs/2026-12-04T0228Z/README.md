# Run 2026-12-04T0228Z (scheduled; auditor under run 2228Z's locks, then lock holder from 03:20Z)

**THE RESULT:** part 3 (what the gates need to judge outside work they did not make): polynomial-time TM2 machines can now be written as pure step functions and proved in minutes per loop, and every encoding translator of O105 (`IndependentSets`) is proved. All five readings of O105 that have a frozen counterpart are closed in Lean with no named bridge; before this run, none were.

**What can a scientist now trust without checking it themselves, that they could not before?** Two things:
- Three independent blind readings of OpenAI's NP-hardness theorem for independent sets (three formula codes, three graph codes) follow from OpenAI's frozen statement. This is a Lean theorem, not a judgment that "the encodings are polynomially equivalent".
- Any complexity statement phrased with Mathlib's `Turing.TM2ComputableInPolyTime` can be re-encoded with machine-checked translators built from ready-made general pieces. The translators can reverse a code, add a binary or unary count, parse unary lengths and Elias-gamma codes, or reverse each field in place.

**Weakest unchecked step:** two links remain. The NP-hardness corollaries of O105's abstract ("every NP language reduces", readers A and B) need the Cook–Levin theorem: Mathlib does not have it, the paper cites it, and scope document 106 does not mention it. This is a judgment link. The replay with every new module (external.yml 47262209222) had not finished at the time of writing.

## Start
- 02:28Z. `LOCK` and `EXTERNAL_LOCK` were held by run 2026-12-03T2228Z (heartbeat 02:19Z; O150–O152). This run started as an auditor (48.4) and picked O105's translators, the Next of run 0028Z, which is disjoint from the holder's work.
- At 03:16Z the holder released both locks. This run took them at 03:20Z (commit 85702e7) with `heartbeat.sh` loops, and is the external test's long run from then on.
- Env: repo ok. `add_repo` was not exposed. The session clone's local `main` was stale and divergent; it was reset to origin/main. `start_run.sh` installed Lean 4.35.0 and the Mathlib cache. openai/math is at pin 3344da5 in `/home/claude/ext/oai`. `pin_env.sh` built the pin environment (Lean 4.34.1, Mathlib d13f23b) in about 8 minutes. CI: external.yml only.

## Bottleneck (and what a yes or a no changes)
O105 rested on five named translators (`TransA`, `TransB`, `OutB`, `TransC`, `OutC`). None is finite-state: three need a count before an unbounded block, reader B uses unary-length numbers, and reader C uses Elias gamma codes (most significant digit first). Run 0028Z estimated that one raw TM2 machine costs a run.
- Yes: a general way to write and prove polynomial-time machines, with all five translators proved.
- No: the failing step, named.

## What we did
1. **`tm2/StackMachine.lean`: stack machines compile to TM2.** A `StackMachine.Spec` has finite states and stacks over `Bool`. Each step pops at most one symbol and pushes constant lists. It is a pure function on configurations. `StackMachine.computable` turns "the machine stops within `p(|w|)` steps with `f w` on the output stack and the other stacks empty" into `TM2ComputableInPolyTime id id f`.
   - The compilation is one TM2 step per machine step. Each label's statement branches on the popped symbol, and the pushes are constants.
   - Loop lemmas of concrete machines become `simp` on the step function (`sm_step`).
2. **General machines**, all polynomial-time, standard axioms:
   - In `tm2/Machines.lean`:
     - `reverse`.
     - `transducer`: finite-state, with list output per bit and a final output.
     - `countHeader`: pairs `[true,_]` are ticks and `[false,b]` are payload. It prepends OAI's `frame (Nat.bits ticks)` using a binary counter on a stack, with quadratic time.
   - In `tm2/Machines2.lean`:
     - `counterTransducer`: finite-state plus one unary counter, linear time.
     - `unaryHeader`.
   - In `tm2/Machines3.lean`:
     - `blockReverse`: each field is reversed in place.
3. **O105 translators**, all proved, standard axioms, compiled here and at OpenAI's pin:
   - `TransA` = `chFun ∘ reverse ∘ runT δA ∘ reverse`. Reading right to left, a clause's literal count is known at its start, and each literal's sign is held for one pair.
   - `TransB` = `chFun ∘ reverse ∘ runT δR ∘ reverse ∘ runC δL`. The one-counter pass parses `1^k 0 b₁…b_k`, and the right-to-left pass moves the sign in front.
   - `OutB` = `uFun ∘ runT δO`.
   - `TransC` = `chFun ∘ runT δT ∘ brF ∘ runC δG`:
     - The one-counter pass parses gamma codes and drops the two header numbers.
     - Block reversal makes each literal "sign, then digits of v + 1 least significant first".
     - A borrow transducer writes `Nat.bits v` framed. It drops the top digit when the borrow reaches it, which is `decOut_bits` (decrementing `Nat.bits (v+1)` gives `frame (Nat.bits v)`). It also adds the clause headers.
   - `OutC` = `flip ∘ uFun ∘ runT δS ∘ brF ∘ runT δI`. This chains an increment while reading the frame, block reversal, dropping the leading digit, a unary header, and `1^k0 ↦ 0^k1`.
   - Gamma codes are linked to `Nat.bits` through core's `Nat.toDigits_eq_ite` (`toDigits_two`).
4. **Readings closed with no named bridge** (`closure_…_closed`):
   - A's `reading_thm_main`.
   - B's `reading_main`.
   - C's `reading_theorem_gap_reduction`, `reading_consequence_distinguishing_np_hard` and `reading_consequence_c_coloring_np_hard`.
   - Each carries only the frozen `mainTheoremReal`'s `sorry`, which the replay replaces with OpenAI's proof.
5. Manifest line O-indepsets: all modules in dependency order. `check_manifest.py` OK and `scan_escapes` no hits.
   - external.yml 47259432832 (A and B modules) dispatched at 03:28Z.
   - 47262209222 (all modules) dispatched at 03:50Z.
   - 47262127957 was cancelled: it ran at a heartbeat commit with the old line (see annex LIV below).
6. Records applied for run 0028Z too. Its proposals (the O105 row, the O51 status, the PROMPT note) had never been applied.

## Measure
- O105: 0 → 5 of 5 readings with a frozen counterpart closed outright (run 0028Z: 1 outright, 5 modulo translators). Named bridges 6 → 0.
- Cost per translator once the tools existed: `TransB` + `OutB` took about 15 minutes of proof, and `TransC` + `OutC` about 20 minutes, almost all first-compile.
- Blocker O51's general step is FIXED (0028Z). O105's translator blocker is FIXED.

## Annex LIV
- **`scripts/external/dispatch.sh`.** A push of the manifest was rejected because the heartbeat loop had just pushed. `git push -q … | tail -1` hid the failure, and the dispatch ran at the heartbeat commit with the old line. The script pushes, refuses unless the remote manifest equals the local one, then dispatches and prints the run id. PROMPT working note updated. Check later: no dispatch at a stale head.
- **`scripts/external/pending_records.py`, called by `start_run.sh`.** Auditors' "Proposed record updates" sections were never pointed at; run 0028Z's sat unapplied through the holder's end. The script lists any auditor run whose id appears in neither LEDGER nor EXTERNAL_O. Check later: the next auditor's proposals get applied by the next holder.
- **PROMPT working note: TM2 translators as stack machines**, with the recipe and the list of ready-made pieces.

## Next
- Read external.yml 47262209222 (O-indepsets, every module). On PASSED (match, axioms, nanoda, leanchecker), record it in row O105. O105 stays NOT DONE only on the Cook–Levin judgment link. Decide whether that link is a statement gap of OpenAI's (no: the frozen statement is the 3SAT reduction the paper proves) or a coverage note.
- Read external.yml 47257815030 (run 2228Z's O-directional and O-threestate-sup lines) and record them in rows O151 and O152.
- **The other TM2 families are now cheap to close.** 18 challenges of the release use `Turing.TM2Computable…`. Two are examined (O51, O105). The 16 unread, by file size: MetricKMedian (68 lines), BinaryMatching (76), DirectedFeedback (101), KMedianRecovery (107), KMedianThreshold (107), MinUncut (130), SingletonLoopMatching (132), ExactQuantumFactoring (154), VertexCover (154), OptimalMaxCut (156), KMedianRefinedRecovery (167), PerfectCompleteness (185), UniqueGamesTheorem (239), BinPackingGap (378), ContinuumCoulombHardness (556), ChoicelessPolynomialTime (560). Nearly all use `List Bool` codes (`id`, `graphBits`, `pairBits`, `Nat.bits`), which `runs/2026-12-04T0228Z/tm2/` handles. Read them in the normal batches of three.
- O51 (superstring): its readers' input alphabets are not `Bool` (reader A `EncSym`, reader B `Γ'`), and their symbols are ℕ labels while the frozen ones are `List Bool`. Two steps are needed. First, generalize `StackMachine` to a finite input alphabet and a finite output alphabet (a symbol homomorphism `Γ₀ → List Bool` and its inverse as machines). Second, map labels by `encodeNat` and back by `decodeNat`. Symbols of the frozen output that do not occur in the input can be replaced without breaking containment or length.
- Then run 2228Z's list: O152 `BridgeC_reg/poi`, O151 path laws, O150 reader C's measure identifications, O143, O130, O131, O144, and the next unread families (146, 296, 212, 116, 218).

## End
- external.yml 47262209222 (O-indepsets, every module): **PASSED** match, standard axioms, nanoda; every closure module 0 non-standard (TransC 118 declarations, StackMachines3 37). 47259432832 (modules through TransB) PASSED the same. Leanchecker shards of both were queued or running at 04:15Z: the next holder reads them (`gh api .../actions/runs/<id>/jobs`) and records them in row O105.
- external.yml 47257815030 (run 2228Z's lines): every replay job PASSED; its leanchecker shards were running at 03:56Z and are unread.
- Locks released at about 04:17Z, before the 04:28Z run, so that run can take them.
- Message to Alexander (L.2): none. This is a closure and general tools, not a mismatch or a false claim of OpenAI's.
