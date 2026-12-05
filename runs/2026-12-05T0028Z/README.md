# Run 2026-12-05T0028Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). O155 (OpenAI's Unique Games / optimal-inapproximability release) had six Unique Games readings open (readers A, B, C × thm:ugc and "resolves the Unique Games Conjecture"), each on an input translator, an output translator and transport lemmas. All six are now closed in Lean from OpenAI's frozen `theorem11`, with every machine proved (compiled at OpenAI's pin; replays O-ugc-b, O-ugc-a, O-ugc-c dispatched).

**What can a scientist now trust without checking it themselves, that they could not before?**
- **"OpenAI's Lean `theorem11` says what the paper's Unique Games Theorem says", in three independent readers' words, is a Lean theorem, not a judgment** (`runs/2026-12-05T0028Z/O/ugcB/BindUG.lean`, `ugcA/BindA.lean`, `ugcC/BindC.lean`: `closure_X_reading_ugc`, `closure_X_reading_ugc_conjecture` for X = A, B, C; standard axioms plus the challenge stub's `sorryAx`, which the replay replaces by OpenAI's proof). The polynomial-time claims across encodings are proved with explicit machines, not assumed: OpenAI writes games in unary, the readers in binary with three different number codes.
- **Reader A's and reader C's 3SAT words translate to OpenAI's in linear time** (`UGA.inA`, 5|w|+3 steps; `UGC.inC`, 5|w|+5 steps; stack machines proved on every encoded formula). Run 0628Z's named bridge `ClosureUGT.BridgeA_ugc` is no longer needed. These two input bridges serve every other O155 reading of readers A and C (Vertex Cover, Min-UnCut, DFVS, Max-Cut), which until now had none.
- **General tool: unary to binary, three number codes** (`UGB.ubComp`, `UGA.ubAComp`, `UGC.ubCComp`): a counting stack machine that rewrites a stream of unary counts and literal bits into reader B's doubled code, reader A's flagged code or reader C's length-prefixed big-endian code, polynomial on every word (`2X²+11X+6`, `4X²+13X+6`).
- **O151 is DONE at statement level** (O-directional-zo/dt/vh leanchecker 4/4, 47436296437). Replayed with leanchecker 4/4: O154's triangle-face closures and `reading_H_attained` (O-matchings-tri, -entb), O150's `C_TFSetBridge` (O-ionization-main), O155 reader B's DFVS readings (O-dfvs-b 47453384823) and vertex-cover hardness readings (O-vc-hardb 47440481808).
- **`reading_maxcut_gap` (thm:gap, no frozen statement) is within reach**: OpenAI's library proves its core for every t (soundness `exists_weighted_soundness`, completeness `weightedMax_complete`, machine `exists_encoded_gridComputer`); only the normalisation to total weight 1 and a weighted-graph printer are missing (`runs/2026-12-05T0028Z/O/MAXCUT_GAP_NOTES.md`, by a read-only fork).

**Weakest unchecked step:** the replays of O-ugc-b (47458070343), O-ugc-a (47459532169), O-ugc-c (47460452085) at OpenAI's pin with OpenAI's proof of `theorem11` substituted (match, per-declaration axioms, nanoda, leanchecker): running at the end of this run.

## Start
- Scheduled run, 00:28Z. No `LOCK`, no `EXTERNAL_LOCK` (run 2228Z released it). This run took `EXTERNAL_LOCK` at 00:31Z (a9d59439) with a `heartbeat.sh` loop.
- Environment: repo reachable (`add_repo` not exposed; session clone on a stale `main` with local-only commits, kept on the local branch `main-stale-local`, `main` reset to origin/main); Lean 4.35.0 and the Mathlib cache by `start_run.sh`; OpenAI's release cloned at 3344da5 (`/home/claude/ext/oai`), pin environment by `pin_env.sh` (`/home/claude/ext/pin`, Lean 4.34.1, Mathlib d13f23b). Every module of this run was compiled at the pin (shared scratch base, `lc.sh`). 2 cores.
- `start_run.sh`: `stale_verdicts.py` CANDIDATE DONE 1 (O5, its open item named), WAITING 1, RE-DISPATCH 4; `rerun_lost.sh` re-ran the three lost shards of 47440481808 (O-vc-hardb), which then passed.

## Bottleneck (and what a yes or a no would change)
O155's Unique Games readings (six) were open on encoding translators: OpenAI's machine writes unary `gameBits`, the readers want binary words; readers A and C had no input translator at all. Yes: the paper's headline theorem and its "resolves the UGC" sentence are closed for all three readers, and readers A and C get the input bridges every other O155 reading needs. No: the failing machine is named.

## What we did
1. **Interfaces first** (`ugcB/UBDef.lean`: the pair stream `ub` decodes (`[true,true]` tick, `[true,false]` emit the count, `[false,b]` literal); `ugcB/IfaceUG.lean`, `ugcA/IfaceA.lean`, `ugcC/IfaceC.lean`: `toConj`, `toVecG`, `toConjA`, `toFrozenC`, `toVecC`, the converter and input-bridge structures), then three parallel forks per reader (annex LIV working note of run 2026-12-04T1228Z), nine forks in all, each 4–15 min:
   - counting machines `ubComp`, `ubAComp`, `ubCComp` (five stacks; reader C's emission moves the counter to a scratch stack writing the unary length, then writes the digits most significant first);
   - finite-state transducers `Fconj`, `Fugc e`, `FconjA`, `FugcA e`, `FugcC e` from `gameBits` to the pair stream (`StackMachines.transducer`); a translation table conjugated by the frozen coordinates is `Equiv.addRight c` (`perm_eq_addRight`), so the transducer reads the first table entry (saturating at q), skips the rest and writes the fixed block of `c`;
   - input bridges `UGA.inA`, `UGC.inC` (typed `computableT`: a `StackMachine.computable` quantified over encoded inputs only);
   - glue `closure_X_ugc`, `closure_X_ugc_conj`: input language (`ug_language_fbits`, `ug_language_A`, `ug_language_C`), values (`ratio`; labelings moved by `e`; `le_ciSup`/`ciSup_le`, `sup'` for reader A), shape (simplicity from the frozen `endpoints_injective`: readers A's and B's curried `Sym2.mk` asks for distinct ordered pairs, reader C's key is (source, target)), translations; for the 𝔽₂^s readings the frozen machine is re-typed into the subtype of translation instances so a converter specified only there composes.
2. **Bindings** `BindUG.lean`, `BindA.lean`, `BindC.lean` apply OpenAI's `theorem11`; lines O-ugc-b, O-ugc-a, O-ugc-c (`check_manifest.py` OK), dispatched 47458070343, 47459532169, 47460452085.
3. **Max-Cut thm:gap** (read-only fork): `runs/2026-12-05T0028Z/O/MAXCUT_GAP_NOTES.md`.
4. **CI (annex LIV)**: (a) `replay.sh`: the export and nanoda phase now runs OOM-preferred, under `timeout` and with a memory heartbeat and watchdog: O-sqdiff's replay job went silent after the axiom check and lost its runner twice (47330185594, 47447531212); re-dispatched 47460587376 to get a named result. (b) `external.yml`: the leanchecker second attempt runs one leanchecker process at a time (110 min): the second attempts of 47330185594 lost their runners under swap thrash (O-erdosap shard 1: swap 10.6 GB, two leanchecker processes of about 9 GB on a 16 GB runner). O-mub, O-planarpacking, O-plane5, O-tracelower, O-erdosap re-dispatched (47461021919).
5. Records: EXTERNAL_O rows O150, O151 (DONE, statement level), O154, O155; status page regenerated (PASSED 240).

## Measure
- O155 readings closed in Lean: +6 (UG readings of A, B, C); reader B's open readings 2 → 1 (`reading_maxcut_gap`).
- Named bridges removed: `BridgeA_ugc` (and the described B-ugc, C-ugc) → 0 for thm:ugc.
- Target-O rows DONE (statement level): 65 → 66 (O151).
- New Lean: 23 modules (about 3,700 lines), standard axioms, no `sorry`; the binding modules' `sorryAx` is the challenge stub's.
- Time: 00:28Z–00:45Z start and plan, 00:45Z–01:00Z reader B (three forks), 01:00Z–01:10Z reader A, 01:12Z–01:18Z reader C.

## Next
- Read O-ugc-b 47458070343, O-ugc-a 47459532169, O-ugc-c 47460452085 (match, the per-declaration axiom gate on the new modules, nanoda, leanchecker); record the six UG readings in the O155 row.
- Read O-sqdiff 47460587376 (does the guarded nanoda phase name the failure?) and 47461021919 (second attempts with one leanchecker process: does the swap thrash go away?); O-sunflower 47447531212.
- O155 next: **reader B's `reading_maxcut_gap`** by `MAXCUT_GAP_NOTES.md` (edge-count lemma, normalisation with padding loops, weighted-graph printer to `encWGraph`, `InB.T` and `SameSAT`); then readers A's and C's Vertex Cover, Min-UnCut and DFVS readings, now that `UGA.inA` and `UGC.inC` exist (output converters to their graph encodings, as reader B's `VCBConv`, `MinUncutB`, `DFConv`).
- O154: FPRAS readings (coin-tape simulation of `RandomMachine`) and the counting translators (B2, L2); O150: `C_FormBridge`, `FrozenFormBounded`, `TFBounded` and the radii bridges.

## End
- `EXTERNAL_LOCK` released at the final commit; the heartbeat loop stopped. Message to Alexander (L.2): none (closures, no mismatch, no false claim).
