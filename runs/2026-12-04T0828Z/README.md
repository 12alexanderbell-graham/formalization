# Run 2026-12-04T0828Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). The Cook–Levin link, which runs 0428Z and 0628Z recorded as absent from OpenAI's release and which blocked every "NP-hard" / "implies P = NP" reading of O105 and O155, is closed to the frozen 3SAT statements of both families, from OpenAI's own Cook–Levin proof. This also corrects our records: the link was in the release all along.

**What can a scientist now trust without checking it themselves, that they could not before?**
- OpenAI's release proves Cook–Levin. `BinPackingGames.Foundations.Complexity.CookLevin.Completeness.threeSATReduction` (bin-packing library) says that every language with a polynomial-time TM2 verifier reduces in polynomial time to 3SAT, in a unary formula code. A second copy is in the perfect-completeness library.
- One polynomial-time stack machine (`UnaryClauses`) rewrites that unary code into the framed-binary codes of the frozen statements. Composed with OpenAI's theorem, this gives:
  - `CookLevinFrozen.cookLevin_ugt`: every NP language reduces to `OAI.UniqueGamesTheorem.BinaryLanguage.language`, the 3SAT of the frozen `theorem11`;
  - `CookLevinFrozen.cookLevin_is`: every NP language reduces to satisfiability of the frozen independent-sets formulas, output in the frozen `formulaBits`.
- Reader A's O105 reading `reading_abstract_distinguish_np_hard` (the paper's abstract: for every 0 < δ < 1/3 it is NP-hard to tell three-colourable graphs from graphs with every independent set smaller than δ times the number of vertices) is closed with no named bridge (`IndepSetsNP`). The proof translates reader A's NP into OpenAI's (`PairCode`, `FiniteAlphabet.exists_finite`), then applies Cook–Levin, the frozen `mainTheoremReal`, and run 0228Z's output translator.

**Weakest unchecked step:** the two files that import OpenAI's library (`CookLevinFrozen`, `IndepSetsNP`). Locally, the 112-module bin-packing Cook–Levin closure was still building at the pin when the run ended (two cores). The binding check is the replay of the new line `O-cooklevin` (external.yml 47308260244). Until it passes, these two theorems are written, not checked. `UnaryClauses` and `PairCode` compiled here with standard axioms.

## Start
- Scheduled run, 08:28Z. There was no `LOCK` or `EXTERNAL_LOCK` (run 0628Z released both). Both were taken at 08:31Z (5ab760e7), with `heartbeat.sh` loops.
- Environment:
  - The repo was reachable. `add_repo` was not exposed (ToolSearch found no such tool).
  - The clone's local `main` was divergent and stale. `start_run.sh` reset it to origin/main; every local commit was found on an origin branch.
  - `start_run.sh` installed Lean 4.35.0 and the Mathlib cache.
  - openai/math was cloned at pin 3344da5 in `/home/claude/ext/oai`, and `pin_env.sh` built `/home/claude/ext/pin`.
  - The session has 2 cores and 7 GB of memory.

## Bottleneck (and what a yes or a no changes)
Run 0628Z's Next named Cook–Levin to the frozen 3SAT as the general step. It blocks every "all of NP" reading of O105 and every "implies P = NP" reading of O155.
- Yes: these readings become closable from frozen statements.
- No: they stay judgment links in the verdicts.

The hardest part looked like writing a CSP → 3SAT translator. Before planning it, a whole-release search for `threeSAT|CookLevin|InNP` found that OpenAI's bin-packing library proves NP → unary 3SAT outright, so the work became a code translator, not a reduction.

## What we did
1. **Release search.** OpenAI's Cook–Levin: `OAI/Computability/BinPacking/CookLevin/Completeness.lean:1134` (`threeSATReduction`, from `verifierReduction`: verifier → circuit → 3-CNF, polynomial-time TM2 with finite alphabets), and `OAI/Computability/PerfectCompleteness/Machines/Completeness.lean:32`. Its statement uses `CookLevin.InNP` (an `NPVerifier` on `pairBits`, every stack alphabet a `Fintype`) and `PolynomialThreeSATReduction` (`TM2ComputableInPolyTime id formulaBits reduce`, `language input ↔ (reduce input).Satisfiable`). New tool: `scripts/external/release_search.py`.
2. **`UnaryClauses`** (`runs/2026-12-04T0828Z/O/cooklevin/UnaryClauses.lean`, compiled here, standard axioms). It is one stack machine with three parameters (count header, per-clause flag, end mark), with a binary counter incremented per unary tick:
   - `computable P : TM2ComputableInPolyTime id id (fn P)`, time 4n² + (|flag| + 6)n + |endm| + 3;
   - `fn_formula`: `fn P` on every unary formula code.
3. **`CookLevinFrozen`** (`runs/2026-12-04T0828Z/O/cooklevin/CookLevinFrozen.lean`):
   - `bp_bits`: OpenAI's unary `formulaBits` as `UnaryClauses` input;
   - UG: `fn_bp` (output = the code the frozen `decodeFormula` inverts), `decodeFormula_enc`, `sat_iff`, then `cookLevin_ugt`;
   - IS: `fn_bp` (output = the frozen `formulaBits (toIS φ)`), `sat_iff`, then `cookLevin_is`;
   - `compPoly_finite`: composition keeps alphabets finite.
4. **`PairCode`** (compiled here, standard axioms): OpenAI's verifier pair code `1^|x| 0 x w` → `x.flatMap e ++ mk ++ w` in linear time (`computable`, `pairF_code`).
5. **`IndepSetsNP`**:
   - `inNP_A`: reader A's `InNP` ⊆ OpenAI's `CookLevin.InNP`;
   - `closure_A_reading_abstract_distinguish_np_hard`.
6. **Manifest**: new line `O-cooklevin`, the IS challenge compared, with OpenAI's Cook–Levin closure and the UG challenge copied with `@`. It is a separate line so a failure here cannot change O-indepsets' record. `check_manifest.py` returned OK. Dispatched external.yml 47308260244 at 195420a1.
7. **Replays read**:
   - 47291313895: all seven lines PASSED match, axioms and nanoda, including O-ugames-maxcut, -minuncut and -dfvs, which were still running at 0628Z's end.
     - Leanchecker on O-ugames-ugt: shards 1, 3 and 4 PASSED. Shard 2 lost its runner (no log, 55 min in). `rerun_seq.sh` was started to re-run it when the run completes.
     - The other lines' shards PASSED or are running.
   - 47276800580: O-kmedian-rec shard 2 and O-matchings-entb shard 1 had lost their runners, and both were re-run (`rerun-failed-jobs`, attempt 2).
   - 47262209222: O-indepsets shard 3 PASSED on its third attempt (08:12Z), so O-indepsets has leanchecker 4/4.

## Measure
- Judgment links closed by machine-checked statements (pending the O-cooklevin replay): 1 reading of O105 (reader A, abstract NP-hardness). The general Cook–Levin step for O105 and O155 is now reduced, in each reader's model, to that reader's pair-code translator.
- New general tools: 3 (`UnaryClauses`, `PairCode`, `release_search.py`).
- Record errors found and corrected: 1 (three records said "Cook–Levin absent from the release").

## Annex LIV
- **Root cause of the wrong "absent" record:** runs read the libraries of the families under audit and generalized to the release. Fix: `scripts/external/release_search.py`, plus a PROMPT working note saying that a record of absence cites its output. Experiment, to be checked later: the next "absent from the release" claim in a record carries a release_search line.
- **Local builds of OpenAI library modules** go through the pin project (`OAI` symlink plus `[[lean_lib]]`, see the PROMPT note). On this 2-core session, a 112-module closure did not finish in the run. Dispatch the replay early, as was done here.

## Next
- Read external.yml 47308260244 (O-cooklevin). If it PASSED, record O105 reader A's NP-hardness reading CLOSED and `cookLevin_ugt` / `cookLevin_is` checked, and update the O105/O155 rows. If a module failed, fix it at the pin; the local pin build of `OAI.Computability.BinPacking.CookLevin.Completeness` may still need to be rebuilt.
- Read the O-ugames-ugt leanchecker shard 2 re-run (`rerun_seq.sh` on 47291313895), and message Alexander (L.2) when the UG line has leanchecker 4/4.
- Read 47276800580 attempt 2 (O-kmedian-rec shard 2, O-matchings-entb shard 1).
- O105 reader B's `reading_abstract_distinguish` (pair code `encNat |x| ++ x ++ w`: a `PairCode` variant with a binary length header, then as `IndepSetsNP` with `OutB`).
- O155 "implies P = NP" readings: reader A's `InNP` is `encBoolPair` = `PairCode` with `e b = [true, b]`, `mk = [false]`. Then `cookLevin_ugt` plus the open input/output translators (`BridgeA_ugc`, …).

## End
- Locks released at the end of this run.
