# Run 2026-12-04T0828Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). The Cook–Levin link, which runs 0428Z and 0628Z recorded as absent from OpenAI's release and which blocked every "NP-hard" / "implies P = NP" reading of O105 and O155, is closed to the frozen 3SAT statements of both families, from OpenAI's own Cook–Levin proof. This also corrects our records: the link was in the release all along.

**What can a scientist now trust without checking it themselves, that they could not before?**
- OpenAI's release proves Cook–Levin. `BinPackingGames.Foundations.Complexity.CookLevin.Completeness.threeSATReduction` (bin-packing library) says that every language with a polynomial-time TM2 verifier reduces in polynomial time to 3SAT, in a unary formula code. A second copy is in the perfect-completeness library.
- One polynomial-time stack machine (`UnaryClauses`) rewrites that unary code into the framed-binary codes of the frozen statements. Composed with OpenAI's theorem, this gives:
  - `CookLevinFrozen.cookLevin_ugt`: every NP language reduces to `OAI.UniqueGamesTheorem.BinaryLanguage.language`, the 3SAT of the frozen `theorem11`;
  - `CookLevinFrozen.cookLevin_is`: every NP language reduces to satisfiability of the frozen independent-sets formulas, output in the frozen `formulaBits`.
- Reader A's O105 reading `reading_abstract_distinguish_np_hard` (the paper's abstract: for every 0 < δ < 1/3 it is NP-hard to tell three-colourable graphs from graphs with every independent set smaller than δ times the number of vertices) is closed with no named bridge (`IndepSetsNP`). The proof translates reader A's NP into OpenAI's (`PairCode`, `FiniteAlphabet.exists_finite`), then applies Cook–Levin, the frozen `mainTheoremReal`, and run 0228Z's output translator.

- Readers A and B of O155 have their NP inside OpenAI's (`UGamesNP.inNP_A`, `inNP_B`), so Cook–Levin holds in their models down to the frozen Unique Games 3SAT (`cookLevin_A`, `cookLevin_B`).
- All of these compiled at OpenAI's pin against OpenAI's own library, with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). OpenAI's Cook–Levin closure (112 modules, built locally) has no `sorry`. The one exception is `closure_A_reading_abstract_distinguish_np_hard`, which rests on the frozen `mainTheoremReal`'s `sorry`; the replay replaces that `sorry` by OpenAI's proof.

**Weakest unchecked step:** the binding replay of line `O-cooklevin`, which checks match, module axioms, nanoda and leanchecker (external.yml 47313713347, unread at the end of the run). Beyond that, the "implies P = NP" readings of O155 still need the open input/output bridges (`BridgeA_ugc`, …), and reader C's NP needs a pair-code variant with a binary header.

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
6. **`UGamesNP`** (O155): `recode`, `inNP_A`, `inNP_B` (readers A's and B's pair codes are `PairCode` instances), `cookLevin_A`, `cookLevin_B`.
7. **Compiled at OpenAI's pin** (Lean 4.34.1, Mathlib d13f23b, OpenAI's library built locally in the pin project):
   - `UnaryClauses`, `PairCode`, `CookLevinFrozen`, `IndepSetsNP` and `UGamesNP` all compiled;
   - every theorem uses standard axioms only, except the reading closure, which rests on the frozen `sorry` as stated above.
   Two errors came up on the way: Mathlib's cycle notation `c[…]` captured a variable named `c` (renamed to `cl`), and `rw` on beta-unreduced goals failed (replaced by `exact`).
8. **Manifest**: new line `O-cooklevin`. The IS challenge is the compared statement, and OpenAI's Cook–Levin closure and the UG challenge are copied with `@`. It is a separate line, so a failure here cannot change O-indepsets' record. `check_manifest.py` returned OK.
   - The first dispatch, 47308260244, was cancelled because it carried the pre-fix files.
   - It was re-dispatched as 47313713347 at b6147fd6, with `UGamesNP` added.
7. **Replays read**:
   - 47291313895: all seven lines PASSED match, axioms and nanoda, including O-ugames-maxcut, -minuncut and -dfvs, which were still running at 0628Z's end.
     - Leanchecker: four shards lost their runners (O-ugames-ugt 2, O-ugames-maxcut 4, O-ugames-vc 4, O-ugames-dfvs 1; no log, about 50 min in). `rerun_seq.sh` re-ran all four at 10:00Z (attempt 2, running at the end of the run). Every other shard PASSED.
   - 47276800580: O-kmedian-rec shard 2 and O-matchings-entb shard 1 had lost their runners. Both were re-run (`rerun-failed-jobs`, attempt 2) and PASSED (09:26Z, 09:30Z), so the run is complete and green.
   - 47262209222: O-indepsets shard 3 PASSED on its third attempt (08:12Z), so O-indepsets has leanchecker 4/4.

## Measure
- Judgment links closed by statements compiled at the pin (the O-cooklevin replay is pending): 1 reading of O105 (reader A, abstract NP-hardness).
- Cook–Levin in a reader's model, down to the frozen 3SAT: 3 reader models (O105 A; O155 A and B). Left: O105 B and O155 C, which need a binary-header pair code.
- New general tools: 3 (`UnaryClauses`, `PairCode`, `release_search.py`).
- Record errors found and corrected: 1 (three records said "Cook–Levin absent from the release").

## Annex LIV
- **Root cause of the wrong "absent" record:** runs read the libraries of the families under audit and generalized to the release. Fix: `scripts/external/release_search.py`, plus a PROMPT working note saying that a record of absence cites its output. Experiment, to be checked later: the next "absent from the release" claim in a record carries a release_search line.
- **Local builds of OpenAI library modules** go through the pin project (`OAI` symlink plus `[[lean_lib]]`, see the PROMPT note). On this 2-core session, a 112-module closure did not finish in the run. Dispatch the replay early, as was done here.

## Next
- Read external.yml 47313713347 (O-cooklevin).
  - If it PASSED: record O105 reader A's NP-hardness reading as CLOSED, and `cookLevin_ugt`, `cookLevin_is`, `cookLevin_A` and `cookLevin_B` as replayed. Update the O105 and O155 rows.
  - If a module failed: rebuild the pin project (`/home/claude/ext/pin`, see the PROMPT note; the OpenAI build takes over an hour on two cores) and fix it.
- Read the attempt-2 leanchecker shards of 47291313895 (UG 2, Max-Cut 4, VC 4, DFVS 1). Message Alexander (L.2) when the UG line has leanchecker 4/4, together with the Cook–Levin correction.
- O105 reader B's `reading_abstract_distinguish` (pair code `encNat |x| ++ x ++ w`: a `PairCode` variant with a binary length header, then as `IndepSetsNP` with `OutB`).
- O155 "implies P = NP" readings: reader A's `InNP` is `encBoolPair` = `PairCode` with `e b = [true, b]`, `mk = [false]`. Then `cookLevin_ugt` plus the open input/output translators (`BridgeA_ugc`, …).

## End
- Locks released at 10:16Z.
- No message to Alexander this run. Nothing new is verified by the binding replay yet (L.2); the next run messages him with the O-cooklevin result, the UG leanchecker 4/4 and the Cook–Levin correction.
