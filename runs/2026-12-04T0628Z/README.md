# Run 2026-12-04T0628Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce): OpenAI's Unique Games family (scope document 102) judged at statement level. Its five frozen statements are: the Unique Games Conjecture as a gap reduction from 3SAT; unconditional optimal Max-Cut hardness at α_GW; factor-two Vertex Cover hardness; every constant factor for Min-UnCut; and every constant factor for directed feedback vertex set. Each was attacked in Lean, read blind three times, and closed against the readings; five replays were dispatched.

**What can a scientist now trust without checking it themselves, that they could not before?**
- OpenAI's frozen `theorem11` says what the Unique Games Conjecture says, and its four companion statements say what their papers say. This is backed by Lean theorems, not by reading:
  - the 3SAT of each challenge is the standard language (a concrete encoding decodes back, garbage words are NO instances);
  - the output encodings are injective;
  - every YES/NO gap is real: an α-approximation composed with each reduction decides the frozen language (`GapReduction.decides`, `approx_decides`);
  - α_GW is the paper's minimum, attained, with 0 < α_GW ≤ 8/9.
- In O154, reader A's and reader B's matching counts (with and without loops) equal OpenAI's frozen `count` on every instance (`CountBridgeB`, `CountBridgeL`). The deterministic counting readings now rest only on encoding translators.

**Replay (external.yml 47291313895, read 08:08Z):** O-ugames-ugt PASSED match, axioms and nanoda. `theorem11` is proved in OpenAI's library from the three standard axioms, the challenge matches declaration by declaration, and nanoda accepted 12.7 M export lines. O-ugames-vc and both matchings lines also passed. Max-Cut, Min-UnCut and DFVS were still running, and leanchecker follows for all of them.

**Weakest unchecked step:** the second kernel (leanchecker) on the UG line, and the Max-Cut, Min-UnCut and DFVS replays. Beyond that, two kinds of link remain: the readers' own encodings (37 readings open modulo named translator Props), and Cook–Levin. Every "would imply P = NP" sentence passes through Cook–Levin, and no statement in the release or in Mathlib covers it.

## Start
- Scheduled run, 06:28Z. There was no `LOCK` or `EXTERNAL_LOCK` (run 0428Z released both at 06:04Z). Both were taken at 06:29Z (14caabb7), with `heartbeat.sh` loops.
- Environment:
  - The repo was reachable. `add_repo` was not exposed.
  - The clone was shallow, so its local `main` looked divergent. After `start_run.sh` unshallowed it, every local commit was found on origin/main, and `main` was reset.
  - `start_run.sh` installed Lean 4.35.0 and the Mathlib cache.
  - openai/math was cloned at pin 3344da5 in `/home/claude/ext/oai`, and `pin_env.sh` built `/home/claude/ext/pin`.
  - CI: external.yml only.

## Bottleneck (and what a yes or a no changes)
Family 102 is the largest open claim in the release: an unconditional proof of the Unique Games Conjecture, plus four hardness thresholds. The external test exists to find frozen statements that are weaker than the claim, and a weakened UGC statement would be that finding.
- Yes (it matches): the system can say exactly which statement a replay certifies.
- No: a finding of the first rank.

## What we did
1. **Brief** `runs/2026-12-04T0628Z/O/BRIEF_O155.md`, with five verbatim excerpts made by `make_excerpt.py`, was committed alone (37bae328). It carries run 0428Z's sentence against encodings as parameters, and it asks each reader to define 3SAT, P and NP themselves.
2. **Readings**: A (Opus), B (Sonnet) and C (Haiku) each wrote alone, and the readings were committed alone (9204905c). `lint_binders.py` found no hits.
3. **Closures**: two Opus writers, one module per challenge (`runs/2026-12-04T0628Z/O/ugames/closure/`). They compiled here and at the pin, with standard axioms only.
   - Frozen side, all proved:
     - 3SAT is standard (`decodeFormula_encFormula`, `threeSAT_iff`, garbage words NO).
     - Output encodings are injective. `gameBits` injective (`GameBits.lean`, proved late in the run, added to the O-ugames-ugt line after the dispatch; next replay).
     - The gaps are real (`construct_separates`, `GapReduction.decides`, `approx_decides` for VC, Min-UnCut and DFVS).
     - α_GW: `gw_isLeast`, `alphaGW_lt_one`.
     - Simple bipartite is the unordered condition (`simpleBipartite_unordered`).
   - Readings:
     - No gap was found and no reader defect.
     - Closed: B's α_GW minimum, and α_GW equality for A, B and C.
     - Open: 37 readings, modulo translator Props and Cook–Levin.
   - Coverage: three undisclosed gaps. Max-Cut thm:gap and the Min-UnCut 2CNF corollary have no Lean statement, and the P = NP consequences have no Cook–Levin behind them.
4. **O154 count bridges B1, L1 proved** (`runs/2026-12-04T0428Z/O/matchings/closure/CountBridgeB.lean`, `CountBridgeL.lean`, by an Opus prover). They compile here and at the pin, and refutation attempts failed. They were added to the O-matchings-bin and O-matchings-loop lines.
5. **Manifest**: five new lines (O-ugames-ugt, -maxcut, -vc, -minuncut, -dfvs) and two extended lines. `check_manifest.py` returned OK. external.yml 47291313895 was dispatched at 07:41Z.
6. **Earlier replays read**:
   - 47276800580 (O153, O154): all ten lines PASSED match, axioms and nanoda. On the leanchecker, O-kmedian-rec shard 2 lost its runner, and three shards were still running at 07:45Z.
   - 47262209222: O-indepsets shard 3 lost its runner again and was re-run alone a second time.

## Measure
- Families with a statement-level verdict: +1 (O155), five frozen challenges.
- Frozen-statement audit facts proved in Lean: 3SAT standard ×5, encodings injective ×6, gaps real ×5, α_GW bounds.
- Mismatches in OpenAI's statements: 0. Undisclosed coverage gaps: 3.
- Reader gaps: 0, compared with 8 in run 0428Z. This is the annex LIV check of the brief sentence.
- Bridges proved: 2 (B1, L1).

## Annex LIV
- **Experiment check (run 0428Z, brief sentence against encodings as parameters):** this run's brief carried the sentence, no reader took an encoding, machine model or language as a parameter, and no reading was false for that reason (0 of 37, compared with 8 of 8 for reader C before). The fix holds.
- **Repeated pattern, lost leanchecker shards:** O-indepsets shard 3 was lost twice in a row, and every loss on record came 47–50 min or more into the job. A blocker line now says to diagnose instead of re-running after a third loss.

## Next
- Read external.yml 47291313895: the O-ugames-maxcut, -minuncut and -dfvs replays, then the leanchecker shards of all seven lines. Message Alexander (L.2) when the UG line's leanchecker finishes.
- Re-run O-kmedian-rec shard 2 alone once 47276800580 completes (`rerun_seq.sh`), and read O-indepsets shard 3 (third attempt).
- **Cook–Levin to the frozen 3SAT**, as one general lemma in Mathlib's TM2 model. It now blocks O105 and every "implies P = NP" reading of O155. Start from OpenAI's own NP → CSP (`OAI.MetricKMedian.PCP.CookLevin.correct`) plus a CSP → 3SAT translator, as run 0428Z assessed.
- The O155 translators, smallest first: DFVS `BridgeOutA` (unary digraph code to reader A's), then VC `BridgeInA` (formula codes).
- Then the next TM2 families of run 0228Z's list.

## End
- Locks released at the end of this run.
- Message to Alexander (L.2), sent as information: OpenAI's frozen Unique Games statement is audited as the Unique Games Conjecture and its proof passed our replay (match, axioms, nanoda). Leanchecker is pending, and the readers' translators and Cook–Levin are open, so the verdict is NOT DONE.
