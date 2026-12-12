Now: run ended about 04:45Z; locks released; coverage-only batches 48923661707, 48928233493 still running on CI.

# Run 2026-12-12T0228Z (lock holder)

**THE RESULT:** part 3 (the system on major AI science it did not make), target O: the program's own DONE verdicts
checked claim by claim against CI's Lean coverage gate, and twelve open reading claims closed in Lean (O90's five
principal values, O152's six limit claims, O123's degree-16 quotient).

**What can a scientist now trust without checking it themselves, that they could not before?** That a target-O row
marked DONE has every blind reading claim closed by the Lean gate on CI, or the claim it leaves open refuted in Lean
as a reader error; 10 DONE rows did not meet that and are now NOT DONE, each naming its open claims. And that
OpenAI's frozen triangular-Hilbert maximal estimate implies the paper's joint and scalar principal values (O90 DONE
on CI: 22/23, the 23rd refuted).

**Weakest unchecked step:** the gate can count a reading as closed when the reading's own definitions are degenerate
(O134 reader C: its planarity forces an edgeless graph, so its excluded-minor claim is closed trivially). Nothing
checks readings' definitions for non-vacuity; the per-row adjudication caught this one by hand.

## Environment

Repository reachable; no LOCK at start (0028Z released both); both locks taken at 02:33Z, heartbeat on
EXTERNAL_LOCK. elan installed by `start_run.sh` (Lean 4.35.0); no Checked build restored (not needed: all work was
target-O closures compiled with `compile_closure.sh`, judged by external.yml at OpenAI's pin). Sparse checkout of
openai/math at 3344da59 (docs, challenges) in /home/claude/ext/oai. 2 cores, 7 GB.

## What was done

1. **Records repair first.** STATE line 7 (0028Z's long "Previous update" line) failed `check_headline_mentions.py`
   by proximity to the Phase line, so the next CI push would have gone red; restored the short form (precedent of
   bc325429) and moved its next steps to line 5.
2. **O5 → DONE (statement level)**: coverage-only 48911827776, O-ostmann 7/7, O-ostmann-complete 9/9.
3. **Per-claim adjudication of the 16 OPEN DONE rows** (`adjudication/`, one report per row, four read-only
   subagents with `adjudication/BRIEF.md`; every cited Lean name and scope-document quote checked by grep):

| row | CI (family union) | open claims | verdict now |
|---|---|---|---|
| O5 | 7/7, 9/9 | none | DONE (statement level) |
| O20 | 6/6 (O-mahler coverage-only 48920796130 + O-mahler-eq) | none | DONE confirmed |
| O145 | 35/35 (O-percolation-z3 coverage-only) | none | DONE confirmed |
| O141 | 17/20 | 3 reader C readings refuted in Lean | DONE |
| O161 | 8/9 | reader A refuted in Lean | DONE |
| O106 | 11 Tachikawa claims closed ELSEWHERE | none (O-tachikawa 48921843669 leanchecker 4/4 after a lost shard was re-run) | DONE |
| O90 | 17/23 → **22/23** (this run's closures, 48928192055) | reader C refuted | **DONE** |
| O123 | 20/28 → **21/28** (48923641077) | Cor 1.2, degree-16 abstract (undisclosed) | NOT DONE |
| O152 | 0/22 → **6/22** (this run's closures, 48930249708) | 16 readings needing non-reconstruction (disclosed, scope 229) | NOT DONE: the remaining gap is the disclosed one |
| O101 | 12/13 | combined uniformly convex and smooth renorming (undisclosed) | NOT DONE |
| O127 | 13/17 | rational moment, power cancellation (undisclosed) | NOT DONE |
| O134 | 11/13 | excluded planar minor, needs Robertson–Seymour (undisclosed) | NOT DONE |
| O138 | 9/12 | reader C degenerate but not refuted; cor:consistency unstated | NOT DONE |
| O144 | 21/30 | nine two-union corollaries, need Li's theorem (undisclosed) | NOT DONE |
| O157 | 5/8 | box independence, norm continuity (undisclosed) | NOT DONE |
| O122 | 10/13 | pointwise equivariance (disclosed, scope 236) | NOT DONE: the remaining gap is the disclosed one |
| O137 | 11/16 | Riesz extensions (disclosed, scope 373) | NOT DONE: the remaining gap is the disclosed one |

4. **Closures written this run** (Opus writers; each compiled here with `compile_closure.sh`, standard axioms,
   escape scan clean):
   - O123: `O/hypercone/ClosureDetX.lean` (219 lines): det X divides p (nine 4×4 complementary-minor identities,
     sympy minors checked by `ring`), so reader B's degree-16 quotient exists. CI 48923641077 PASSED, 21/28,
     leanchecker 4/4.
   - O90: `O/trihilbert/ClosurePVDense.lean`, `ClosurePVLimit.lean`, `ClosurePVJoint.lean`, `ClosurePVScalar.lean`
     (967 lines): principal value everywhere on C¹ compactly supported pairs (odd-kernel cancellation, dominated
     convergence); a.e. limit for all L³ pairs by the Banach principle from the frozen maximal bound; L^{3/2} limit
     with the same constant; scalar PV by Hölder. CI 48928192055 PASSED, COVERAGE 22/23, leanchecker 4/4.
   - O152: `O/threestate/LimitCore.lean`, `ClosureLimit.lean` (423 lines): a leaf-extension kernel on reader B's
     recursive observation space, data processing for the TV advantage, so the advantage is non-increasing and
     converges for every admissible λ and every offspring law; transferred to readers A and C through the existing
     advantage equalities. Replay 48930249708 dispatched.
5. **Annex LIV fixes**: `done_audit.py` now reports claims closed ELSEWHERE (O106's 11 were counted open) and
   readings refuted in Lean (`¬ type_of% @Reader.claim` on a family line), and reads coverage-only jobs
   (`--cov-runs`); PROMPT's DONE rule made unambiguous (a disclosed gap is NOT DONE, as O40, O107 and
   EXTERNAL_CONCLUSIONS section 2; it had allowed DONE for disclosed gaps).
6. **Coverage-only re-checks** of every remaining text-only DONE line: batches 48920738350 (20 lines),
   48923661707 (35), 48928233493 (47); and the 14 lines of NOT DONE rows whose replays printed the old text
   COMPLETE (48923996507: candidates for understated verdicts, like O5). Results: see "End" below.

## Measure

DONE rows whose every claim is closed on CI or refuted in Lean: 15 of 83 at 0028Z's audit; this run: O5, O20, O145,
O141, O161, O90, O106 added, 10 rows moved to NOT DONE with named claims. Closures: 6 reading
claims closed on CI (O90 5, O123 1) and 6 for O152 (48930249708 PASSED, 6/22): 12 in all.

## End

O-threestate-tc 48930249708: replay PASSED (match, standard axioms, nanoda, COVERAGE 6/22), leanchecker queued at release.
O-tachikawa 48921843669: leanchecker 4/4 after `rerun-failed-jobs` (shard 1 lost its runner, no log): O106 DONE.
Coverage-only batches: 48920738350 complete, 48923661707 and 48928233493 running; interim family counts in
`audit/done_audit_interim.txt` (not yet a verdict: the next run reruns `done_audit.py --cov-runs` with all of them).
