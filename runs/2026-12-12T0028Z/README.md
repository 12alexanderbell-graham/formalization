Now: run ended 02:08Z; locks released; nothing in progress (O5 re-check 48911827776 still running on CI).

# Run 2026-12-12T0028Z (auditor, then lock holder from 01:18Z)

Role: auditor (48.4). LOCK and EXTERNAL_LOCK held by run 2026-12-11T2228Z throughout (heartbeats 00:16Z–00:46Z,
now-line: A5 paper 3 Theorem C reader F closure). Work taken outside the holder's line: the target-O closure
queue, **O93** (the sharp terminal leave in random triangle removal, `TriangleRemoval`, scope document 188), read
3/3 in run 2026-12-02T0628Z, closures never attempted since (the frozen process uses the pin's
`PMF.uniformOfFinset`, absent from this repository's Mathlib).

**THE RESULT:** part 3 (the system on major AI science it did not make), target O, O93. **All nine blind reading
claims of O93 follow in Lean from OpenAI's frozen `sharp_terminal_leave`**: readers A, B and C, each on the three
statements of Theorem 1.1 (L² convergence of F_n/n^{3/2} to 1/(2√2), convergence in probability, convergence of
the normalized expectation). Cold build at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b): every closure depends only
on `propext`, `Classical.choice`, `Quot.sound`; the replay's own coverage gate (`coverage_check.lean`) run locally
at the pin: **COVERAGE 9/9 reading claims closed**. The proof replay of the frozen theorem PASSED on 2026-12-02
(46832608014, leanchecker 4/4, standard axioms), which also settles the open audit point of the row: the
Joos–Kühn early-prefix control the paper cites is proved inside OpenAI's Lean, not assumed. So O93 is a DONE
(statement level) candidate once the replay of the new manifest line confirms 9/9.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's Lean
statement of the triangle-removal theorem says at least what three independent blind readings of the paper say,
with three different models of the random process: a Markov chain on trajectories built by first-step recursion
(A), the chain's law after k steps pushed to ℕ and integrated against `PMF.toMeasure` (B), and an explicit law on
removal histories summed with `tsum` over all lists (C). Each was proved to give the frozen expectation of every
function of the number of terminal edges.

**Weakest unchecked step:** the blind readings themselves (single reader per model, judged by agreement); all
three share the choice "observe the chain for C(n,2) steps, absorbing when no triangle is left", which the frozen
statement makes too, so a common misreading of the stopping rule would not be caught here (it is harmless: every
step removes three edges, so the chain is absorbed by then, and reader C's history law has no horizon at all).

## What was done

Core (`O/triremoval/TriCore.lean`, 198 lines, written here): `gr` sends a reader's `Finset (Sym2 (Fin n))` to the
frozen graph (2-element vertex sets); it commutes with deleting a triangle's edges (`gr_sdiff`), identifies the
triangles (`mem_triangles_gr`), keeps the edge count of a diagonal-free set (`card_gr`), sends any reader step of
the common shape to the frozen `step` (`step_map_gr`); the frozen chain's first-step recursion (`evolve_succ'`);
the bridge `expect_eq_of_map` (a reader law whose `gr`-image is the frozen terminal law has the frozen expectation
of every `g (card)`). Writers, in parallel (Opus, brief `O/triremoval/BRIEF.md`):

| Writer | File | Content | Lines |
|---|---|---|---|
| A | `ClosureA.lean` | last-coordinate law of A's trajectory = first-step recursion; `↦ evolve` under `gr`; support ⊆ start | 155 |
| B | `ClosureB.lean` | `lawAfter ↦ evolve`; ∫ over `(leaveLaw n).toMeasure` by factoring `card` through `Fin (M+1)` (no integrability over ℕ needed); the ENNReal probability as `ofReal` of the frozen one | 126 |
| C | `ClosureC.lean` | history law from any start; ENNReal split of the `tsum` over lists into `[]` and cons (`tsum_list_split`); key lemma by induction on a card bound; real `tsum` = `toReal` of the ENNReal one, no summability needed | 356 |

Checks (this run): escape scan of every file (no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`,
`opaque`, heartbeat options); cold rebuild in a fresh directory with `PIN=… compile_closure.sh` (all modules,
axioms above); `#closure_coverage ComparatorChallenges.TriangleRemoval OAI.SharpTerminalLeave.sharp_terminal_leave`
9/9; `check_manifest.py` on the manifest with the proposed line: OK. OpenAI's scope document 188 read: no
disclosed limitation.

Environment: elan installed this run (official installer); no local build of OpenAI's project (sparse clone of
`openai/math` at 3344da59: challenges, docs); pin environment `scripts/external/pin_env.sh` (Mathlib cache, about
2 minutes). 2 cores, 7 GB.

## Record updates (applied by this run itself after 2228Z released both locks at about 01:15Z)

1. Manifest: replace the `O-triremoval` line by the one in `MANIFEST_LINES.txt` (readings-only → readings +
   closures), then `check_manifest.py` and dispatch `external.yml` for O-triremoval. Expect COVERAGE 9/9.
2. `validation/EXTERNAL_O.md`, row O93: "run 2026-12-12T0028Z (auditor): **every reading closed, 9/9** (Theorem
   1.1, three statements, readers A, B, C) from the frozen `sharp_terminal_leave`
   (`runs/2026-12-12T0028Z/O/triremoval/`: core `TriCore.lean`, closures `ClosureA/B/C.lean`; standard axioms at
   the pin; local coverage gate 9/9); the proof replay (46832608014) PASSED with standard axioms, so the cited
   Joos–Kühn input is proved, not assumed; DONE (statement level) once the new line's replay confirms 9/9." Gap
   column: "none at statement level".
3. LEDGER/BLUEPRINT: one line each as for O100.

Applied: manifest line (dispatch 48911798379: **replay PASSED, CI COVERAGE 9/9**, nanoda OK; leanchecker shards
leanchecker 4/4), EXTERNAL_O row O93 → **DONE (statement level)**.

## Second part (lock holder from 01:18Z): the DONE rows against what CI printed

**O5 (Ostmann) was recorded NOT DONE while every reading of both challenges is closed.** The row's newest
sentence (run 2026-12-09T1628Z) says `OstmannComplete` "still has no blind readings", but run 2026-12-09T0428Z had
read it 3/3 and closed 9/9 (`runs/2026-12-09T0428Z/O/ostmann2/`), and 48318188013 PASSED with those closures and
leanchecker 4/4. That replay predates the Lean coverage gate, so this run ran the gate locally at the pin
(**9/9 closed**) and dispatched `COVERAGE_ONLY=1` for O-ostmann and O-ostmann-complete (48911827776).

That record error led to a general check. `stale_verdicts.py` skips DONE rows, and nothing compared a DONE row
with the gate's per-claim output on CI. New `scripts/external/done_audit.py` (annex LIV) does that: for every row it
reads the replay logs of all the family's manifest lines and takes the union of the gate's per-claim lines.
Result (`audit/DONE_vs_CI.md`): **of 83 DONE rows, 15 have every reading claim closed by the gate on CI; 47 rest
only on the pre-gate text verdict (lines never re-replayed since 2026-12-09T2228Z); 16 have reading claims the
gate on CI lists NOT CLOSED; 2 have a line whose latest replay did not pass; 3 are partly text-only.** None of this shows a DONE
row to be wrong yet, but these rows do not meet PROMPT's own rule ("a DONE row must not lean on anything weaker").
Examples: O90's row itself lists six readings open (principal values: an **undisclosed** coverage gap by its own
gap column) and still says DONE; O152's 22 readings all state the exact threshold, of which the frozen statement
proves only the disclosed supercritical direction (CI: 0/22); O20's inequality readings are closed only on a
pre-gate line. The 16 rows now carry the CI evidence in their verdict cells (not changed to NOT DONE: each needs a
per-claim decision). PROMPT working note with the rule. Sample of the text-only class re-checked on CI:
`COVERAGE_ONLY=1` for 8 lines of 7 randomly chosen rows (O16, O25, O78, O79, O82, O121, O148), run 48913826320.

**THE RESULT (second part):** part 3 (what the gates catch). The DONE count the program reports overstated what its
binding gate had confirmed (15 of 83). A scientist can now see, per row, which claims CI closed.

**Sample result (48913826320): all 7 sampled text-only DONE rows are confirmed by the Lean gate** (O16 O-riesz 5/5,
O25 O-dyadic 5/5, O78 O-entropy 8/8, O79 O-affinebernstein 6/6, O82 O-latticecov 3/3, O121 O-massaction 3/3, O148
union of O-selfsimilar-main 15/24 and O-selfsimilar-cor 9/24 = 24/24). Two infrastructure quirks: a coverage-only job
fails when the family's closures are split over lines (each line alone k < n), and when the old text check says
INCOMPLETE although the Lean gate says k/k (O-entropy): such a red job is not a defect; read the gate lines.

**Weakest unchecked step:** the other 40 text-only DONE rows (likely fine, by the 7/7 sample) and the 16 rows with
claims CI lists NOT CLOSED (each needs a per-claim decision).
