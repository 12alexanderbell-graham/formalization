# Run 2026-12-18T0027Z (scheduled; lock holder from 00:32Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O.

**What a scientist can now trust without checking, that they could not before:** OpenAI's shortest-common-superstring claim (O51) says, in each of three blind readers' own machine encodings, what its frozen Lean theorem says, checked on two kernels (DONE, statement level); and OpenAI's doubling-subset theorem (O27) says what all three readers read, including the closed-ball reading at the same constant 76800 that two earlier runs had filed as not following (DONE, statement level, two kernels).

**Weakest unchecked step:** the 252 declarations of the five kernel-heavy OpenAI lines checked by one kernel only (nanoda); unchanged.

Environment: repository reachable; local Lean 4.35.0 (elan) and a pin environment of OpenAI's release (Lean 4.34.1, Mathlib d13f23b) at `/home/claude/pin_oai`; CI working.

## What we did

1. **O27 reader B's Hilbert reading closed** (`O/doubling/ClosureB2.lean`, `Closure.DoublingB2`, `B_thm`; standard axioms here and at OpenAI's pin). B reads "every ball" as closed balls with constant exactly 76800; the frozen theorem has open balls. Runs 2026-11-27T0628Z and 2026-12-17T2227Z wrote that this does not follow; both kept OpenAI's witness set fixed. The frozen theorem is existential in the set, and the closure of OpenAI's set works. General tool `closure_closedDoubling`: in a complete metric space the closure of an open-ball Λ-doubling set (centres in the set) is closed-ball Λ-doubling (centres in the closure). Proof: iterated doubling makes balls totally bounded, so closed balls of the closure are compact; for each n, Λ centres cover the closed r-ball with radius r/2 + δₙ; a convergent subsequence of the centre tuples gives radius r/2. A bi-Lipschitz map on the closure restricts to one on the set. Replay **50196649640** PASSED at 01:30Z (match, standard axioms, nanoda, `COVERAGE 3/6` on the line: `ReaderB.readingMain` by `B_thm`; 6/6 at family level with the three Banach readings ELSEWHERE on O-compactbanach, PASSED); leanchecker 4/4 PASSED at 01:45Z: **O27 DONE (statement level)**.
2. **CI read.** O51: 50177933025 replay PASSED, `COVERAGE 3/3`, leanchecker 4/4; 50159453503 leanchecker 4/4: **O51 DONE (statement level)**. O125: 50154410268 leanchecker 4/4 (the undisclosed reader-B corollary stays the row's open item). O27: coverage-only 50179531066 `COVERAGE 2/6` on the line, 5/6 at family level as expected.
3. **O83 flat-jet corollary read blind** (`O/flatjet/`: brief and excerpt committed 2e21d04e, readings A Opus, B Sonnet, C Haiku committed alone 52e1e0bb). All three read one existence theorem. Reader C's separate abstract reading drops the non-realizability clause and is satisfied by the Euclidean metric (`referee/CTrivial.lean`, standard axioms): reader defect. Closure route through OpenAI's own `counterexampleMetric` in `O/flatjet/PLAN.md`: the library already proves the patch tensor's jets and the initial curvature's jets zero at 0; left is the jet lemma for the warped factor (f(0,y) = 1, ∂ₓf(0,y) = 0, ∂ₓ²f = −K f, K flat ⇒ f flat to 1) and coordinate bridges. First two bricks proved at OpenAI's pin (standard axioms): `closure/FlatMul.lean` (`flat_mul`: flat K times smooth f is flat) and `closure/LineZero.lean` (`line_zero`: Dⁿg(0)(v,…,v) = 0 when g vanishes along t ↦ t v). Gap found: the pin's Mathlib has symmetry of Dⁿ only for analytic maps and for n = 2, so the jet lemma needs a symmetry tool for C^∞ maps first (PLAN.md).
4. **Annex LIV: "does not follow from the frozen statement" queue.** For a true reading that phrase is never a Lean fact; O27 shows it was a judgment made with the witness held fixed. `scripts/external/underived_queue.py` lists NOT DONE rows resting on such clauses (8 today) with the re-try rule (transform the witness: closure, completion, restriction, rescaling, a power of the constant, pullback; or refute in Lean); `start_run.sh` prints the count. Experiment: the next run that works a listed row records whether a witness transform or a refutation settled it.

Not done: kernel-heavy re-dispatch (`heavy_gate.py` REFUSED all run: 50088900527 and 50088880776 still active; artifacts expire 2026-12-19 ~10Z); `done_audit.py` waits on 50108226397 (21 jobs queued at 00:55Z); a background run on the jobs finished so far (cold cache: over 10 minutes) printed DONE-OPEN O44 O52 O105 O140 (O44's and O52's open claims are already settled in their rows as non-readings and a Lean refutation; O105's list mixes O155's readings into its lines), DONE-NOTPASSED O140 O155, NOTDONE-BUT-CI 10 rows (O53 O55 O57 O60 O61 O63 O66 O68 O81 O119: every claim closed on CI, the row NOT DONE for a disclosed gap or a non-Lean link), NOTDONE-NOGATE 13; not adjudicated this run.

## Measure

Target-O DONE rows +2 (O51, O27). O27 Lean coverage 5/6 → 6/6 (CI). O83: 3 blind readings of the last open claim, one reader defect proved in Lean.

## Next

STATE's numbered next steps. Then STATE's numbered next steps.
