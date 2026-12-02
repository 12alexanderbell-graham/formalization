# Run 2026-12-02T1228Z (external test long run: target O, O106–O110)

**THE RESULT:** part 2 and part 3 (the trust system on AI-produced mathematics it did not make, and what its gates
catch). Five more families of OpenAI's 6 October release, chosen because their headlines are named open problems,
were read blind by three readers (Opus, Sonnet, Haiku) and closed in Lean against the frozen statements: the
Auslander–Reiten and Tachikawa counterexamples (O106), mutually unbiased bases in dimension six (O107), Ryser's
covering conjecture (O108), the hyperinvariant-subspace problem (O109) and the complete Crouzeix conjecture (O110).
**No statement mismatch.** OpenAI's Lean proofs of the Auslander–Reiten, Tachikawa and Ryser counterexamples
passed our independent replay (declaration match, standard axioms, nanoda; Ryser also leanchecker 4/4).

**What can a scientist now trust without checking it themselves, that they could not before?** That the Lean
statements of the Auslander–Reiten counterexample (with persistence under every field extension), the Tachikawa
counterexample and both Ryser constructions say what the papers' Theorems 1.1 say, every blind reading of them
proved to follow (standard axioms, closures compiled inside the replay at OpenAI's pin), and that their proofs
replay in kernels we run; that the hyperinvariant-subspace claim and the matrix Crouzeix inequality with its
sharpness say what the papers say (replays running). And two things the release does not say: the Gyárfás
tree-cover corollaries of the Ryser papers, which OpenAI's index presents under the Lean link but no challenge
states, now follow from the frozen statements by our own Lean proof; and the unchecked part of "N(6) = 3" is now
exactly the sentence "there are no four MUBs in ℂ⁶" (we proved three exist; the release proves at most five).

**Weakest unchecked step:** the excerpt choice and the orchestrator's single reading of which sentences are
headlines (two excerpt defects this run: the "intersecting" definition cut mid-sentence, one Ryser sentence
omitted; all readers completed both the standard way). Second: the closure writer's single judgment that the
frozen irrational-rotation model is the paper's R_θ (O109, rotation part, not closed).

## Start
- 12:28Z. Clone present (`add_repo` not exposed; push works). Local `main` stale and divergent; reset to
  `origin/main` (every local commit on an origin branch). `scripts/start_run.sh`: elan, Lean 4.35.0, Mathlib cache.
  `LOCK` held by run 1028Z (parts 2/5, 2 h old), no `EXTERNAL_LOCK` (run 0828Z released it with target O open):
  this run took the external test (`EXTERNAL_LOCK` b96da39). It did not touch `STATE.md` (`LOCK` held by 1028Z,
  then 1428Z).
- Env: repo ok, local Lean ok, CI working (queues of a few minutes). openai/math cloned at the pin 3344da5.

## Bottleneck
Run 0828Z's Next: replay status, then unread families smallest first. Replay status regenerated (PASSED 118,
RUNNING 9, PARTIAL 6, FAILED 8). Two of the failures (O99, O102 closures) and one blocker (O-koebe) turned out to
be ours (below). Families: the smallest unread challenges (199, 266, 162), then 293 and 325.

## What we did
1. **O106–O108** (brief e7b19ab, readings alone 20c2ae7; excerpts by the new `make_excerpt.py`): closures by Opus
   subagents (closure only), compiled twice locally: AR 32 theorems (Tachikawa 3/3; AR B, C full, A conditional on
   one bridge, "eight simple modules"), MUB 17 (Fourier vanishing, no seven, N(6) ≤ 5 3/3; `three_mub_exist`),
   Ryser 26 (3/3 on everything, tree-cover corollaries by our transfer proof). Index check: CONTENTS 162 claims the
   tree-cover disproof under the Lean link, scope document silent (undisclosed coverage gap, closed by our proof).
2. **O109–O110** (brief 31735de, readings alone d8f7417): hyperinvariant 3/3 on the Corollary, abstract and
   negation (both challenges); Crouzeix matrix inequality and sharpness 3/3, Hilbert polynomial inequality reader B.
   Open: rotation paper (model bridge), Crouzeix Hilbert extensions (reader variants). Reader C's rotation model
   omits cyclicity (reader error, argued).
3. **Replays** (runs 46893174782, 46895945909, 46915430675): O-auslander, O-tachikawa, O-ryserbalanced PASSED match,
   axioms, nanoda (leanchecker pending); O-ryserodd, O-ryserfixed PASSED with leanchecker 4/4; closures compiled at
   the pin inside the replays with standard axioms. O-mub running; O109/O110 lines and the O99/O102 pin fixes queued.
4. **Annex LIV (LEDGER):** `replay.sh`/`scan_escapes.py` read `import all M` (unblocked O-ryser* and O-koebe);
   `compile_closure.sh` applies the outside leanOptions (root cause of the O99 and O102 replay failures, negative
   control reproduces the replay error); `heartbeat.sh` (this run's heartbeat reached 39 min during a 95-min wait);
   `make_excerpt.py`. PROMPT working note.

## Measure
- Families read: 5 (O106–O110), 15 readings; reading theorems closed against frozen statements: O106 32 closure
  theorems, O107 11 (+6 gap equivalences), O108 26, O109 hyperinvariant part 3/3, O110 matrix part 3/3.
- Findings: 0 statement mismatches; 1 undisclosed coverage gap (O108 tree covers), closed by our proof; 1 disclosed
  gap made exact (O107). Replays passed this run: 5 lines (3 with leanchecker pending). Tool defects of ours found
  and fixed: 2, each shown on two targets.

## Next
For the run that takes over the external test (`STATE.md` 4h):
1. Read the Lean judge run 46916790741 of this run's final commit 1adb850 (records only; queued at the end, not read by this run). `python3 scripts/external/replay_status.py`; read runs 46893174782 (O-mub, leanchecker of O-auslander,
   O-tachikawa, O-ryserbalanced), 46915430675 (O109, O110, O99/O102 pin fixes) and drift run 46915593749 (Readings
   ar, mub, ryser, hyper, crouzeix: classify every direct difference). DONE candidates: O108 (all lines PASSED once
   O-ryserbalanced's leanchecker finishes, drift classified; coverage: the 7 "uncovered" are conjecture
   definitions used in closed refutations), O106 Tachikawa part, O99, O102, plus run 0828Z's list (O88, O91, O92,
   O98, O101).
2. O106 reader A: prove `EightBridge` (simple modules ↔ simples of R/J ≃ F⁸); reader C's generator reading.
3. O109 rotation: the bridge from cyclic tracial representations to the frozen concrete model (GNS uniqueness), or
   a second independent reading of the frozen model; scans of the six O109 solutions.
4. O110: readers A and C Hilbert polynomial bridge (unfold their tensor models to the blockwise formula, then
   `bound` in `Closure2.lean`); rational/holomorphic variants; read `StructuralCrouzeix`.
5. Next unread families smallest first: 090 (triangular-lattice optimality), 343, 235, 272, … (`family_map.py`;
   126 and 066 passed over as before). Run 0828Z's open items 2–5 (O101 Naor/James–Enflo, O97/O100 closures at the
   pin, O105, O93).
