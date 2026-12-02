# Run 2026-12-02T1628Z (external test long run: target O, O111–O113; lost-runner shards)

**THE RESULT:** part 2 and part 3 (the trust system on AI-produced mathematics and mathematical physics it did not
make, and what its gates catch). Three more families of OpenAI's 6 October release whose headlines are named open
problems were read blind by three readers (Opus, Sonnet, Haiku) and closed in Lean against the frozen statements:
universal optimality of the triangular lattice and the planar Cohn–Elkies certificate (O111), Siegel–Yao's
symplectic ball-packing conjecture (O112), and the PPT-squared conjecture of quantum information (O113). **No
statement mismatch.** Two defects of our own replay tooling were fixed, and the lost leanchecker runners that kept
about twenty verdicts at NOT DONE were shown to be infrastructure: every lost shard re-run alone passed.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's Lean
statements of (i) "the triangular lattice minimizes energy for every completely monotone potential among all
density-one planar configurations, infinite energies included", (ii) the sharp planar Cohn–Elkies certificate,
(iii) "n ≥ 3: closed symplectic balls pack into a ball iff the volume and two-ball inequalities hold" and (iv)
"two PPT maps on M₁₀ whose composition is not entanglement breaking, and a trace-preserving PPT channel on M₂₁
whose square is not" say what the papers' theorems say: 26/27, 12/14 and 17/17 of the blind readers' theorems are
kernel-checked consequences of the frozen statements (standard axioms, at OpenAI's pin and ours); the remaining
three are a reader's analytic-vs-smooth error (proved to be the reader's, with a counterexample) and one reading
stronger than anything the paper or the Lean claims (reduced in Lean to 2-D Poisson summation). Whether OpenAI's
proofs of them replay in our kernels is dispatched (run of 25229663), not yet known.

**Weakest unchecked step:** the proofs. In particular `packing_necessity` contains Gromov's two-ball obstruction,
whose known proofs use pseudoholomorphic curves: until its replay (declaration match, axioms, nanoda, leanchecker)
passes, O112 rests on OpenAI's word. Second: the orchestrator's single choice of excerpt lines (abstract + the
introduction's theorems) as "the claims".

## Start
- 16:28Z. Clone present (`add_repo` not exposed; push works). Local `main` stale and divergent; reset to
  `origin/main` (`scripts/start_run.sh`: elan, Lean 4.35.0, Mathlib cache). `LOCK` held by run 1428Z (part 3, 2 h
  old, heartbeat 40 min); no `EXTERNAL_LOCK` (run 1228Z released it with target O open): this run took the external
  test (`EXTERNAL_LOCK` 3acf5b6, `heartbeat.sh` every 15 min). It did not touch `STATE.md` while `LOCK` was held.
- Env: repo ok, local Lean ok, CI working but saturated (judge runs pending for an hour behind replays).
  openai/math cloned sparsely (blobless) at the pin 3344da5; pin environment built (`pin_env.sh`, Lean 4.34.1).

## Bottleneck
Run 1228Z's Next item 1 (replay status) first: regenerated, PASSED 122, RUNNING 16, PARTIAL 14, FAILED 5. Two
causes were ours or infrastructure, both blocking many verdicts at once (blockers common to several targets come
first), then the next unread families (090, 343, 272).

## What we did
1. **O-chromatic `COMPARE FAILED` was our tool's defect** (predicted by run 0628Z): the challenge leaves
   `OAI.elementaryPositivityWitness` as `def … := by sorry` for the solver (OpenAI's `definition_names`), and
   `compare_decls.lean` compared its value. Now a challenge definition whose value is `sorry` is compared by type
   only, its solution value must be sorry-free with standard axioms, and the log names it (`SUPPLIED by the
   solution`). Controls in `cmp/` (supplied value accepted; changed ordinary definition still `VALUE differs`;
   supplied definition left `sorry` fails twice). Re-dispatched: O-chromatic's replay job then passed (run
   46927445616: match, axioms, nanoda); its shard 4 lost its runner and is being re-run.
2. **Lost leanchecker runners**: every post-watchdog loss (O-lech 2, O-c1entropy 2, O-chromatic 3/4, O-tiling 3,
   O-triremoval 2, O-lienard 3, O-circleweight 1/3/4, O-matrixremoval 1) ended 48–50 min into the job with "The
   hosted runner lost communication with the server" and no log; sibling shards passed. Re-running only the lost
   shard (`gh api -X POST …/actions/jobs/<id>/rerun`, same run and build artifact): **4 of 4 re-runs passed**
   (O-lech 2 in 18 min, O-triremoval 2, O-sparsecut 2, O-c1entropy 2), so the losses are not defects of the proofs
   and not deterministic. `replay_status.py` now reads every attempt (the default listing dropped the line's replay
   job after a single-job re-run); `rerun_seq.sh` re-runs a run's lost shards in turn (GitHub allows one re-run per
   run at a time). Lines from the 01:06Z full re-replay with many losses re-dispatched with `only`.
3. **O111–O113** (brief 3f5247a, readings committed alone 430ab31; excerpts by `make_excerpt.py`; closures by Opus
   subagents, closure only): see `validation/EXTERNAL_O.md` rows and section O111–O113. Bridges proved in Lean
   include: an injective C^∞ map on an open set of ℂⁿ whose derivative preserves ω₀ is a topological embedding
   (so the readers' "injective" is the frozen `IsEmbedding`); the triangular lattice has density one (Mathlib's
   lattice-point count); the frozen explicit Fourier integral is Mathlib's 𝓕; Choi's criterion and the HSR direction
   (a separable Choi matrix makes a CP map entanglement breaking). Lattice closure restructured into a generic module
   with the frozen statements as hypotheses plus one instantiation module per challenge, so each replay line checks
   only its own target's `sorry` as a leaf.

## Measure
- Families read: 3 (O111–O113), 9 readings, 58 reading theorems; closed against frozen statements 55, gap proved
  2 (reader B's analytic embeddings), open 1 (reader A's `IsLeast`, reduced to 2-D Poisson summation).
- Findings: 0 statement mismatches; 1 disclosed gap (O113 secret key, `docs/272.md`).
- Tool defects of ours found and fixed: 2 (`compare_decls` on supplied definitions; status page after re-runs).
  Lost shards re-run: 4/4 passed (more running).

## Next
For the run that takes over the external test:
1. `python3 scripts/external/replay_status.py`; read the run of 25229663 (eight O111–O113 lines; read
   `packing_necessity`'s axioms and nanoda first), O-chromatic's re-run shard 4, the `rerun_seq.sh` re-runs of run
   46915430675 (O-matrixremoval 1, O-circleweight 1, 3, 4) and 46783431424 (O-twoway-comp 1, O-barnette 1, 2), and
   the `only` dispatch of the 01:06Z lines. Every PARTIAL line whose only failures are lost runners: re-run the
   shard (`rerun_seq.sh`), do not re-dispatch the line. Then write DONE verdicts in `EXTERNAL_O.md` for every family
   whose lines are all PASSED with coverage complete (run 0828Z's and 1228Z's lists, O108 first).
2. O96 (Shareshian–Wachs): the replay now matches; closures (truncation bridge) are the remaining link, and the
   supplied witness means a reading must be closed against the solution's θ (or for every witness of its type).
3. Next unread families: 235 (random k-SAT thresholds, three papers, four challenges), then smallest first
   (`family_map.py`).
