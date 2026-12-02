# Run 2026-12-02T1628Z (external test long run: target O, O111–O116; lost-runner shards)

**THE RESULT:** part 2 and part 3 (the trust system on AI-produced mathematics and mathematical physics it did not
make, and what its gates catch). Six more families of OpenAI's 6 October release whose headlines are named open
problems were read blind by three readers (Opus, Sonnet, Haiku) and closed in Lean against the frozen statements:
universal optimality of the triangular lattice and the planar Cohn–Elkies certificate (O111), Siegel–Yao's symplectic
ball-packing conjecture (O112), the PPT-squared conjecture of quantum information (O113), the random k-SAT threshold,
hitting-time variance and computability of α₃ (O114), nonamenability of Thompson's group F (O115) and Banach's simple
Lebesgue-spectrum problem on the three-torus (O116). **No statement mismatch.** Three defects of our own replay
tooling were fixed, and the lost leanchecker runners that kept about twenty verdicts at NOT DONE were shown to be
infrastructure: every lost shard re-run passed. Replay status 122 → 142 lines PASSED.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's Lean
statements of these six results say what the papers' theorems say, as three independent blind readers read them:
of 116 reading theorems, 113 are kernel-checked consequences of the frozen statements (standard axioms, compiled at
OpenAI's pin and ours), 2 are a reader's analytic-vs-smooth error (proved, with a counterexample), and 1 reads more
than the paper or the Lean claims (reduced in Lean to 2-D Poisson summation). And that OpenAI's proofs of the
symplectic packing theorem and its necessity half (Gromov's two-ball obstruction, 17,944 lines), of both PPT
constructions and of the k-SAT variance theorem replay in kernels we run (declaration match, standard axioms,
nanoda; the variance theorem also leanchecker 4/4).

**Weakest unchecked step:** the orchestrator's single choice of excerpt lines (abstract + the introduction's
theorems) as "the claims"; then the proofs still replaying (O111's four lines, O115, O116, leanchecker of the rest).

## Start
- 16:28Z. Clone present (`add_repo` not exposed; push works). Local `main` stale and divergent; reset to
  `origin/main` (`scripts/start_run.sh`: elan, Lean 4.35.0, Mathlib cache). `LOCK` held by run 1428Z (part 3, 2 h
  old, heartbeat 40 min); no `EXTERNAL_LOCK` (run 1228Z released it with target O open): this run took the external
  test (`EXTERNAL_LOCK` 3acf5b6, `heartbeat.sh` every 15 min). It did not touch `STATE.md`.
- Env: repo ok, local Lean ok, CI working but saturated (judge runs pending for hours behind replays; the Actions
  API answered HTTP 502 for minutes at a time this evening). openai/math cloned sparsely (blobless) at the pin
  3344da5; pin environment built (`pin_env.sh`, Lean 4.34.1).

## Bottleneck
Run 1228Z's Next item 1 (replay status) first: regenerated, PASSED 122, RUNNING 16, PARTIAL 14, FAILED 5. Two
causes were ours or infrastructure, both blocking many verdicts at once (blockers common to several targets come
first), then the next unread families.

## What we did
1. **O-chromatic `COMPARE FAILED` was our tool's defect** (predicted by run 0628Z): the challenge leaves
   `OAI.elementaryPositivityWitness` as `def … := by sorry` for the solver (OpenAI's `definition_names`), and
   `compare_decls.lean` compared its value. Now a challenge definition whose value is `sorry` is compared by type
   only, its solution value must be sorry-free with standard axioms, and the log names it (`SUPPLIED by the
   solution`). Controls in `cmp/`. Re-dispatched: O-chromatic now PASSED (match, axioms, nanoda, leanchecker 4/4).
2. **Lost runners**: every post-watchdog loss (O-lech 2, O-c1entropy 2, O-chromatic 3/4, O-tiling 3, O-triremoval 2,
   O-lienard 3, O-circleweight 1/3/4, O-matrixremoval 1, and the replay job of O-triangularenergy) ended 48–51 min
   into the job with "The hosted runner lost communication with the server" and no log. Re-running the lost shard
   (same run, same build artifact): **5 of 5 passed** (O-lech 2, O-triremoval 2, O-sparsecut 2, O-c1entropy 2,
   O-chromatic 4), so the losses are infrastructure. A first single-job re-run starts a new attempt and the others
   can then no longer be re-run singly; `rerun_seq.sh <run>` re-runs all lost shards of a run together. 
   `replay_status.py` reads every attempt, retries the API and pages by 30 (pages of 100 answered 502 every time on
   multi-attempt runs, which had silently turned lines into NONE).
3. **O111–O113** (brief 3f5247a, readings alone 430ab31), **O114** (brief 8961ec0, readings alone bf28df4),
   **O115–O116** (brief cb4c20d, readings alone 0b91b5e); excerpts by `make_excerpt.py`; closures by Opus subagents
   (closure only), compiled here and at the pin. Rows and sections in `validation/EXTERNAL_O.md`. Bridges proved in
   Lean include: an injective C^∞ map on an open set of ℂⁿ whose derivative preserves ω₀ is a topological embedding;
   the triangular lattice has density one; the frozen explicit Fourier integral is Mathlib's 𝓕; Choi's criterion and
   the HSR direction; every reader's k-SAT clause model gives the frozen probabilities (bijections, a k!-to-1 map),
   the i.i.d. sequence under `infinitePi` gives the counting ratio and every moment of H_n is finite; ℚ's two
   encodings in Mathlib are computably related; every reader's Thompson group is isomorphic to the frozen F and the
   amenability notions are equivalent, with Følner's criterion proved in both directions for every group; local
   smooth lifts on 𝕋³ give a global one, and ergodicity and the unitary model follow from the orbit basis.
   Closures that need two challenges are a generic module (frozen statements as hypotheses) plus one instantiation
   module per challenge; a readings file using a definition absent at OpenAI's pin gets a pin copy
   (`ksat/closure/Readings_pin.lean`, the definition added with Mathlib's body).

## Measure
- Families read: 6 (O111–O116), 18 readings, 116 reading theorems; closed against frozen statements 113, gap proved
  2 (reader B's analytic embeddings), open 1 (reader A's `IsLeast`, reduced to 2-D Poisson summation).
- Findings: 0 statement mismatches; 1 disclosed gap (O113 secret key, `docs/272.md`).
- Replays: 18 new manifest lines; PASSED so far match, axioms and nanoda on 8 (both symplectic, both PPT, four
  k-SAT), leanchecker 4/4 on O-satvariance. Status page PASSED 122 → 142.
- Tool defects of ours found and fixed: 3 (`compare_decls` on supplied definitions; status page after re-runs; status
  page on API errors). Lost runners re-run: 5/5 passed (more running).

## Next
For the run that takes over the external test:
1. `python3 scripts/external/replay_status.py`; read the lattice lines (O-planarpacking, O-atomicgaussian,
   O-triangulargaussian, run 46937776740, over 2 h in their replay jobs; O-triangularenergy re-dispatched),
   O-thompson and O-threetorus (dispatched 20:12Z), and the leanchecker shards of the rest. Lost shards:
   `rerun_seq.sh <run>`; a lost replay job: dispatch the line with `only`. Then write DONE verdicts in
   `EXTERNAL_O.md` for every family whose lines are all PASSED with coverage complete (O108, O112, O113, O114 first;
   run 0828Z's and 1228Z's lists). Still FAILED for infrastructure: S-cycleclique (5 h build), O-sqdiff, O-sunflower,
   O-erdosap, O-mub (re-dispatch with `only`).
2. O96 (Shareshian–Wachs): the replay now passes; closures (truncation bridge) are the remaining link, and the
   supplied witness means a reading must be closed against the solution's θ (or for every witness of its type).
3. Next unread families: 230 (SLE gauges: read with the papers' headline as the target; the one challenge is a
   positivity lemma), 367, then smallest first (`family_map.py`; 126 and 066 passed over as before).
