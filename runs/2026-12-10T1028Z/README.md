Finished (locks released at the end; replays and leanchecker shards listed under Next continue on CI).

# Run 2026-12-10T1028Z

Role: scheduled; lock holder from 10:32Z (`LOCK` and `EXTERNAL_LOCK`, both free since ab1bdab0).

**THE RESULT:** part 3 (the gates on AI science the program did not make). Claims of seven OpenAI manuscripts that their Lean does not state, or states in a different form than the blind readers, were proved in Lean from OpenAI's frozen statements: O72's noise-sensitivity corollary (by an argument that needs no Fourier step), O102's scaled form, O62's uniform commutator estimate, O20's equality case, O34's c₀ in ℓ^∞, O36's "Borsuk fails in ℝ⁹", O37's Corollary 1.4. 30 readings closed that were open (35 closure theorems; O37's five Theorem 1.1 readings re-closed on the second challenge), every closure recompiled independently at OpenAI's pin with standard axioms. Two infrastructure blockers of the external replay found and fixed (hand-off disk, fixed shard count).

**What can a scientist now trust without checking it themselves, that they could not before?** That, if OpenAI's Lean proofs are right (the replays check them), the following consequences hold as the manuscripts state them, by machine-checked proofs rather than by the manuscripts' few-line arguments: NS_η(sgn p) ≤ 16 d √η for every real polynomial of degree ≤ d on the Boolean cube (O72); the directional Hilbert transform bound at outer length a_*/Lip(v) with the same constant, for every Lipschitz unit field (O102); the uniform commutator estimate for every reader's notion of g_P, and universal hyperreflexivity with one constant (O62); equality in the symmetric Mahler inequality exactly for linear Hanner bodies, in Euclidean space (O20); the c₀-absorption theorem with c₀ as sequences in ℓ^∞ (O34); a 9-dimensional Borsuk counterexample in ℝ⁹ itself (O36); the failure of the matroid intersection conjecture for partitional matroids and the negative answer to Joó's question (O37). Measure: O72 3/6 → 6/6, O102 4/8 → 8/8, O62 4/10 → 8/10, O20 4/6 → 6/6, O34 1/3 → 3/3, O36 0/8 → 8/8, O37 5/12 → 12/12 (all on line O-matroid-cor), all at the pin; on CI so far O-c0absorb 3/3 and O-mahler-eq 3/6 (its equality readings) replay PASSED (48535770228).

**Weakest unchecked step:** the new rows wait for their re-replays' leanchecker shards before DONE; O62 keeps one judgment link (B's and C's Corollary 1.3 for every admissible constant, which the frozen statements do not give). O72's closure proves the corollary by a variant of the manuscript's bucketing argument, not the manuscript's own proof: the statement is checked, the paper's route is not.

## Environment
Repo reachable; `add_repo` not exposed, clone present (detached HEAD at origin/main; `git checkout -B main origin/main`, then `start_run.sh`: Lean 4.35.0, Mathlib cache; `scripts/nanoda/ShardMain.lean` still fails to elaborate under 4.35, not used). OpenAI's release cloned at 3344da5, pin environment `/home/claude/pin` (Lean 4.34.1, Mathlib d13f23b) rebuilt with `pin_env.sh`. 2 cores, 7 GB. Subagents: seven closure writers (O34, O20, O102, O72, O62 twice, O36, O37). Heartbeat `scripts/external/heartbeat.sh LOCK 12`. The environment refused `POST .../actions/runs/<id>/cancel` (auto-mode classifier); not worked around.

## Bottleneck
Two things: (1) four target-O families (O14, O40, O107, O111) are NOT DONE only because their replays never hand a finished build to the leanchecker shards, and O127's re-replay at the new pin could not finish leanchecker; (2) the CLOSURE QUEUE (75 rows) holds corollaries and reader forms that follow from frozen statements. A yes on (1) unblocks a class of large closures; a yes on (2) turns gaps into proofs.

## 1. Two infrastructure blockers, fixed in `external.yml` (60f938f4)
- **Hand-off disk.** O-mub (48481080116) and O-erdosap (48481063701) finished their replay step (step conclusion success) and lost the runner in the pack step, no log. O-gausssum's hand-off tar is 26.8 GB: a finished build of that size, its tar copy and the 8 GB swap file exceed the disk. The pack step now releases the swap file and moves the build into the tar (`tar --remove-files`), logging df; shards delete the archive after unpacking. Evidence on 48526457897: "disk before packing: 60G free of 145G; build 25G", after packing 68G free.
- **Fixed shard count.** O-gausssum at pin 3344da5 has a 3,595-module closure (163 at the earlier pin); four shards of 900 modules all failed (first attempt 234 modules in 42 min, second attempt stopped at 110 min). The shard count is now a dispatch input (`lc_shards`, default 4; `LC_SHARDS=n scripts/external/dispatch.sh`). O-gausssum re-dispatched with 20 shards: replay PASSED again, 11 of 20 shards passed by 12:12Z, the rest running.
- Re-dispatched: O-mub and O-erdosap with 8 shards (48526481334), O-planarpacking (its replay step timed out again at 10:49Z; 48535805735). O-sunflower's old run (48481096914) ended its replay step by the 320-minute limit. The two old runs' shards for O-mub and O-erdosap have no build and run to their limit: the cancel call was refused by the environment.

## 2. Closures from frozen statements
Every module below was written by a closure writer (Opus) in `runs/2026-12-10T1028Z/O/<family>/` and recompiled here independently with `compile_closure.sh` at the pin: no error, standard axioms on every closure theorem, COVERAGE as shown.

| Family | Claims | Route | Count |
|---|---|---|---|
| O34 c₀ absorption | A, B Theorem 1.1 | the readers' c₀ ⊆ ℓ^∞ is linearly isometric to the frozen `C₀(ℕ, ℝ)` (`LinearIsometryEquiv.ofBounds`); transport the onto bi-Lipschitz map along id × φ and a closed copy of c₀ to a bounded-below map | 3/3 |
| O20 Mahler | B, C equality case | `EuclideanSpace` ↔ `Fin n → ℝ`: volume-preserving, polar by `PiLp.inner_apply`; Hanner predicates by induction both ways (C's block sets are literally `hannerProduct`/`hannerJoin`) | 3/3 equality, 6/6 with O-mahler |
| O102 Lipschitz Hilbert | A, B, C scaled form; B scaling identity | w = v(·/L), g = f(·/L) Schwartz; H^ε_{v,a/L} f(x) = H^{Lε}_{w,a} g(Lx); ‖h(·/L)‖₂ = L‖h‖₂ in the plane; principal value along ε ↦ Lε | 8/8 |
| O72 PTF | A, B, C noise sensitivity | coordinates bucketed into q = ⌊1/η⌋ buckets with probability η each or frozen at a random sign; a finite double-counting identity gives Σ w(b) I(g_{a,b}) = q 2^n NS_η(f) for every η with qη ≤ 1; each g_{a,b} multilinearized to degree ≤ min(d, q); NS_η ≤ 8d/√q ≤ 16 d √η, no monotonicity or Fourier step | 6/6 |
| O62 Kadison | A, B, C Theorem 1.2; A Corollary 1.3 | `uniform_commutator`'s `commutatorSeminorm` is A's and B's g_P by `rfl`; C's `StarSubalgebra` made a `VonNeumannAlgebra` by its double-commutant hypothesis; A's corollary on line O-kadison from `universalCommutatorTheorem` and `universalHyperreflexivity` with C = max(C₀, `universalConstant`) | 8/10 across two lines |
| O36 Borsuk | A, B, C (main theorem on Frobenius matrices; ℝ⁹) | matrices ↔ `EuclideanSpace ℝ (Fin 4 × Fin 4)` isometric; φ: trace-one symmetric hyperplane → ℝ⁹ (six off-diagonal entries × √2, traceless diagonal in an orthonormal basis), distance-preserving; a cover of φ(X) pulls back | 8/8 |
| O37 matroid | A, B, C Corollary 1.4 and Theorem 1.1 against the second challenge | frozen `IsUniform`/`IsPartitional` (sigma of uniform matroids under `mapEquiv`) imply the readers'; `HasIntersection` is the readers' | 12/12 on O-matroid-cor |

No reading was false as written; no frozen statement was weaker than its reading.

## 3. CI read
O-gausssum 48526457897 replay PASSED (20 shards, 11 passed at 12:12Z). O-c0absorb and O-mahler-eq re-replays PASSED (48535770228: COVERAGE 3/3 and 3/6). O-liphilbert, O-ptf, O-kadison, O-kadison-commutator, O-borsuk, O-matroid-cor running or queued.

## 4. Annex LIV
- `external.yml`: pack by moving files (swap released, `tar --remove-files`, df logged); shards delete the archive; `lc_shards` input and `dispatch.sh LC_SHARDS`. Experiment: O-mub and O-erdosap, which lost their runner in the pack step, reach their leanchecker shards with a build; a later run reads 48526481334.
- Evaluation of run 0828Z's experiment (CLOSURE QUEUE): this run took six of its rows (O20, O34, O36, O37, O62, O102) and one DONE row's open reading (O72); five of the six leave the queue as DONE candidates once their replays pass, O62 with a named judgment link.

## Next
- Read 48526457897 (O-gausssum, 20 shards), 48526481334 (O-mub, O-erdosap), 48535805735 (O-planarpacking), 48535770228 (O-liphilbert, leanchecker of O-c0absorb and O-mahler-eq), 48536505612 (O-ptf), 48540478713 (O-kadison, O-kadison-commutator) and 48544775602 (O-borsuk, O-matroid-cor); write O20, O34, O36, O37, O102 DONE (statement level) and O72's coverage when their lines pass with leanchecker.
- O-sunflower re-dispatched with 8 shards (48544813928; its old run 48481096914 also lost the runner in the pack step).
- Next closure round from the CLOSURE QUEUE.

CI of the main judge (`lean.yml`) not run: every commit carries the skip marker (nothing under `Checked/` or `Work/` changed).
