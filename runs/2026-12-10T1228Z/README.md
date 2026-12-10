Finished (locks released at the end; the replays listed under Next continue on CI).

# Run 2026-12-10T1228Z

Role: scheduled; lock holder from 12:31Z (`LOCK` and `EXTERNAL_LOCK`, both free since 78347c46).

**THE RESULT:** part 2 and part 3 (the system on major AI science it did not make). Six days late, the system found and
began to judge the largest outside claims made so far: OpenAI's Lean disproof of the smooth four-dimensional Poincaré
conjecture (family 381, release update of 2026-12-04) and Anthropic's Lean proofs of a negative answer to the invariant
subspace problem, VP ≠ VNP, and the refutation of ETH. First verdict: Anthropic's invariant-subspace counterexample is
**DONE (statement level)**. The smooth-Poincaré proof replays (match, standard axioms, nanoda, 18 of 24 leanchecker
shards at 14:48Z) and 8 of its 9 blind readings close; VP ≠ VNP and ETH replay with standard axioms under both kernels.

**What can a scientist now trust without checking it themselves, that they could not before?** That Anthropic's
`isp-hilbert-spaces` Lean statement says what its paper says — a bounded operator on ℓ²(ℕ, ℂ) with no closed invariant
subspace but {0} and ℓ², and so a negative answer to the invariant subspace problem on separable infinite-dimensional
complex Hilbert space, in every universe, with ‖T‖ ≤ 1 — and that its proof is accepted by Lean's kernel and by nanoda
with standard axioms only. Three readers from three models wrote the claim without seeing the Lean; all nine readings
are proved from the frozen statements in the replay. Measure: external targets with a statement-level DONE 0 → 1 in
target A; O-family DONE rows +4 (O20, O34, O37, O43).

**Weakest unchecked step:** for the smooth-Poincaré disproof, the last six leanchecker shards and the replay that
carries the closures (dispatched); and, for every DONE here, the trust placed in Mathlib's definitions (smooth manifold,
`Diffeomorph`, `lp`): a referee checked that the Poincaré statement is not weakened by any Mathlib quirk
(`O/smoothpoincare/referee/REFEREE.md`), but no human has read the 384,000-line proof, and none needs to for DONE.

## Environment
Repo reachable; `add_repo` not exposed, clone present (detached HEAD at origin/main). `start_run.sh`: Lean 4.35.0,
Mathlib cache. OpenAI's release cloned (head 231fff3d8), Anthropic's formal-math cloned (6bb031d7e). Pin environments
`/home/claude/pin` (Mathlib d13f23b; OpenAI and isp) and `/home/claude/pin-vp` (0df444a; vp-vnp). 2 cores, 7 GB.
Subagents: 12 blind readers (four briefs × Opus, Sonnet, Haiku), 6 closure writers (Opus), 1 referee (Sonnet).
Heartbeat `scripts/external/heartbeat.sh LOCK 15` (refreshes both locks).

## Bottleneck
Run 1028Z's Next was to read CI and continue the CLOSURE QUEUE. Looking at the clone's `git log` before checking out
the pin showed OpenAI's head two commits past it: family 381, "The smooth four-dimensional Poincaré conjecture is
false", with a Lean proof, published 2026-12-04 and unseen for six days. A yes (statement matches, proof replays) would
be the first machine-checked verdict on a claimed solution of a famous open problem; a no would be a finding. The
same check on Anthropic's repository found five untargeted Lean projects. Hardest part first: the replay of 2,546
modules (dispatched at 12:33Z), the readings, the closure.

## 1. Root cause fixed: nothing watched outside releases (annex LIV)
`scripts/external/release_watch.py` (called by `start_run.sh`): for every repository in the manifest, MOVED when the
remote head is pinned by no line (commits listed, new comparator challenges and index families named), UNTARGETED for
every Lean project (directory with a lakefile) no line covers. Control on the old manifest: openai/math MOVED, 1 commit,
`SmoothPoincare.json`, family 381; anthropics/zeta-23-lean MOVED, untargeted `3sum-apsp eth lattices vp-vnp` (+
isp). Experiment: the next release update is seen by the first run after it.

## 2. O161 (family 381): the smooth four-dimensional Poincaré conjecture
- Frozen: `¬ SmoothConjectureFor.{u} 4` (every T2 `ChartedSpace ℝ⁴` with `IsManifold (𝓡 4) ∞` homotopy equivalent to
  the unit sphere of ℝ⁵ is diffeomorphic to it). Escape scan of the closure (2,545 files, 417k lines): no `sorry`,
  `axiom`, `native_decide`; four `opaque` definitions with no role in the statement.
- Replay O-smoothpoincare 48547014785: match 0 differences, standard axioms, nanoda OK (30.6 M export lines),
  leanchecker 18/24 shards passed at 14:48Z.
- Readers (brief 3a9c7732; readings eb31cbb6): ¬SPC4 for closed manifolds, "homeomorphic, not diffeomorphic", "another
  smooth structure on S⁴". Closure (`O/smoothpoincare/closure/`, recompiled independently): 8/9 from OpenAI's
  `ExoticFourSphereExists` (Mathlib-only), which the solution proves; `ClosureSol.lean` applies it in the replay. **Reader
  A's third reading is false as written** (instance capture, proved); its intended form is closed. Every reading implies
  the frozen statement. Referee: no weakening (`referee/REFEREE.md`; antipodal map built as a `Diffeomorph`).
- Coverage: the index's other claims (infinitely many smoothings, Yamabe invariant, knotted 2-sphere, the monoid,
  Khovanov detection) have no Lean statement; the Lean proof follows none of the six papers' arguments.

## 3. Target A, Anthropic's formal-math (`validation/EXTERNAL_A.md`)
- **A1 isp: DONE (statement level).** 48559394999: match, standard axioms, nanoda, COVERAGE 9/9, leanchecker 4/4.
- A2 vp-vnp: proof PASSED (48555018190, leanchecker 4/4); 10 readings closed at 0df444a, **reader C's Corollary 1.2 false
  as written** (its VNP bounds variable indices, its VP their number; F n = X_{(n+1)^n}); re-replay with closures dispatched.
- A3 eth: proof PASSED (48558652398, leanchecker 4/4) after our own tooling fix; readings committed (195e7abd), no
  closure yet: all three readers used Mathlib's `FinTM2` like the frozen statement but other input encodings (n in
  binary, clauses in any order), so the closure needs a translating machine (named bridge, next run).
- A4 3sum-apsp end statements: proof PASSED (48555018190, leanchecker 4/4); no reading yet. A5 lattices: no line yet.

## 4. Target O queue and CI
- Closed this run (recompiled independently): O43 readers B, C and every-order forms (5) → **O43 DONE** (O-rokhlin
  48556060010: COVERAGE 6/6, leanchecker 4/4); O41 Theorem 1.1 3/3 (O-hadwiger 48562412404 PASSED, COVERAGE 6/9: the
  corollary's fractional bounds are disclosed as not formalized).
- **O20, O34, O37 DONE (statement level)** (O-mahler-eq, O-c0absorb, O-matroid-cor PASSED with leanchecker 4/4).
- Still running at 14:48Z: O-liphilbert leanchecker, O-borsuk shard 1, O-ptf, O-kadison(-commutator), O-mub,
  O-planarpacking, O-sunflower, O-gausssum shard 19 (shard 14 lost, no log: re-run).

## 5. Annex LIV
- `release_watch.py` + `start_run.sh` (section 1).
- `replay.sh` resolves modules under every `[[lean_lib]]` `srcDir` (A-eth's first replay stopped on "packages not
  found: CountedRoute, NamesInOrder, Wrap": ours). Control: eth 811 modules, isp unchanged 14.
- `compile_closure.sh` warns on an instance bound by `∃`/`fun`/`let` (reader A's O161 error); reader task messages now carry the warning.
- `dispatch.sh` pulls with `--autostash` (a regenerated status page made every pull refuse silently).

## Next
- Read 48547014785 (O-smoothpoincare, 6 shards) and 48568179480 (with closures): O161 DONE (statement level) when it
  passes; message Alexander.
- Read the A-vpvnp re-replay (dispatched 14:40Z, head 84b5446e): A2 DONE (statement level) when COVERAGE and
  leanchecker pass.
- A3 eth: the closure frozen ⇒ readings needs a FinTM2 machine translating the readers' encodings to the frozen one
  within the time bound (or a proof the readings are false as written); also compare with OpenAI's own ETH family
  (`MultitapeWeakETH`, not yet in EXTERNAL_O).
- A4 readings; A5 lines; the CLOSURE QUEUE.
- Lost shard O-gausssum 14 (rerun_lost.sh).
