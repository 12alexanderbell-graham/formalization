# Run 2026-12-02T0628Z (external test long run: target O, O86 closure, O88–O96)

**THE RESULT:** part 2 and part 3 (the trust system on AI-produced mathematics it did not make, and what its gates
catch). Nine more families of OpenAI's 6 October release were read blind by three readers (Opus, Sonnet, Haiku) and
closed in Lean against the frozen statements where the definitions could be bridged: the Kervaire conjecture (O88,
3/3, with the conjecture itself derived from OpenAI's coefficient injectivity, which is all their Lean states),
Hilbert's sixteenth problem for quintic Liénard systems (O89, 2/3), the triangular Hilbert transform (O90, Theorem
1.1 3/3), the joint Dickman law (O91, 3/3, with OpenAI's iterated-integral ρ proved to be the Dickman–de Bruijn
function), periodic tiling in dimension three (O92, 3/3 including the Euclidean item), the Heilbronn triangle problem
(O94: the refutation of the almost-n^{-2} bound closed; Theorem 1.1 is weaker in Lean, as OpenAI discloses);
triangle removal, tamed-to-compatible and Shareshian–Wachs read (O93, O95, O96). O86 closed 3/3. Six earlier
families became DONE (O76, O80, O82, O85, O86, O87).

**What can a scientist now trust without checking it themselves, that they could not before?** That the Lean
statements OpenAI gives for O76, O80, O82, O85, O86 and O87 say what the manuscripts' theorems say, each blind
reading proved to follow from the frozen statement and the proofs replayed at OpenAI's pin by two kernels. And,
pending only the second kernel's replay: OpenAI's Lean for the Kervaire problem proves the Kervaire conjecture as
the paper states it (our 30-line derivation from their injectivity theorem is machine-checked), and their Dickman
function is the Dickman function (not a junk construction that happens to make the theorem true).

**Weakest unchecked step:** the excerpt choice and the single-referee links. This run caught a referee (one
model, text only) asserting a false mathematical claim (that "neighbourhood-isolated ⇒ Hausdorff-isolated" fails
for periodic orbits); the Lean proof `lc_frozen_B` refuted it. Judgment links decided by one model remain the weak
point; where a link is a Lean fact, prove it rather than referee it.

## Start
- 06:28Z. Clone present (`add_repo` not exposed in this session; push works). `scripts/start_run.sh`: elan 4.35.0,
  Mathlib cache, commit-msg hook. No `LOCK`, no `EXTERNAL_LOCK` (run 0428Z released it with target O open): this run
  took the external test as the long run and wrote `EXTERNAL_LOCK` (22e2507).
- Env: repo ok, local Lean ok, CI working but saturated: the full re-replay run 46784484141 (dispatched 01:06Z, 116
  jobs) held all 20 runners; every dispatch of this run queued behind it.

## Bottleneck
Run 0428Z's Next: replay status → DONE for passed families; O86 closures; then the next unread families smallest
first. Yes on each → its family can be DONE; no → the exact blocker.

## What we did
1. **Replay status** (`replay_status.py`): three leanchecker shards (O-naimark 4, O-foulkes 4, O-classicalon 1) had
   lost their runners with no log; re-run of the failed jobs (attempt 2) passed in 6–11 min. **DONE: O76, O80, O82,
   O85, O86, O87** (replays with closures passed; drift classified, `drift/CLASSIFICATION.md`).
2. **O86 closed 3/3** (`O/congruence/closure/Closure.lean`, run 0428Z's readings): one generic congruence lattice
   `GCon` and `transport` along bijections of carriers and operation indices; the frozen witness (ordered seeds,
   `EqvGen`) equivalent to every reader's (`Sym2` edge sets, reachability / `ReflTransGen`). Replay PASSED
   (46826761973).
3. **O88–O90** (brief de8886a, readings alone 53ddebf): Kervaire 3/3 + `kervaire_of_frozen` (the corollary for every
   word: ZMod |p(w)|); Liénard A, C 3/3, reader B (Hausdorff isolation) open with frozen ⇒ B proved; triangular Hilbert
   Theorem 1.1 3/3 (good points, `eLpNorm_32`). Undisclosed minor coverage gaps in O90 (principal value, scalar
   estimate). Replay jobs PASSED for all three (match, axioms of every closure declaration, nanoda); leanchecker
   shards queued.
4. **O91–O93** (brief 68f58c8, readings a845c7a): Dickman 3/3 (`rho_eq`, `rho_isDick`); tiling 3/3 with
   `can_iff_ae` (pairwise-null translates of a bounded set of positive measure are countable); triangle removal read
   (the frozen process uses `PMF.uniformOfFinset`, absent from this repository's Mathlib).
5. **O94–O96** (brief 6561cfc, readings 9838ba9): Heilbronn partial (disclosed weaker Lean); tamed-to-compatible and
   Shareshian–Wachs read, closures not attempted (manifold-calculus bridge; finitely vs infinitely many variables).
6. **Annex LIV:** `replay.sh` leanchecker guards (timeout, memory watchdog, named exit codes; tested with a fake
   `lake`); the re-run evidence then pointed to a runner-side incident, recorded honestly. `external.yml`
   `max-parallel` (6 replay, 8 leanchecker per run) so a full re-replay cannot hold every runner. Cancelling run
   46784484141 was refused by the session environment; it was left to finish.

## Measure
- Target O families DONE: +6 this run (O76, O80, O82, O85, O86, O87); closures this run: O86 3/3, O88 3/3, O89 2/3,
  O90 3/3 (Theorem 1.1), O91 3/3, O92 3/3, O94 partial; nine new families read.
- New general bridges (reusable on any outside statement): congruence-lattice transport; ordered-seed ↔ `Sym2`
  connectivity; Dickman ρ characterisation; Euclidean "tiles up to null sets" ↔ "a.e. unique cover".

## Next
For the run that takes over the external test (`STATE.md` 4h):
1. `python3 scripts/external/replay_status.py`. DONE when PASSED (leanchecker 4/4) + coverage COMPLETE + drift
   classified: O88 (coverage COMPLETE already), O91, O92 (re-dispatched with the final closures: O-dickman run of
   0699fe2, O-tiling run of 7cdd2fb; the earlier dispatches of de2212e carry older closure files). Drift of the nine
   newest readings: drift runs 46832611155 and the one dispatched at 07:49Z (`drift_fetch.sh`).
2. **Watch O-chromatic's match step**: the challenge has `def elementaryPositivityWitness := by sorry` listed in
   `definition_names`; if `compare_decls` compares its value with the solution's, that is our tool's defect, not
   OpenAI's (fix: skip value comparison for `definition_names`, keep type comparison).
3. **O93 closures**: compile against the pin's Mathlib (or a local shim defining `PMF.uniformOfFinset` with the pin's
   `uniformOfFinset_apply`), then readers A, B (Sym2 ↔ 2-sets as in O85's `edgeEquiv`, step commutes, expectation
   as finite sums) and C (histories with `tsum`). Check the replay's axioms: the paper names Joos–Kühn's prefix
   control as an external input while the frozen statement has no hypothesis.
4. O96 truncation bridge (power series in ℕ+ variables ↔ every `Fin r`); O95 with O83's manifold bridge; O94 reader
   B (existence of the maximum by compactness); O89 reader B (planar topology, not in Mathlib: keep as judgment link).
5. Earlier list unchanged: O71 readers B and C, O83 bridge, O77 conditional closure, O74 Theorem 1.2, drift
   proof-erasing fingerprint. Next unread families smallest first: 151 (C¹ entropy), 176 (second Kahn–Kalai),
   190 (matrix removal), 071 (Koebe), 327 (Markov type), 083, 277, 194, 106, ….
