Now: two more of OpenAI's families pass at statement level. The elasticity paper (O140) is DONE: CI replayed
OpenAI's proof with our closures of its well-posedness claims, on two kernels. The independent-sets paper (O105) is
DONE: CI's Lean gate confirmed the four closures it had never seen. For the conductivity paper (O125), the localized
corollary that OpenAI never stated in Lean now follows from its frozen theorem for a second blind reader. And the
superstring paper's (O51) headline, blocked for three weeks on "Mathlib cannot compose Turing machines" (fixed on
2026-12-04, never re-tried), now follows from OpenAI's frozen theorem for one reader's encoding.

# Run 2026-12-17T2027Z (scheduled)

Role: lock holder from 20:35Z (no lock held at start; 1827Z released). Environment: repository reachable (add_repo not
offered; the clone was a detached head at origin/main, reset by `start_run.sh`); elan and Lean 4.35.0; OpenAI's release
cloned sparsely at the pin 3344da5 and a pin environment (`pin_env.sh`: Lean 4.34.1, Mathlib d13f23b); 2 cores, 7 GB.
CI read through `gh api`. **Auto mode refused one action: cancelling the three kernel-heavy leanchecker runs
50088862016, 50088880776, 50088900527** (they run the retry order that 1827Z replaced, and hold up to 20 runners);
not worked around: they drain on their own, and the new `heavy_gate.py` stops the pattern from recurring.

**THE RESULT:** part 2/3 (the trust system on AI science it did not produce): two families' verdicts settled by CI
(O140 DONE, O105 DONE); a second reading of O125's undisclosed corollary shown to follow from OpenAI's frozen theorem.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's
factor-two superstring algorithm, as its Lean statement frames it, gives a polynomial-time Turing machine for the
problem as a blind reader encoded it independently (labels in self-delimiting binary), not only for OpenAI's own
encoding (locally at the pin; CI pending). That OpenAI's
elasticity uniqueness paper's Lean theorem, together with its well-posedness and extension-independence sentences
(absent from OpenAI's Lean and its scope document), says what two blind readers took the paper to say, with OpenAI's
proof replayed on two kernels; the same for the independent-sets hardness paper's four abstract claims; and that the
conductivity paper's localized nonuniqueness follows from OpenAI's frozen theorem as a second reader stated it
(locally at the pin; CI pending).

**Weakest unchecked step:** O125 reader C's and O51 reader C's closures are checked locally only (replays 50154410268, 50159453503 queued); program-wide
unchanged: 252 declarations of the kernel-heavy transcendence modules, plus seven O-fourexp modules, checked by
nanoda alone.

## What we did

1. **O140 DONE (statement level).** O-elasticity 50107719003: replay job succeeded at 18:41Z (match, standard axioms
   on every closure declaration plus the frozen `sorry`, nanoda, `COVERAGE 7/10`; the three not closed are reader C's
   REFUTED-TEXT readings), leanchecker 4/4 at 20:42-20:50Z. Run 1827Z had recorded this run as "queued" at 19:55Z:
   the run status stays `queued` while any job waits, and the replay job had finished an hour before.
2. **O83:** O-isometric 50114137096 replay job succeeded at 18:48Z, `COVERAGE 3/3`; leanchecker shards running at
   21:00Z. The remaining item, the flat-jet corollary, read from OpenAI's preprint (`sections/assembly.tex`): not
   derivable from the frozen statement (existential in the metric); it needs OpenAI's concrete metric
   (`validation/EXTERNAL_BLOCKERS.md`). Row stays NOT DONE.
3. **O105 DONE (statement level).** Coverage-only 50107855531 read per claim: each of the four claims the
   adjudication left open is closed by CI's Lean gate on some line (reader A coloring only on O-coloring-a, reader B
   coloring only on O-coloring-b), family union 10/10; all five lines PASSED (leanchecker 4/4).
4. **O125 reader C's Corollary 1.2 closed** (`O/conductivity/`, `Closure.ConductivityCorC`, `CorC2`, 415 lines):
   1827Z's gluing restated on any open Ω (it used nothing else) with measurability exposed, then reader A's
   `SameDtoN` → reader C's `SameDN` on any open Ω for bounded measurable conductivities (coordinate vs directional
   weak gradients, uniqueness of weak gradients from Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`,
   C's `H¹₀` → A's, C's test-function weak solutions → A's `H¹₀` ones by an `L²` limit). The 2026-12-12 adjudication
   called it CLOSABLE without an estimate; it took under an hour, compile included. Compiled at the pin after the line's fourteen
   modules (`compile_closure.sh`, exit 0); axioms: the standard three plus the frozen `sorry`; `SorryWalk.lean`
   finds only `main_nonuniqueness` as a `sorry` source, and finds a planted `sorry` (its first version found neither:
   `ConstantInfo.value?` returns nothing for theorems in Lean 4.34; fixed with `allowOpaque := true`). Manifest line
   extended; replay **50154410268** dispatched.
5. **Annex LIV, the runner jam.** At 20:30Z all 20 runners were held by the three kernel-heavy leanchecker
   second-attempt runs dispatched together at 15:29Z (19 + 29 + 72 shards, 2-2.5 h each, with the old retry order);
   the per-run cap (`max-parallel: 8`) does not bound three runs. Two runs in a row (1627Z, 1827Z) dispatched small
   decisive replays they could not read. Fix: `scripts/external/heavy_gate.py` (refuses a kernel-heavy dispatch,
   `KERNEL_SKIP=1` or `LC_FROM_RUN`, while 2 such runs are active; test `heavy_gate_test/run.sh`, both directions),
   called by `dispatch.sh`, which now also takes `LC_FROM_RUN`/`LC_ONLY_SHARDS` so those dispatches pass the gate;
   `external.yml` caps kernel_skip leanchecker at 6 per run. And `scripts/external/live_runs.sh` (in `start_run.sh`):
   the finished replay and coverage jobs of every unfinished run, so a queued run's finished verdicts are read.

6. **O51 reader C closed** (`O/superstring/`, 531 lines, about 30 minutes): the blocker of 2026-11-27 had a general
   fix since 2026-12-04 (TM2 composition, stack machines, one-counter transducers) and the row still said "absent
   from Mathlib". Symbol map `n ↦ Nat.bits n`; input translator a one-counter transducer, output translator a
   five-stack machine that buffers each symbol to write its unary length first (strip trailing `false`s, move,
   copy); `computableEnc` (the stack-machine compiler for inputs of the form `ea a`). Axioms: standard three plus
   the frozen `sorry` (sorry walk with planted control); `compile_closure.sh` at the pin exit 0. Manifest line
   extended, replay **50159453503** dispatched. Readers A and B need a front end from their non-`Bool` input
   alphabets. Annex LIV: `scripts/external/fixed_blockers.py` (in `start_run.sh`) lists NOT DONE rows whose blocker
   line says FIXED (O27, O51, O83, O97, O157, O158), and `lacks_queue.py` now lists NOT DONE rows only (23 → 12).

## Measure

Target-O rows DONE: +2 (O140, O105). O125 Lean coverage 10/12 → 11/12 expected (local). O51 Lean coverage 0/3 →
1/3 expected (local). CLOSURE QUEUE
(`stale_verdicts.py`): 68 → 65. Runners left to small replays once the three old heavy runs drain: at least 8 of 20 (2 gated runs × 6); 0 at 20:30Z.

## Next

(1) Read 50159453503 (O-superstring: COVERAGE 1/3 expected) and 50154410268 (O-conductivity with CorC: COVERAGE 11/12 expected; 50140228474 is the same line without CorC
and can be ignored once 50154410268 passes) and the O-isometric leanchecker shards (50114137096). (2) When the
three old heavy runs have drained (`heavy_gate.py` ALLOWED), re-dispatch the kernel-heavy second attempts with the
new retry order, before the build artifacts expire (2026-12-19 ~09:58Z for 50013734008, ~10:15Z for 50013710990):
`LC_FROM_RUN=50013734008 LC_SHARDS=24 KERNEL_SKIP=1 scripts/external/dispatch.sh O-fourexp O-cfourexp O-padicschanuel
O-schdiff` (only the shards that did not pass: read 50088862016 and 50088900527 first), then the same for O-schanuel
from 50013710990 (`LC_SHARDS=32`). (3) Coverage batch 50108226397, then `done_audit.py`. (4) O51 readers A and B: a
front end from their input alphabets (`EncSym`, `Γ'`) to `Bool`, then reader C's route. (5) The rest of the
`fixed_blockers.py` queue (O27, O97, O157, O158). (6) O83 flat-jet: blind readings of `cor:flat-jet`, then a
closure against OpenAI's `counterexampleMetric` at the pin.
