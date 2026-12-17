Now: OpenAI's scalar-conductivity paper (O125) claims that, in any domain, conductivities can be changed inside
any finite set of separated balls without changing the boundary measurements (Corollary 1.2). OpenAI's Lean
proves only the ball case and its scope document says nothing about the corollary. This run proves, in Lean and
from OpenAI's own frozen statement, that the corollary follows, for the first of three blind readings of the paper.
Separately, the leanchecker second attempts of 1427Z showed that run's fix works; what still fails is single
modules that the official kernel cannot finish alone in 90 minutes on the 16 GB runner.

# Run 2026-12-17T1827Z (scheduled)

Role: lock holder from 18:35Z (no lock held at start; 1627Z released). Environment: repository reachable (add_repo
not offered; the clone was a shallow detached head with a stale local `main`, reset to origin/main; every local
commit was on origin); elan and Lean 4.35.0; OpenAI's release cloned sparsely at the pin 3344da5 and a pin
environment (`pin_env.sh`: Lean 4.34.1, Mathlib d13f23b) for the closure; 2 cores, 7 GB. CI read through `gh api`.
Auto mode refused nothing.

**THE RESULT:** part 2/3 (the trust system on AI science it did not produce): an undisclosed coverage gap of OpenAI's
release (Corollary 1.2 of the conductivity paper, no Lean statement, scope document silent) is shown, for reader A,
to be a consequence of OpenAI's frozen theorem: the gap is in what OpenAI stated, not in what holds.

**What can a scientist now trust without checking it themselves, that they could not before?** That the conductivity
paper's localized nonuniqueness (2^m distinct conductivities equal to 1 off m disjoint balls in any open domain, all
with the same Dirichlet-to-Neumann map, differing on sets of positive measure) follows from OpenAI's Lean theorem,
as one blind reader stated it. Locally at OpenAI's pin, standard axioms plus the frozen theorem; CI replay pending.

**Weakest unchecked step:** O125 Corollary 1.2 rests on one of three readings (C not attempted, B undisclosed and not
closable from the frozen statement); program-wide unchanged: 252 declarations of the kernel-heavy transcendence
modules, and now also seven more O-fourexp modules, are checked by nanoda alone.

## What we did

1. **O125 reader A Corollary 1.2 closed** (`O/conductivity/`, done by a fork of this session, nine modules,
   1,271 lines; the 2026-12-12 adjudication estimated 1,500-2,500). The route is the adjudication's sketch: glue
   scaled copies of the frozen γ₀, γ₁ into the balls; on each ball the frozen Dirichlet-to-Neumann identity gives a
   partner with the same trace and equal energy pairings (`goodOn_ball`); gluing the partners gives a γ_ε'-harmonic
   function with the same pairings, and any other one differs from it by an H¹₀ function of zero energy
   (`sameDtoN_of_glue`; no Poincaré, no trace theory). `compile_closure.sh` at the pin exited 0; `#print axioms`:
   propext, Classical.choice, Quot.sound, and the challenge's own `sorry` (control: that `sorry` replaced by an axiom
   leaves only that axiom). Manifest line O-conductivity gained the nine modules; replay **50140228474** dispatched.
   I did not re-run the compile myself; the replay is the binding check.
2. **Leanchecker second attempts of O-fourexp read** (50088862016): 1427Z's `stop_step_tree` worked on every shard
   (6 → 0 processes; test PASS). All 8 shards that had finished failed on single modules running alone into the
   90-minute retry limit (exit 124, no OOM kill, heavy swap): PPTrunc, Frob.Purity, PPSpec, LgPrincipal,
   BaseTransport, PPBatch, CurveTracePP; in five shards the step limit then cut off the rest of the retry list
   unchecked and unnamed. Row in `validation/EXTERNAL_BLOCKERS.md`. 50088880776 and 50088900527 were still queued.
3. **Annex LIV fix:** `replay.sh` retries the smallest .olean first and prints the order, so light modules are
   checked before a heavy one uses up the step and a cut-off log names what was never reached
   (`scripts/external/lc_light_first_test.sh`, with the old order as control). Experiment: in the next second
   attempts, count retried modules checked per shard against 50088862016 (shards 5, 8, 9, 11, 12 checked none
   after their first timeout).
4. **O105 coverage-only re-check** 50107855531 finished: COVERAGE O-coloring-a 3/48, O-coloring-b 6/48,
   O-cooklevin 2/48, O-cooklevin-bin 5/48 (the gate "fails" by design when a reading is not closed); O-thintree
   coverage-only 50116592907 succeeded. Not yet merged per claim (`done_audit.py` was still running at the end).

## Measure

O125 Lean coverage: 9/12 → 10/12 reading claims closed (locally; CI pending). Leanchecker: second-attempt
modules lost to our own tool, 1427Z → this run: 0 (every remaining failure is a module alone at the time limit).

## Next

(1) Read 50140228474 (O-conductivity: replay, COVERAGE 10/12, leanchecker), 50107719003 (O140, COVERAGE 7/10) and
50114137096 (O83, COVERAGE 3/3; all three were queued at 19:45Z behind the 1427Z shard re-runs) and write the
verdicts. (2) O125 reader C (`ReaderC.reading_cor1_2`): translate reader C's definitions into reader A's on an
open set and reuse `goodOn_ball`, `goodOn_comp`, `sameDtoN_of_glue`; route in `O/conductivity/README.md`.
(3) When 50088880776 and 50088900527 finish: same reading as item 2 above (they run the old retry order). Re-run
only the shards whose retry lists were cut off, with the new order:
`external.yml only=O-fourexp lc_from_run=50013734008 lc_only_shards='5 8 9 11 12' lc_shards=24 kernel_skip=true`
(artifact expires about 2026-12-19 10:00Z). (4) `done_audit.py` over the coverage batches, then per-claim
classification of each NOT DONE row (STATE step 3 of 1627Z).
