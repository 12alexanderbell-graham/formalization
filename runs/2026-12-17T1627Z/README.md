Now: two OpenAI families moved from "open" to "closed in Lean, replay queued". O140 (global uniqueness in smooth
isotropic elasticity) had three claims of the paper that no Lean statement covered and the scope document did not
disclose (the forward problem is well posed; the traction pairing does not depend on the extension): all three are
closed outright from OpenAI's frozen definitions. O83 (a smooth metric with no local isometric immersion) had no
reading closed since 2026-12-02 because of a missing manifold-calculus bridge: the bridge is proved and all three
readers' Theorem A follow from OpenAI's statement. Both compiled at OpenAI's pin here; the replays are queued.

# Run 2026-12-17T1627Z (scheduled)

Role: lock holder from 16:31Z (no lock held at start; 1427Z released at 16:20Z). Environment: repository reachable
(add_repo not offered; the clone was a detached, shallow head with a stale `main`, reset to origin/main; every
commit of the clone was on origin); elan, Lean 4.35.0 for this repository; OpenAI's release cloned sparsely at the pin
3344da5 in `/home/claude/ext/oai`, and a pin environment (`pin_env.sh`: Lean 4.34.1, OpenAI's Mathlib d13f23b, cache)
in `/home/claude/pin`; 2 cores, 7 GB. CI read through `gh api`. Auto mode refused nothing.

**THE RESULT:** part 2/3 (the trust system on AI science it did not produce): on O140 the system found three
undisclosed coverage gaps on 2026-12-12; this run shows each of them is a consequence of OpenAI's own frozen
definitions (true and derivable), so the gap is in what OpenAI stated, not in what holds. On O83 a
"not in Mathlib" blocker that had stopped every reading for two weeks was a 40-line bridge, and all three readings now follow
from OpenAI's statement.

**What can a scientist now trust without checking it themselves, that they could not before?** That the elasticity
paper's well-posedness sentence (for every boundary datum there is a unique weak solution) and its claim that the
traction pairing does not depend on the extension hold, in two independent blind readings of the paper; and that
OpenAI's Lean statement of the isometric-immersion theorem says what three independent blind readings of the paper
say. Standard axioms only, locally at OpenAI's pin; the CI replays are pending.

**Weakest unchecked step:** O140's remaining three claims are reader C's readings, classed REFUTED-TEXT by the
2026-12-12 adjudication from a Lean fact (`gap_C_const_not_mem_H1`) plus the paper's text, not by a Lean refutation;
program-wide unchanged: 252 declarations of the kernel-heavy transcendence modules rest on nanoda alone.

## What we did
1. **O140 closures (the run's main work).** STATE's step (1) (read the leanchecker second attempts 50088862016,
   50088880776, 50088900527) could not be done: at 16:31Z most of their 128 shards were still queued. Step (2), the
   closure queue: the only rows whose open claims an adjudication had judged CLOSABLE with small estimates were O140
   (three claims, est. 950-1,700 lines) and O125 (est. 1,500-2,500 per reader). `who_closes.sh` found no closure of
   O140's three claims. Written and compiled at the pin, no `sorry`, standard axioms (`#print axioms`):
   - `runs/2026-12-17T1627Z/O/elasticity/WellPosedA.lean` (526 lines, `Closure.ElasticityWellPosedA`):
     `closure_A_exists_unique : type_of% @ReaderA.reading_exists_unique_solution` and
     `closure_A_pairing_indep : type_of% @ReaderA.reading_pairing_indep_extension`.
   - `runs/2026-12-17T1627Z/O/elasticity/WellPosedB.lean` (412 lines, `Closure.ElasticityWellPosedB`):
     `closure_B_exists_unique : type_of% @ReaderB.readingExistsUnique`.
   Method (adjudication sketches 1-3, with one change): a reader's `H¹` pair becomes an element of the frozen ambient
   space `L² × (L²)³` (`ambA`, `ambB`); the bounded form `energyL` of run 2026-12-03T2028Z equals the reader's energy
   pairing on every ambient pair, not only on frozen `H1` elements (`energyL_eq_pairing`); a reader's weak solution
   annihilates the closure of the frozen test jets (`B_weak`, `B_weakB`); the reader's `H¹₀` lies in that closure
   (`ambA_mem_closure`, `ambB_mem_closure`). Existence: `ambientLaxMilgram` on that closure with right side
   `-B(F)` and coercivity from the proved Korn and Poincaré inequalities; the datum F never has to lie in the frozen
   `H1`, so no Meyers–Serrin. Uniqueness: the difference of two solutions lies in the closure and `B(a,a) = 0`, so
   `a = 0`. Independence: `B(u, G − G') = 0`. Reader B goes through `eB : ℝ³ ≃ (Fin 3 → ℝ)` and the bridges
   `frozenH1_H1EltB`, `frozenSameTrace_ClosureTestB`; the first component of reader B's `ClosureTest` had to be kept
   (the existing `closureTestB_frozenZeroTrace` exposes only the gradient), so its construction is re-stated as
   `ambB_mem_closure`. The work took 30 minutes of writing on top of the infrastructure the 2026-12-03 runs proved.
   Manifest line O-elasticity gains both modules; replay **50107719003** dispatched (queued behind the leanchecker
   shards). If it PASSES with COVERAGE 7/10, O140 is DONE (statement level): the other three claims are reader C's
   readings, REFUTED-TEXT in the adjudication.
2. **O83 (isometric immersion), blocker fixed and closed 3/3.** The row said "closures blocked": OpenAI states Theorem A
   with `ContMDiff`/`mfderiv` on the open square as an `Opens` subtype, the readers with `fderiv` on ℝ², and the bridge
   was missing from Mathlib and could not be checked at OpenAI's pin then (the pin environment script came six hours
   later). `runs/2026-12-17T1627Z/O/isometric/OpensBridge.lean` (`Closure.IsometricBridge`): `mfderiv_restrict` (the
   `mfderiv` of `fun y : U => f y` is `fderiv f` for `f` `C^∞` on the open `U`; from `MDifferentiableAt.mfderiv` and
   `chartAt_subtype_val_symm_eventuallyEq`), `contMDiff_restrict`, `ext_smooth`, and `frozen_fderiv` (the frozen
   theorem restated with `fderiv` on the square); standard axioms. `Closure.lean` (`Closure.Isometric`): one generic
   transport along a linear change of coordinates, then `closure_A_reading_theoremA`, `closure_B_readingTheoremA`,
   `closure_C_reading_theorem_A` (both sentences each; reader C's target `Fin 3 → ℝ` with the dot product); they rest
   only on the frozen theorem's `sorry`, which the replay replaces. About 40 minutes. Manifest line O-isometric gains
   both modules; replay **50114137096**. The row's remaining item: the corollary on the metric's Taylor jet at the origin (no Lean statement, scope
   document 334 silent; undisclosed, minor).
3. **O105**: the adjudication's own next step, `COVERAGE_ONLY=1 dispatch.sh O-cooklevin O-cooklevin-bin O-coloring-a
   O-coloring-b`, had never been run; dispatched as **50107855531**.
4. **Closure-queue rows that the per-claim gate never saw (annex LIV).** Of the 68 CLOSURE QUEUE rows, 51 had no
   per-claim Lean gate line on any of their lines in the latest audit (`runs/2026-12-12T0628Z/audit/done_audit.txt`):
   their latest replays predate the gate, and the 2026-12-12 coverage sweeps re-checked DONE rows only. Their "open"
   items are hand-written and two weeks old. Dispatched one coverage-only batch over the 63 lines with readings of
   those families: **50108226397** (queued). `done_audit.py` now flags such rows (`NOTDONE-NOGATE`) and prints the
   dispatch command, so no audit misses them again. Its first run (17:31Z, over every row) lists 43 such rows and one line the batch
   had missed, O-thintree (O63, whose verdict cell does not start with the verdict, so the queue skipped it):
   coverage-only **50116592907**.
5. `who_closes.sh`: its message held `_of` in backticks inside double quotes, so bash ran `_of` as a command and
   showed an empty name on every hit; fixed. Its hits are by claim name across families (O-brenier also has a
   `ReaderB.readingExistsUnique`): the manifest line it names must be checked.

## Measure
O140's Lean coverage: 4/10 on CI → 7/10 expected (all three UNDISCLOSED claims closed; CI pending). O83: 0/3 → 3/3
expected; one "not in Mathlib" blocker of EXTERNAL_BLOCKERS fixed. Closure-queue rows
with a per-claim gate result: 17/68 → up to 68/68 once 50108226397 finishes.

## Next
1. Read 50107719003 (O-elasticity): replay PASSED, COVERAGE 7/10, the two new modules with 0 non-standard axioms, then
   leanchecker; if so write O140 DONE (statement level) and message Alexander only if the protocol asks (a DONE on a
   coverage closure is not a finding).
2. Read 50114137096 (O-isometric): replay PASSED, COVERAGE 3/3, the two modules with 0 non-standard axioms beyond the
   replaced frozen `sorry`; then write O83's verdict (NOT DONE only on the undisclosed flat-jet corollary, unless the
   scope document or index says otherwise: run `family_map.py` for the family first).
3. Read 50107855531 (O105 coverage) and 50108226397 (51 rows): run `done_audit.py` (it finds coverage-only runs
   itself), then per row: closed by the gate → re-check the row's other items; open claims → classify
   (disclosed/undisclosed/refuted/closable) as the 2026-12-12 adjudications did.
4. STATE's step (1), unchanged: the leanchecker second attempts 50088862016, 50088880776, 50088900527.
5. Lead, not checked: O125's reader B reading of Corollary 1.2 was judged "not CLOSABLE" because building the
   harmonic replacement needs existence for the weak Dirichlet problem (Lax–Milgram plus Poincaré), "not in Mathlib";
   the elasticity files now in this repository prove both for the vector case on any bounded domain, and the scalar
   case is simpler. Readers A and C (CLOSABLE, est. 1,500-2,500 lines each) need scaling and gluing of `H¹` functions.
