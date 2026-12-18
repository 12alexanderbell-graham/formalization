# Run 2026-12-18T0827Z (scheduled; lock holder from 08:35Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O.

**What a scientist can now trust without checking, that they could not before:** for OpenAI's three-state reconstruction paper (O152), exactly which part of its main theorem is machine-checked and which is not, as a Lean fact rather than a prose reading of a scope document. OpenAI's library proves the exact threshold only on a region; every one of our 16 blind readings of the paper's claims now follows in Lean from one proposition, non-reconstruction on the region the library leaves out, and that region is nonempty for every branching number b ≥ 3 and d > 2 and contains the paper's own "in particular" case (proper 3-colourings at branching four).

**Weakest unchecked step:** the 252 declarations of the five kernel-heavy OpenAI lines checked by one kernel only (nanoda); unchanged.

Environment: repository reachable (the scheduled prompt's `add_repo` tool was not in this session; the clone was in place, shallow, on a detached HEAD: unshallowed and fast-forwarded, nothing on the remote rewritten); local Lean 4.35.0 (elan); pin environment (Lean 4.34.1, Mathlib d13f23b) rebuilt at `/home/claude/pin_oai` from `runs/2026-11-26T1529Z/S/env/`; CI working. openai/math read only through our CI build artifacts (`fetch_build.sh`, `lib_probe.sh`).

## What we did

1. **O152: the library's non-reconstruction is proved only on a region** (STATE step 1). `lib_probe.sh` on the O-threestate-sup build (34 modules) shows the threshold as `regular_threshold_in_proved_region` / `poisson_threshold_in_proved_region` (hypothesis: `dλ² > 1 ∨ λ ≥ 0 ∨ d|λ| ≤ 1 ∨ 4dλ² ≤ 1`), outright only for `b = 2` (`binary_exact_threshold`) and `d ≤ 2` (`poisson_le_two_exact_threshold`). Every open O152 reading quantifies over every admissible λ, so none closes from the library. Proved instead (`O/threestate/Gap.lean`, `Closure.ThreeStateGap`, at the pin against the build, standard axioms; the library's region theorems themselves use standard axioms only):
   - `subcritReg_iff_gap`, `subcritPoi_iff_gap`: the hypotheses `SubcritReg`, `SubcritPoi` (word for word the named Props of `runs/2026-12-03T2228Z/O/threestate/closure/ClosureSup.lean`, on which every O152 closure of the non-reconstruction direction rests) are equivalent to non-reconstruction on the gap alone: `GapReg` (`b ≥ 3, λ < 0, b|λ| > 1, 4bλ² > 1, bλ² ≤ 1`) and `GapPoi` (same with `d > 2`).
   - `gapReg_nonempty` (`λ = −1/2` for `b = 3`, `λ = −1/√b` for `b ≥ 4`), `gapPoi_nonempty` (`d > 2`), `gapReg_empty_two`, `gapPoi_empty_le_two`.
   - `three_coloring_in_gapReg`, `three_coloring_in_gapPoi`: the manuscript's "the three-coloring channel λ = −1/2 is non-reconstructible at branching parameter four in both models" is in the gap: no theorem of the import closure proves it.
2. **All 16 open readings proved from `GapReg`/`GapPoi`** (`O/threestate/GapClosure.lean`, `Closure.ThreeStateGapClosure`): reader A's threshold and negative side (4), reader B's threshold, negative side and three-colouring (6), reader C's (6, through `advC_eq_advB` and B's model). The 2026-12-03/04 bridges are reused as copies whose imports point at the library instead of the comparator challenge (`SupL`, `OrderedL`, `OrderedPoiL`, `LTDefsL`, `EncL`, `LiftL`, `AssembleL`; first line of each names its source), so the chain reader ⇒ library model ⇒ `GapReg` is one Lean environment. Every module compiled at the pin on the first try; `#print axioms`: propext, Classical.choice, Quot.sound. Manifest line **O-threestate-lib**; replay **50259211216** dispatched (the coverage gate should list the 16 as CONDITIONAL, not closed).
   - Verdict unchanged: **O152 NOT DONE**, the remaining gap disclosed (scope document 229). Not a finding under the EXTERNAL_O rules (disclosed), so no message. What changed: the gap was "non-reconstruction is outside the Lean"; it is now one Lean proposition on an explicit region, and the paper's highlighted case is shown to lie in it.
3. **O122 library searched** (STATE step 4; O-freeising build, 900 modules): no every-input equivariance theorem. Pointwise-equivariant pieces exist (`decodeArray_relabel`, `WienerSampler.array_relabel`, `vertexSampler_relabel`, `uniformObservation_relabel`), but the innovation and posterior steps are equivariant only almost surely (`innovationMap_relabel_ae`, `continuousField_array_relabel_ae`), and `IsFactorOfIID` is `∀ g, ∀ᵐ U, …`. The three pointwise readings stay without a Lean statement. `lib_search_queue.py`: one row unsearched (O55; its build, O-kadisonkastler in 50243690527, was still building at 08:55Z).
4. **Annex LIV: `scripts/external/lib_hedge_scan.sh`** (cause and experiment below).

## Annex LIV

- **Cause.** O152's library had said in its declaration names (`*_in_proved_region`) that it proves the manuscript's main theorem only on a region; two weeks of rows said "non-reconstruction is outside the challenge", and the plan of run 0627Z expected the region theorems to close readings "where the ranges cover the readers' λ" (they cannot: the readings quantify over every λ). Nothing in the pipeline read the names of a library's declarations for hedges.
- **Fix.** `lib_hedge_scan.sh '<Mod>'` (with `PIN`, `ART` as `lib_probe.sh`) lists every declaration of the outside project whose last name component contains a hedge word (`proved`, `hypothes`, `assumption`, `assuming`, `conjectur`, `cited`, `provisional`, `heuristic`, `unproved`, `axiom`, `sorry`; `HEDGE_WORDS` overrides) with its kind, and every theorem with a hypothesis whose head constant is such a declaration (CONDITIONAL). Positive control: on O-threestate-sup it prints exactly the four `*_in_proved_region` theorems; on O-freeising (900 modules) nothing. `region`, `restrict`, `conditional`, `partial`, `admit` were dropped after the first runs: as mathematical words they made O-freeising and O-planarl1 print dozens of false hits.
- **Experiment.** `hedge/scan_all.sh` ran it over the unexpired builds of 16 lines (`hedge/scan.txt`). Next runs: read each hit against the family's manuscript and scope document (a hedge the scope document does not disclose is an undisclosed coverage gap; a disclosed one gives the exact residual to state in Lean, as `Gap.lean` does); count how many hits are real hedges versus mathematical words, and drop or add words accordingly.

## CI

- O-threestate-lib **50259211216**: dispatched 08:40Z; see STATE for the reading.

## Measure

O152: open readings reduced from "rest on non-reconstruction, outside the Lean" to one explicit Lean proposition (16 of 16, three readers, standard axioms locally); the paper's "in particular" case shown, in Lean, to lie outside what the library proves. Library-search queue: 2 → 1 unsearched rows (O122 searched). A new gate (hedged names) with its positive control.

## Next

STATE's numbered next steps.
