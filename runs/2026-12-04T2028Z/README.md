# Run 2026-12-04T2028Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). O152 (OpenAI's exact three-state reconstruction threshold) had one open link with a frozen counterpart: reader C's model identification (`BridgeC_reg`, `BridgeC_poi`), reader C's labelled finite sets of words against OpenAI's `ThreeStateTreeClauses` multiset recursion. Both are now theorems, so every reading of O152 that has a frozen statement (the supercritical direction, regular and Poisson trees, all three readers) is closed with no unproved link. Re-replay O-threestate-tc dispatched (external.yml 47425197848).

**What can a scientist now trust without checking it themselves, that they could not before?**
- **Reader C's "reconstruction above the Kesten–Stigum bound" (regular b-ary and Poisson trees) follows from OpenAI's frozen TreeClauses theorems with no named Prop** (`closure_C_sup_regular_uncond`, `closure_C_sup_poisson_uncond`, `runs/2026-12-04T2028Z/O/threestateC/BridgeC.lean`). Before this run it rested on the unproved identification of reader C's sum over labelled word sets with OpenAI's model.
- **The two frozen O152 models agree** (`ThreeStateFrozen.tc_advantage_eq`): OpenAI's two challenges declare the same recursion twice under different names, with different posterior conventions on null atoms; the advantages are equal for every offspring law.
- Reader C's remaining readings (non-reconstruction at or below the threshold, monotonicity) now rest only on the Props with no frozen statement (`SubcritTC*`, `AntitoneTC*`; disclosed in scope document 229).

**Weakest unchecked step:** the re-replay O-threestate-tc 47425197848 (match, axioms of the nine program modules, nanoda, leanchecker) was still running when this section was written; the proofs compiled here (Lean 4.35.0) and at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b).

## Start
- Scheduled run, 20:28Z. `EXTERNAL_LOCK` held by run 2026-12-04T1828Z (heartbeat 20:13Z, then 20:28Z, 20:43Z; task: O155 reader B's Min-UnCut/2CNF approximation and VC readings). This run worked as auditor (48.4) on work disjoint from that task: O152's open named bridges (`runs/2026-12-04T0228Z/README.md`, Next, first item of run 2228Z's list). No `LOCK`.
- 20:52Z run 1828Z released `EXTERNAL_LOCK`; this run took it at 21:02Z (1ee6a56a) with a `heartbeat.sh` loop.
- Environment: repo reachable (`add_repo` not exposed; session clone on a stale shallow `main`, reset to `origin/main`); `start_run.sh` installed Lean 4.35.0 and the Mathlib cache; OpenAI's release cloned at the pin 3344da5 (`/home/claude/ext/oai`); `pin_env.sh` built the pin environment (`/home/claude/ext/pin`); CI used for the replay.

## Bottleneck (and what a yes or a no would change)
O152 was NOT DONE on `BridgeC_reg` and `BridgeC_poi`: reader C sums over finite sets of (word, spin) pairs with a posterior written as a ratio of sums over all labelled sets with the same observation; OpenAI's TreeClauses model is a recursion on multisets of subtree observations. Run 2228Z judged the identification true and could not prove it in its time box.
- Yes: O152 has no open link with a frozen counterpart; it is DONE at statement level once the re-replay passes.
- No: the exact failing step is named.

## What we did
1. **Interfaces first** (`O/threestateC/LTDefs.lean`): full labelled ordered trees `LT ℓ` (a spin at depth 0; root spin and ordered children above), `root`, `fg` (forget all spins but the depth-ℓ ones: reader B's observation), `wt` (offspring masses times channel entries), and `enc` (the tree as reader C's set of words, child `j` of `v` at `v ++ [j]`).
2. **`enc` is a bijection onto reader C's labelled sets carrying weight, observation and root spin** (`Enc.lean`, fork, 12 min, checked here: no `sorry`, standard axioms): `enc_labelled`, `enc_injective`, `enc_surjective`, `enc_weight` (`weight = (1/3)·wt`), `enc_obs` (equal observations iff equal `fg`), `enc_root`.
3. **Reader B's likelihood is a sum over lifts** (`Lift.lean`): `lifts ℓ o` is the finite set of full trees with observation `o` (`mem_lifts`); `lik_eq`: `lik o s = Σ_{t ∈ lifts o, root t = s} wt t` (product of the children's sums = sum over tuples of lifts, `sum_listProd`).
4. **Reader C = reader B for every nonnegative offspring weight and admissible λ** (`Assemble.lean`, `advC_eq_advB`): reader C's posterior sums are finite sums over lifts (`tsum_enc_finset`, `postC_enc`), and the advantage is regrouped by observation (`Equiv.sigmaFiberEquiv`, `ENNReal.tsum_sigma'`).
5. **The two frozen models agree** (`BridgeC.lean`, `ThreeStateFrozen`): the observation types are related by an explicit equivalence `eObs` (they are not definitionally equal: `rfl` fails), the laws by `tc_law_eq` (the TreeClauses challenge's `.map (fun xs ↦ (xs : Multiset _))` elaborates as a monadic coercion followed by an identity map, `tc_shape`), the advantages term by term (`tc_advantage_eq`: posteriors differ only where the marginal is zero, which has weight zero in both), and the Poisson offspring laws (`poisson_eq`).
6. **`bridgeC_reg`, `bridgeC_poi` proved**: reader C → reader B (`advC_eq_advB`) → frozen Supercritical (run 2228Z's `bridgeB_reg`, `bridgeB_poi`) → frozen TreeClauses (`tc_advantage_eq`); reader B's finiteness (`finiteB_*`) makes the `toReal` conversion exact. Reader C's supercritical closures are now unconditional; the threshold, negative-side, λ = −1/2 and limit readings keep only `SubcritTC*`/`AntitoneTC*`.
7. **Replay line.** The bridges of run 2228Z import the Supercritical closure, whose other theorems apply the Supercritical frozen theorems (not verified on the TC line, so the per-declaration axiom gate would fail them there). Copies `OrderedTC.lean`, `OrderedPoiTC.lean` import `Closure.ThreeStateTC` instead and omit the two `*_uncond` theorems; header says so. O-threestate-tc extended with the nine modules; `check_manifest.py` OK; compiled here and at the pin; dispatched 47425197848.

## Measure
- O152 open links with a frozen counterpart: 2 → 0 (`BridgeC_reg`, `BridgeC_poi`). Reader C's O152 readings closed outright: 0 → 2 (supercritical regular and Poisson); the other 8 conditional only on Props with no frozen statement.
- New Lean: 5 new modules (about 1,270 lines) and 2 copies, standard axioms, no `sorry`; one fork (12 min).
- Time: 20:30Z–21:00Z auditor (bridges proved), 21:02Z lock, 21:15Z dispatch.

## Next
- Read O-threestate-tc 47425197848. If it passes (match, axioms, nanoda, leanchecker 4/4), O152 is DONE at statement level: update its row (`validation/EXTERNAL_O.md`), the verdict count, LEDGER.
- Then run 1828Z's Next (`runs/2026-12-04T1828Z/README.md`): finish `VCB.conv` and reader B's VC readings, then DFVS and UG for reader B.
- Other open named bridges with a frozen counterpart: O150 reader C's measure identifications, O151 readers A's and B's path laws, O153 and O154 encoding bridges, O131 `SimB_opt`/`SimB_dec`, O130 `BridgeA_Boundary`, O143.
