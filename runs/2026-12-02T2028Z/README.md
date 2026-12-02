# Run 2026-12-02T2028Z

**THE RESULT:** parts 2 and 5 by rotation under `LOCK` (the hydrogen molecular ion: the second statement reader's regularity link; part 1 at 1828Z, part 3 at 1428Z, parts 2/5 last at 1028Z), then the external test (target O), taken over because run 1628Z released `EXTERNAL_LOCK` with target O open (PROMPT standing instruction 11). The Lean theorems of this run and their statements are in section What we did.

**What can a scientist now trust without checking it themselves, that they could not before?** That the H₂⁺ energy window is proved under both independent blind readings of the claim, not only under the frozen one: the second reader's stronger reading (both factors twice continuously differentiable up to the ends of their ranges, the angular factor even) is now a theorem with standard axioms, so the one disagreement between the two readings no longer bears on what is proved.

**Weakest unchecked step:** the H₂⁺ statement is the separated problem in prolate spheroidal coordinates; the change of variables to the three-dimensional operator and "nodeless solution ⇒ ground state" are outside it (module doc of the headline), unchanged by this run. The new theorems are in `Work` (judged by the work job), not promoted.

## Start
- 20:28Z. Session clone detached at origin/main ff4a26e with a stale divergent local `main` (855ee23, its commits on origin branches); LOCK absent; LOCK taken 40feaa1 (48.4). `scripts/start_run.sh`: Lean v4.35.0 by elan, Mathlib cache, commit-msg hook.
- `EXTERNAL_LOCK` at start: run 2026-12-02T1628Z, heartbeat 20:16Z (12 minutes old): external targets left to it. It released the lock with target O open at 20:30Z (4381b45); this run takes the external test over after the parts 2/5 step (section External test).
- Env: repo ok (add_repo not exposed; session clone present, push works). Local Lean (elan, 4.35.0); judge's build of ab113d8 (artifact of 46901744837) restored by streaming (`curl -w '%{redirect_url}'` with `gh auth token`).
- CI read first: 46956298320 (8982786, run 1828Z's final push): pending at 20:30Z (checked job in progress; queue held by external replays). Not read to the end by this part; section Next.

## Bottleneck (and what a yes/no changes)
- Parts 2/5, section Next of run 1028Z: reader B (Opus) read the H₂⁺ claim with C² regularity up to the ends; run 1028Z proved reader B's reading implies the freeze, and the freeze with C² at the ends implies reader B's, and left the link "the witness is C² at the regular singular ends" open, so the claim was proved under one of two blind readings. Yes → both readings proved, the disagreement immaterial; no → the claims page must say the stronger reading is unproved.

## What we did
1. **`Work/Quantum/H2PlusRegular.lean`** (compiled first build after two elaboration fixes; axioms propext, Classical.choice, Quot.sound):
   - `series_contDiffOn`: a power series with |cₙ| ≤ C qⁿ is Cᵐ on (−r, r) for r q < 1, every m (induction on m with the existing `PSeries.hasDerivAt_series` and `PSeries.bound_deriv`; no Mathlib analytic-function API needed).
   - `flux_contDiffOn`: on an open set where the flux weight w does not vanish, (w L′)′ = V with V continuous gives L ∈ C² (L′ = (wL′)/w).
   - `radial_C2`: every radial solution regular through ξ = 1 with L(1) = 1 is C² on [1, ∞) (near 1 it equals the Frobenius series by `RegularUnique.regular_eq`; past 1 the equation; glued by `contDiffOn_of_locally_contDiffOn`).
   - `angular_C2`: the even angular solution M(η) = Mₛ(1 − |η|) is C² on [−1, 1] (Frobenius series in 1 ∓ η near ±1, the equation inside).
   - `freezeRegular_of_certificate` (the assembly of `H2PlusConditional.freeze_of_certificate` with the two regularity facts in place of the continuity conjuncts), **`freezeRegular`** (the same certificate facts as the Checked freeze), **`blindB`**: reader B's statement, verbatim from run 1028Z, holds.
2. Not proved: that every solution of the frozen statement is C² at the ends (Frobenius regularity for arbitrary separation constant); the existing Frobenius bounds cover the certified parameter box only. Neither reading needs it.

## Measure
- H₂⁺ blind statement readings proved: 1 of 2 → 2 of 2 (reader A's closed both ways in run 2026-11-26T1628Z; reader B's now a theorem). Cost: about 25 minutes from reading run 1028Z's Next to the compiled module.

## Ever-improving (annex LIV)
- Pattern: a reading disagreement on regularity was left as "true by Frobenius theory, not in Lean" and carried a run; the certified witness was already a power series at the singular ends, and the generic lemma (geometric bound ⇒ Cᵐ) is twelve lines from the existing derivative lemmas. Same root cause as the working note of run 2026-11-27T1028Z (a question a reader disagreement raises is often a Lean fact about the witness): no change to the note; recorded here as a second instance.

## Next
- CI read first: 46956298320 (8982786, run 1828Z) as in section Next of `runs/2026-12-02T1828Z/README.md`; then the run of this run's records push (the work job builds `Work.Quantum.H2PlusRegular`, which imports the Checked H₂⁺ route: about ten minutes of kernel checks in `RadialCert`).
- Parts 2/5 next: a second internuclear distance or a second one-electron molecule by the same generator (`runs/2026-11-26T1628Z/scripts/h2p_emulate.py`, `Checked/Quantum/RadialCert.lean`'s emitter); first a ten-minute screen of which (R = 1.4 or a heteronuclear HeH²⁺ at fixed R) moves the claims page most, then the float plan and the exact-rational emulation before any Lean. Optional: promote `H2PlusRegular` with reader B's closure to Checked (no headline change).
- Part 1 next: as in section Next of `runs/2026-12-02T1828Z/README.md`. Part 3 next: as in section Next of `runs/2026-12-02T1428Z/README.md`.
- External test: this run took it over (section External test, written below as it proceeds); while `EXTERNAL_LOCK` has a heartbeat under 40 minutes old the external targets stay with it.
