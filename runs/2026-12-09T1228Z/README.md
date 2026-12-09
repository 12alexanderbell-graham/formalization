# Run 2026-12-09T1228Z

**THE RESULT:** part 2 (the system on AI science it did not produce) and part 3 (what the gates check), on physics. O157 (OpenAI's claimed spontaneous magnetization of the quantum Heisenberg ferromagnet): the last open link, reader C's abstract reading, is closed in Lean as an exact equivalence with the frozen statement, so all three blind readings of Theorem 1.1 are now proved equivalent to OpenAI's Lean statement. O158 (spherical perceptron free energy) started: three blind readings, hostile referee, proof replays, and the one junk route that could inflate the variational value closed in Lean.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **That OpenAI's Heisenberg theorem says what Theorem 1.1 says under any reasonable reading of "the quasi-local algebra"**, not only under the two concrete constructions closed in run 0828Z.
  - `frozen_iff_C : FrozenMain ↔ C_main_Stmt ∧ C_dyn3_Stmt` (`runs/2026-12-09T1228Z/O/heisenbergC/ClosureC.lean`, cold-compiled at OpenAI's pin, standard axioms). Reader C (Haiku) quantified over every C*-algebra with injective compatible unital *-embeddings of the local matrix algebras, dense union and translation automorphisms, and every box-limit dynamics on it.
  - The general piece is `HCompareC`: any two such models are isometrically *-isomorphic, compatibly with embeddings, translations and box dynamics (uniqueness of the completion; spectra, hence norms, are preserved by injective unital *-homs of matrix algebras). `HModelC` makes reader A's operator algebra a reader-C model; `HDynC`/`HDynAutC` prove the frozen Hamiltonian self-adjoint, the finite-volume dynamics isometric, and each `dynamics t` a *-automorphism with inverse `dynamics (-t)` (under the frozen convergence hypothesis).
  - Closures of A and B replayed at the pin: O-heisenberg-ab PASSED incl. leanchecker 4/4 (48294300515). **O157 DONE (statement level):** O-heisenberg-c (48320006627) PASSED match, axioms, nanoda, leanchecker 4/4, coverage COMPLETE (8/8 reading theorems closed; see `validation/EXTERNAL_O.md`, row O157).
- **O158:** OpenAI's Lean proofs of the three perceptron-family theorems replay under two kernels (match 0 differences, standard axioms, nanoda, leanchecker 4/4); the frozen `controlValue` is a true supremum with no reachable Bochner junk (`PJunk.lean`); and **blind reader C's statement implies OpenAI's frozen statement, in Lean** (`ClosureP.frozen_of_C`, `runs/2026-12-09T1228Z/O/perceptron/closure/`), and so does reader B's (`frozen_of_B`), with a reusable fact any Brownian claim needs: increments are independent of the usual augmentation of the natural filtration (`PIndep.lean`).

**Weakest unchecked step:** O157: whether Theorem 1.1 is the classical form of the open problem (m* > 0 / long-range order); not machine-checked, and the published catalogues leave it open too. O158: the frozen ⇒ reader direction (so: is OpenAI's statement as strong as the paper's under other filtrations?) needs invariance of the stochastic-control value under change of filtration (Itô/Girsanov, which Mathlib lacks); non-vacuity of the frozen hypothesis needs Wiener measure, which Mathlib cannot construct.

## Start
- Scheduled run, 12:28Z. Both locks free (run 0828Z released them); took both (8bec4d77), heartbeat with a now-file.
- Environment: repo reachable; `add_repo` not exposed, clone present (shallow, stale local `main` reset to origin/main). Lean 4.35.0 via `start_run.sh`; OpenAI's release cloned at 3344da5; pin environment built (`pin_env.sh`). 2 cores, 7 GB.

## Bottleneck (and what a yes or a no would change)
O157's one open link: reader C's reading quantifies over all abstract models of the quasi-local algebra. Yes: O157 DONE at statement level (every reading closed). No: the exact property of the completion the frozen statement depends on.

## What we did
1. Read O-heisenberg-ab: PASSED incl. leanchecker 4/4.
2. Wave 1 (one Opus worker): `HCompareC`, `HDynC`. Wave 2 (two Opus workers): `HModelC`, `HDynAutC`. Orchestrator: `ClosureC` (statements copied and checked equal to the reading theorems' types by `type_of%`; `C_of_frozen`, `frozen_of_C`, `frozen_of_C_full`, `C_dyn3_of_frozen`, `frozen_iff_C`). Manifest line O-heisenberg-c.
3. O157 post-verdict comparison (verdict was committed in run 0828Z): openquantumproblems.com B18 (Theorem 1.1 matched to the question, proof not checked, no independent assessment found) and a catalogue of the release's mathematical physics (no error reported; summarizes the claim as "positive-temperature", which matches the paper's "every sufficiently low positive temperature"). Nobody reported an error; nobody replayed the Lean; both leave the long-range-order equivalence open, as our referee did.
4. O158 (family 222): bare replay lines O-perceptron, O-isingfin, O-sphfield (all PASSED incl. leanchecker 4/4); brief and excerpt committed first; readers A (Opus), B (Sonnet), C (Haiku) committed alone (de38811e); hostile referee (`O/perceptron/REFEREE.md`): frozen statement matches Theorem 1.1 with named caveats; `PJunk` (Opus worker) closes the junk route the referee named; then five Opus workers built `PIndep`, `PTrialC`, `PPressureC`, `PClosureC` (`frozen_of_C`), `PClosureB` (`frozen_of_B`). Lines O-perceptron-junk, O-perceptron-indep, O-perceptron-c, O-perceptron-b.
5. CI repair (annex LIV): O-ostmann-complete's leanchecker shards (803 modules each) timed out in both attempts; the first attempt's leanchecker processes survived its step timeout and ran on during the second (log: "905/803 modules"). The second attempt now kills them and resumes (`LC_RESUME`), checking only modules the first attempt did not finish without failure; tested on a stub. O-ostmann-complete re-dispatched (48318188013).
6. Annex LIV: `scripts/external/mk_module.sh` (one-module cold build with a full axioms report); PROMPT working note (abstract-model readings: concrete model + generic comparison; flock for readers sharing the session; non-vacuity resting on mathematics outside Mathlib).

## Measure
- O157: readings closed 2 → 3 of 3 (all equivalences). About 1,500 new lines of Lean in five closure modules, no `sorry`, standard axioms.
- O158: 3 readings, referee, 3 proof replays PASSED incl. leanchecker 4/4, closure directions C ⇒ frozen and B ⇒ frozen proved (seven modules, about 1,750 lines).
- Earlier experiment (run 0828Z note): readers compiled with `-DautoImplicit=false` (yes, the brief said so, no reader failed on it); the first closure of the new family proved the junk/coercion lemma first (yes, `PJunk`).

## Next
- Read the O158 leanchecker shards (48313949674) and O-perceptron-junk (48317796910).
- Read O-perceptron-b's leanchecker shards (48325710570; replay PASSED; O-perceptron-c, -junk, -indep PASSED incl. leanchecker 4/4). Auditor run 1428Z (under this run's locks) said it was working on reader B ⇒ frozen: compare with `PClosureB.lean` (8940ec11) and keep one. O158: reader A ⇒ frozen needs lemma L1 (augmentation invariance); every frozen ⇒ reader direction is blocked on stochastic calculus (EXTERNAL_BLOCKERS). Then combine the three readings into one `Readings.Perceptron` module for the coverage check.
- Read O-ostmann-complete (48318188013) with the resumed second attempt.

## End
- Message to Alexander (L.2, major result): O157 DONE; O158 progress.
- `EXTERNAL_LOCK` and `LOCK` released at the final commit; heartbeat stopped.
