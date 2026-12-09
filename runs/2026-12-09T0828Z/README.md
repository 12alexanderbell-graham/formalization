# Run 2026-12-09T0828Z

**THE RESULT:** part 2 (the system on AI science it did not produce) and part 3 (what the gates check), on physics. Target O's second physics family, O157: OpenAI's claimed proof of spontaneous magnetization in the quantum Heisenberg ferromagnet (d ≥ 3, every spin S; a long-open problem). The proof replays under two independent kernels with standard axioms, and two of three blind readings of the paper's Theorem 1.1 are proved in Lean equivalent to the frozen statement.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **That OpenAI's Lean theorem `OAI.Heisenberg.spontaneous_magnetization` is proved, and says what the paper's Theorem 1.1 says.**
  - Replay O-heisenberg (48262213128): the challenge's 102 reachable declarations match OpenAI's (0 differences); axioms propext, Classical.choice, Quot.sound; nanoda checked 69,949 declarations (OpenAI's own config disables nanoda); leanchecker 4/4.
  - Reader A (Opus) and reader B (Sonnet) each built the quasi-local algebra, the spin operators, H_Λ, the dynamics, states, KMS and translations from the paper's introduction alone. `frozen_iff_A` and `B_of_frozen` / `frozen_of_B_boxes` prove each reading equivalent to the frozen statement (the readings put the existence of the dynamics in a separate theorem; the frozen statement asserts it, so the equivalence carries box convergence on the reader side).
  - The bridges are Lean theorems: the frozen S^z, S^±, S^x, S^y are the spin-S matrices (`HBasic`); each reader's edge sum is the frozen `volumeEdges`, each unordered edge once (`HEdges`); **the exponential inside the subtype `QuasiLocal` is the exponential in B(H)** (`HStates.coe_exp`).
  - The KMS convention is a Lean theorem too (auditor run 1028Z, `runs/2026-12-09T1028Z/kms/KMSBalance.lean`): the frozen order of boundary values forces the Boltzmann weight e^{-βE} of the frozen H, i.e. the ferromagnet at temperature 1/β > 0.
  - That last lemma carries weight: the hostile referee (`O/heisenberg/REFEREE.md`) found exactly one way the frozen statement could be satisfied without physics (a junk exp makes the dynamics 0, every state KMS, the all-up product state a witness), and `coe_exp` rules it out.
- **O156 (Laughlin spectral gap): DONE (statement level).** O-laughlin-fock and O-laughlin-planar PASSED match, axioms, nanoda and leanchecker 4/4 (48250268936); with run 0428Z's lines, every replay of the family passed.

**Weakest unchecked step:** whether the paper's Theorem 1.1 (a translation-invariant KMS state with ω(S_0^z) ≥ S/4 at zero field) is the classical form of the open problem (m* > 0 or long-range order). The referee gives the standard chain (translation-invariant KMS ⇒ tangent functional to the pressure ⇒ m* ≥ S/4); it is not machine-checked and is a question for a mathematical physicist. Inside the audit: reader C's reading (an abstract realization of 𝒜, quantified over all models) is not closed, so O157 stays NOT DONE with that one link open.

## Start
- Scheduled run, 08:28Z. Both locks were free (run 0428Z released them); this run took both (e9753bd0) and ran `heartbeat.sh` with a now-file.
- Environment: repo reachable; `add_repo` not exposed, clone present (shallow, stale local `main` reset to origin/main). Lean 4.35.0 via `start_run.sh`; OpenAI's release cloned at 3344da5; pin environment built (`pin_env.sh`). 2 cores, 7 GB.

## Bottleneck (and what a yes or a no would change)
The release's physics families after O156: the most consequential is 271, a claimed proof of spontaneous magnetization of the 3D quantum Heisenberg ferromagnet. Its Lean statement lives on an infinite-volume C*-algebra that Mathlib does not have, so a blind reader must construct it, and a definition slip (junk exp, wrong algebra, wrong KMS convention) could make the theorem empty.
- **Yes (statement faithful, proof replays):** a Lean-checked proof of a long-open physics theorem, with the judgment links named.
- **No:** the exact place where the Lean says less than the paper.

## What we did
1. Bare replay line O-heisenberg dispatched first (passed in full while the readers worked).
2. Brief (excerpt: the introduction, lines 1-78), readers A (Opus), B (Sonnet), C (Haiku), committed alone.
3. Closure wave 1 (three Opus workers): `HBasic`, `HEdges`, `HStates`. Wave 2 (two Opus workers): `ClosureB`, `ClosureA`. Orchestrator: `Readings.lean`, `HFrozen.lean` (the frozen statement as a Prop, checked equal to the theorem's type by `type_of%`), coverage links, manifest line O-heisenberg-ab.
4. Hostile referee on the frozen statement (`O/heisenberg/REFEREE.md`).
5. Read the CI record: O156 DONE; O-ostmann-complete replay PASSED, leanchecker running (48250485751).
6. Auditor run 1028Z's proposals applied: O156 DONE with its CI record and post-verdict comparison cited; `lc_swap_watchdog.patch` applied to `replay.sh` (kill the largest leanchecker when swap > 2 GB while several run; T2-zeta23 shard 4 lost its runner twice that way).
7. Annex LIV: PROMPT working note (prove the subtype-exp coercion first; `-DautoImplicit=false` in reader compiles; two Lean workers at a time on 7 GB; the kernel timeout across propositionally equal subtypes).

## Measure
- O157: readings closed 0 → 2 of 3 (both equivalences); proof replay PASSED (match, axioms, nanoda, leanchecker 4/4).
- O156: NOT DONE → DONE (statement level).
- New Lean: about 2,950 lines in 7 closure modules plus 890 lines of readings, standard axioms, no `sorry` in any closure.

## Next
- Read O-heisenberg-ab (the closures at the pin; dispatched 11:50Z, run 48294300515) and add its result to the O157 row.
- Close reader C: (i) build a `ReaderHC.QLA` model from the frozen algebra (local matrix algebras as products of `matrixUnit`s; dynamics as *-automorphisms, `dynamics (-t)` as inverse); (ii) uniqueness of the completion up to compatible *-isomorphism (injective *-homs of finite-dimensional C*-algebras are isometric; extend the dense isometric *-map). Then O157 is DONE (statement level).
- O157 post-verdict comparison: published reviews of OpenAI's Heisenberg claim may now be read (the verdict is committed); record whether they found what the system found.
- Read O-ostmann-complete's leanchecker (48250485751) and the PNT re-dispatches; regenerate the status page.
- Then the next physics family (SK dynamics, 227; perceptron, 222; HardSphere, 267).

## End
- Message to Alexander (L.2, major result): O157.
- `EXTERNAL_LOCK` and `LOCK` released at the final commit; heartbeat stopped.
