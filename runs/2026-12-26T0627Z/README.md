# Run 2026-12-26T0627Z

Scheduled. No `LOCK` or `EXTERNAL_LOCK` at the start (run 0427Z released `LOCK`); this run took `LOCK` at 06:33Z
(heartbeat by `scripts/external/heartbeat.sh`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface reader B): the last step of the universe route (moving the
two claims from universe 0 to every universe): its INTEGRAL half is compiled (`UnivTateBTransport.integral_transport`),
after the kernel memory kill of run 0427Z was taken apart; the rational half and the final assembly remain.

**What a scientist can now trust without checking, that they could not before:** reader B's INTEGRAL Tate claim
moves along any identification `(Φ, Ψ, β)` of its data between a universe-0 surface and a universe-`u` one
(**`UnivTateBTransport.integral_transport`**, with `clZ_comm`; local compile at OpenAI's pin, kernel included,
standard axioms); with run 0427Z's `phi`, `psi`, `psi_cl`, `psi_gal` this is the whole integral transport, so only its
application (`integral_lift`, then `closure_B_integral_univ`) is left for the integral claim. New machine-checked tool: **`TateClaimTransportPi.integral_iff`, `rational_iff`** (Mathlib only, local compile at
OpenAI's pin, standard axioms): the transport of both Tate claims stated at the shape of reader B's `Tl` (a submodule
of a product of groups); instantiated at reader B, its `clZ` is reader B's `clZ` up to one cheap kernel `rfl`
(`bisect/B.lean`), where run 0027Z's `TateClaimTransport.clZ` was a kernel memory kill.

**Weakest unchecked step behind it:** the rational transport (the same method, not yet done: the `AddCommGroup` of
`ℚ_ℓ ⊗[ℤ_ℓ] Tl` is a second instance path), then compiling `integral_lift` and `closure_B_integral_univ` against
run 0427Z's `UnivTateBAssembly` (not in the fetched build), then CI.

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head, stale local `main`; `add_repo` is not a tool of this session;
`git checkout -B main origin/main`, then `start_run.sh`). Lean: elan by `start_run.sh`. Pin environment
`/home/claude/ext/pin` by `pin_env.sh` from the toolchain and manifest of openai/math at 25d68c071 (blobless clone).
O-tatediv-b build of run 51879552691 fetched (`fetch_build.sh`, 1025 MB): it already holds `Readings.TateB` and
`Closure.TateClaimTransport`, enough for every test of this run (each imports only those two and Mathlib, about two
minutes per compile). 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51890965103** (1f009301, run 0227Z's seven modules), job 160432272921: `UnivTlEquiv` 9 declarations,
   `UnivTateBConst` 6, `UnivTateBFunctor` 12, `UnivTateBInv` 9, `UnivTateBId` 17, `UnivTateBIsoH` 11, `UnivXbarLift` 16,
   every module 0 non-standard at the pin (and every earlier module), **`COVERAGE 0/2`** (UNIVERSE-SPECIALIZED, 82
   environments merged), as expected; exit 1 is the coverage-only not-closed exit.
2. **51889934449** (573d53d1), job 160428963343, read at the end of the run: no module with a non-standard axiom,
   **`COVERAGE 0/2`**, as expected. **51908475208** (d6e90033, run 0427Z's `UnivTateBDeltaPull`, `UnivTateBAssembly`)
   and this run's **51918669235** (06b0a687): still running at the end of this run.

## Work (`O/tate/universe/`, tests in `bisect/`, every test imports `Readings.TateB` and at most the new tool)

1. **Cause of run 0427Z's kill, first half.** `TateClaimTransport` takes an abstract `[AddCommGroup T] [Module R T]`, so
   at reader B's `Tl` its `clZ` spells the monoid of `Tl` as `AddCommGroup.toAddCommMonoid Submodule.addCommGroup`;
   reader B's `clZ` (instance search on the concrete submodule) has `Submodule.addCommMonoid (Pi.addCommMonoid …)`
   (`runs/2026-12-26T0427Z/O/tate/universe/bisect/T4_out.txt`, read this run). Equal, but the kernel compares them by
   unfolding reader B's `Ext` groups. Proving the transport directly in reader B's terms does not help: **`bisect/A.lean`**,
   `clZ (a ⊗ₜ x) = a • cl x` by `simp only [ReaderTateB.clZ, LinearMap.liftBaseChange_tmul]; rfl`, passes with
   `debug.skipKernelTC` and is killed without (5.2 GB and climbing at 2 min).
2. **`ClaimTransportPi.lean` (`Closure.TateClaimTransportPi`), compiled, standard axioms** (`axioms.txt`): the same
   lemmas with `T` a submodule `p` of `∀ n, E n` over a VARIABLE family `E`; instance search then produces reader B's
   spelling. **`bisect/B.lean`:** `ReaderTateB.clZ f K ℓ hℓ = TateClaimTransportPi.clZ (ReaderTateB.cl f K ℓ hℓ)` by
   `rfl`, kernel included, at every universe: passes at once.
3. **The second half, located but not removed.** `Transport.lean` (`Closure.UnivTateBTransport`, integral and rational
   transport through the new tool) is still killed. Bisection, every line a separate compile with progress markers:
   - **one object** (both sides the same reader-B surface): `clZ_comm` instantiated passes (`G.lean`, universe 0);
     every instance and type of the instantiation, one at a time by `rfl`, at universe 0 and at `u`
     (`E.lean`, `F.lean`, `H.lean`: monoid, module, `≃ₗ` type, `AddZeroClass`, `Pic →+ Tl`, `cl` as that type): pass;
   - **two different objects** (`X₀`, `X₁`, even both at universe 0): `clZ_comm … Φ` passes (`M3.lean`), `clZ_comm …
     Φ Ψ` is killed (`J.lean` a5, `C3.lean`), also with `Ψ` typed by the tool's own spelling (`P.lean`) and as a
     direct `exact` (`Q.lean`); with `skipKernelTC` it passes (`K.lean`); so it is the KERNEL;
   - yet each piece of that application passes alone at two objects: the `≃ₗ` type (`L.lean` b5), `Ψ x` through the
     tool (`R.lean`), `Φ ⊗ ℤ_ℓ`, the `hcl` proposition, `Ψ (clZ₀ t)` through the tool (`U.lean` u1–u3).
   - Rewriting with the two identifications first, then `exact` (`T.lean`, the current `Transport.lean`): no kill, but
     the elaborator times out on the `exact` (200 000 heartbeats; `T_out.txt`), killed for memory at 2 000 000; the
     rational identification `ReaderTateB.clQ = TateClaimTransportPi.clQ` times out by `rfl` in the elaborator (the
     `AddCommGroup` of `ℚ_ℓ ⊗[ℤ_ℓ] Tl` that `toIntLinearMap` needs is a second instance path, not yet printed).
   So the remaining cost appears only when ONE application mentions two different reader-B `Tl`'s; it is not any single
   identification. Not understood.
4. **The fix, compiled.** `W.lean`: a ONE-object general lemma (`tmul : clZ cl (a ⊗ₜ x) = a • cl x` at the shape
   of `Tl`) instantiated as its own theorem at one reader-B object (`s1`) passes the kernel at once, where the same
   statement proved in reader B's own terms was killed (`A.lean`). So: every fact about one object is a separate
   theorem instantiated from a general lemma; every statement about two objects is proved only by REWRITING with those
   theorems, `Ψ`'s linearity and the hypotheses. **`Transport.lean` (`Closure.UnivTateBTransport`): `tmul`,
   `clZ_tmul`, `clZ_comm`, `integral_transport`**, local compile at the pin, kernel included, standard axioms
   (`axioms_transport.txt`; `X.lean` is the marker copy). `rational_transport` is not in it yet.
5. **Rational half, drafted, NOT compiled** (`Transport_rational_draft.lean`, markers `bisect/Z.lean`, output
   `bisect/rational_draft_out.txt`): `tmulQ` and its one-object instance `clQ_tmul` compile (`bisect/Y.lean`, with
   `maxHeartbeats 800000`), and so do the `zero` and `tmul` cases of `clQ_comm` and `gal_comm_bc`; their `add` cases
   time out in the ELABORATOR (200 000 heartbeats) with `map_add` and with `LinearMap.map_add`/`LinearEquiv.map_add`:
   the additive structure of `ℚ_ℓ ⊗[ℤ_ℓ] Tl`. No memory kill.
6. Manifest line O-tatediv-b extended with `TateClaimTransportPi`, `UnivTateBTransport` (coverage-only dispatch below).

## Measure

Reader B's laws at every universe: 5 → 5. Transport of reader B's claims along `(Φ, Ψ, β)`, compiled: 0/2 → 1/2
(integral). Open pieces of the universe route: the rational transport, and the final application of both. General tools: +1
(`TateClaimTransportPi`). Memory kills this run: 7 (all in two-minute test files; none lost work).

## Annex LIV

Experiment (PROMPT working note): when a general lemma is instantiated at a concrete library object, state it at the
object's own SHAPE (here a submodule of a product over a variable family), so that instance search produces the
object's spelling and the instantiation is syntactic; check it first with one `rfl` (kernel included) in a two-minute
test file that imports only the library and the tool. Positive (B.lean). Second experiment, same note: never let ONE term identify
general and concrete forms at two different concrete objects; instantiate the general lemma once per object, as its
own theorem, and join the objects by rewriting. Positive (`integral_transport` compiled after seven kills). Earlier experiments: run 0427Z's note (markers): positive again (every kill of this run located in one compile);
`skipKernelTC` test (run 0027Z): positive again (K.lean separates kernel from elaborator).
