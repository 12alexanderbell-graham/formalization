# Run 2026-12-26T0427Z

Scheduled. No `LOCK` or `EXTERNAL_LOCK` at the start (run 0227Z released `LOCK`); this run took `LOCK` at 04:30Z
(heartbeat by `scripts/external/heartbeat.sh`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface reader B): the assembly of the universe route is compiled up to
its last step; the last step (moving the two claims from universe 0 to every universe) is written and isolated to one
kernel check.

**What a scientist can now trust without checking, that they could not before:** (1) reader B's Kummer boundary
commutes with pullback at EVERY universe (**`UnivTateBDeltaPull.delta_pull`**; at universe 0 only before); (2) for the
lowering `UnivReaderLower.reader_lower` produces, reader B's `Pic X₀ ≃+ Pic X` (**`UnivTateBAssembly.phi`**) and
`Tl (X₀,k₀̄) ≃ₗ[ℤ_ℓ] Tl (X_K)` (**`psi`**) intertwine reader B's cycle classes (**`psi_cl`**: `psi (cl₀ x) = cl (phi x)`)
and Galois actions (**`psi_gal`**: `psi (gal₀ (autLow σ) a) = gal σ (psi a)`). With `TateClaimTransport.integral_iff`,
`rational_iff` (run 0027Z) these are exactly the hypotheses that move reader B's two claims from universe 0 to universe
`u`; that last application is not compiled (below).

Local compile at OpenAI's pin (toolchain v4.34.1, Mathlib d13f23b7), every module standard axioms (`O/tate/universe/axioms.txt`).

**Weakest unchecked step behind it:** the kernel check of the transport (`Transport_draft.lean`), so reader B's claims at
every universe (`Claims_draft.lean`) are not yet proved; then CI's compile of this run's two modules.

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head, stale local `main`; `add_repo` is not a tool of this session;
`start_run.sh` moved `main` to origin/main). Lean: elan by `start_run.sh`. Pin environment `/home/claude/ext/pin` by
`pin_env.sh` from the toolchain and manifest of openai/math at 25d68c071 (blobless clone; `gh api` on that repository is
outside this session's scope). O-tatediv-b build of run 51864281862 fetched (`fetch_build.sh`, 1024 MB); the ten modules
missing from it (run 2227Z's `UnivTlLift`, run 0027Z's `TateClaimTransport`, `UnivClLift`, run 0227Z's seven) compiled
locally first, about 30 minutes. 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51879552691** (46dc770f), job 160395711625: `UnivTlLift` 9 declarations, `TateClaimTransport` 8,
   `UnivClLift` 6, 0 non-standard (and every earlier module), COMPARE OK, **`COVERAGE 0/2`** (UNIVERSE-SPECIALIZED,
   75 environments merged), as expected; exit 1 is the coverage-only not-closed exit.
2. **51889934449**, **51890965103** (run 0227Z's modules): still running at the end of this run.
3. Coverage-only **51908475208** dispatched at d6e90033 (adds `UnivTateBDeltaPull`, `UnivTateBAssembly`). Expect every
   module standard axioms, `COVERAGE 0/2`.

## Work (`O/tate/universe/`)

1. **`DeltaPull.lean`** (`Closure.UnivTateBDeltaPull`): run 2026-12-23T1827Z's `TateBDeltaPull` at `Scheme.{u}` with
   `UnivTateBInv.pullH_eq`; `kummerMap`, **`delta_pull`**. First compile.
2. **`Assembly.lean`** (`Closure.UnivTateBAssembly`): `hGmEquiv` (as `hMuEquiv`), `clFam_pull` (pullback of the
   cycle-class levels: `delta_pull` and `pullH_comp`), `clFam_comp`; over variable schemes `tlLiftIso`,
   `tlLiftIso_apply`, `kummer_of_iso`, **`cl_square`**, **`gal_square`**, `gal_val`; instantiated **`phi`**,
   `phi_apply`, **`psi`**, `psi_apply`, `psi_val`, `hℓ₀`, `hℓK`, **`psi_cl`**, **`psi_gal`**.
   First version killed for memory (exit 137, no message). Located in one compile by progress markers (`#eval` writing
   a line to a file after each declaration, `bisect/V1.lean`): `psi`, the composite `(tlEquiv _ ℓ).trans (tlIso xbarIso
   ℓ)` written at the concrete `Xbar f₀ k₀̄`. `bisect/T1.lean` (the instance terms of both sides printed and compared:
   identical), `bisect/T2.lean` (the same composite over variable schemes, then instantiated: passes at once; written
   directly with `debug.skipKernelTC`: passes; so the kill is the kernel at the concrete objects). Rewritten over
   variables (`V2`): every marker written. Markers are written after a declaration that failed to elaborate too:
   V2 and V3 had an elaboration error in `kummer_of_iso` (`e` not a section variable of the theorem: a theorem takes
   only the variables its statement mentions, `include e in` was missing), so `psi_cl` was `sorry` there; fixed, and
   `Assembly.lean` compiled on its own (see axioms).
3. **The transport (NOT compiled)**: `Transport_draft.lean` (`integral_transport`, `rational_transport` over variable
   surfaces and fields, `psi_gal'`, `integral_lift`, `rational_lift`) and `Claims_draft.lean`
   (`closure_B_integral_univ : type_of% @ReaderTateB.reading_tate_integral.{u}`, `closure_B_rational_univ`, from
   OpenAI's frozen `Comparator.tate_divisors_surface_integral`, `tate_divisors_surface` through `reader_lower` and
   `TateBClose.integral_of`/`rational_of`). `bisect/V3.lean`: every declaration of `Assembly.lean` passes, then
   `integral_transport` is killed although it is over variables. `bisect/T3.lean` (imports reader B and
   `TateClaimTransport` only): `h₀ : Set.range (ReaderTateB.clZ f K ℓ hℓ) = … ⊢ Set.range (TateClaimTransport.clZ
   (ReaderTateB.cl f K ℓ hℓ)) = …` by `h₀` passes with `debug.skipKernelTC` and climbs past 5 GB without (stopped). So
   the cost is the kernel's identification of reader B's `clZ` with the general one, not the concrete objects.

## Measure

Reader B's laws at every universe: 4 → 5 (`delta_pull`). Identifications between the universe-0 and universe-`u` data,
compiled with both compatibilities: 0 → 2 (`phi`, `psi`; `psi_cl`, `psi_gal`). Open pieces of the universe route:
1 → 1 (the assembly is now its last application, isolated to one kernel check in a one-minute test file). Memory
kills: 3 (two located in one compile each by markers; one fixed by building over variables, one isolated).

## Annex LIV

PROMPT working note: locate a memory-killed declaration in ONE compile with progress markers (`#eval` appending a
line to a file after each declaration; a killed compile prints nothing); a composite of equivalences at concrete
objects is built over variable objects and instantiated; a definitional identification across modules (reader B's
`clZ` against a general `clZ`) can be a kernel memory kill even over variables: test it alone in a module importing
only the two definitions' modules. Oldest note to `PROMPT_NOTES.md`.

`bisect/T4.lean` (run at the end, output `bisect/T4_out.txt`, not yet read): reader B's `clZ` body and the general
`TateClaimTransport.clZ (ReaderTateB.cl …)` with `pp.explicit`, for the next run to diff (STATE exact next step 2(a)).
