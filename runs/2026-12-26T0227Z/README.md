# Run 2026-12-26T0227Z

Scheduled. No `LOCK` or `EXTERNAL_LOCK` at the start (run 0027Z released `LOCK`); this run took `LOCK` at 02:31Z
(heartbeat by `scripts/external/heartbeat.sh`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface reader B): four of the five open pieces of the universe route
are now compiled (`Tl` along the lift, reader B's pullback functorial and unital at every universe, `pullH` and `Tl`
along an isomorphism of schemes, `X_K̄` along the lift with its Galois action). Left: the assembly.

**What a scientist can now trust without checking, that they could not before:** (1) reader B's `Tl = H²(X_K̄, ℤ_ℓ(1))`
is the same `ℤ_ℓ`-module before and after the universe lift (**`UnivTlLift.tlEquiv`**, levelwise `hMu`); (2) reader B's
pullback on cohomology is a functor at EVERY universe, for `𝔾_m` and `μ_N` coefficients (**`UnivTateBInv.pullH_comp`**,
**`pullH_comp_mu`**, **`UnivTateBId.pullH_id`**, **`pullH_id_mu`**; at universe 0 only before), so along an isomorphism
of schemes it is an isomorphism of cohomology groups and of `Tl` (**`UnivTateBIsoH.pullHIso`**, **`tlIso`**); (3) reader
B's `X_K̄` built from the lowered surface is the lift of the lowered `X₀,k̄₀`, over the first projections and
intertwining the Galois actions `σ` and `autLow σ` (**`UnivXbarLift.xbarIso`**, **`xbarIso_fst`**, **`xbarIso_conj`**).
Two general tools: `UnivTlLift.subEquiv` (a linear equivalence restricted to submodules) and `UnivTateBId.pullExt_id`
(a pullback on `Ext` along a functor isomorphic to the identity is the identity).

Local compile at OpenAI's pin (toolchain v4.34.1, Mathlib d13f23b7), every module standard axioms (`O/tate/universe/axioms.txt`).

**Weakest unchecked step behind it:** the CI compile of this run's seven modules (coverage-only dispatch at the end of
this run), and, for the Tate claims at every universe, the assembly: `Φ`, `Ψ`, `β` from `hGm`, `tlEquiv`, `pullHIso`,
`tlIso`, `xbarIso`, `autE`, the two intertwinings, then `TateClaimTransport.integral_iff`, `rational_iff` on
`TateBClose.integral_of`/`rational_of` at universe 0.

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head and a stale local `main`; `add_repo` is not a tool of this
session; `git checkout -B main origin/main`, old local main kept as branch `stale-local-main` in the session clone only,
then `start_run.sh`). Lean: elan by `start_run.sh`. Pin environment `/home/claude/ext/pin` by `pin_env.sh` from a
two-file directory (toolchain and manifest of openai/math at 25d68c071 from a blobless clone; Mathlib cache downloaded,
about 3 minutes). O-tatediv-b build of run 51864281862 fetched (`fetch_build.sh`, 1024 MB); `UnivTlLift` compiled
locally (absent from that build, 7 minutes, 5.5 GB peak). 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51864281862** (5448c1a5, run 2227Z's four modules), job 160346498682: `UnivSheafifyLift` 28
   declarations, `UnivGmEll` 10, `UnivGmMapLift` 14, `UnivPicLift` 5, every module 0 non-standard at the pin (and the
   earlier modules again), COMPARE OK, **`COVERAGE 0/2`** (both claims UNIVERSE-SPECIALIZED), as expected; exit 1 is the
   coverage-only not-closed exit.
2. Coverage-only **51879552691** (46dc770f): still running at the end of this run.
3. Coverage-only **51889934449** dispatched at 573d53d1 (with `UnivTlEquiv`, `UnivTateBConst`, `UnivTateBFunctor`,
   `UnivTateBInv`, `UnivTateBId`, `UnivTateBIsoH`); a second at the final commit adds `UnivXbarLift` (id in CHANGELOG).
   Expect every module standard axioms, `COVERAGE 0/2`.

## Work (`O/tate/universe/`)

1. **`TlEquiv.lean`** (`Closure.UnivTlEquiv`): `subEquiv` (general), `mem_lift`, `mem_tl_symm`, **`tlEquiv`**,
   `tlEquiv_val`, `tlEquiv_apply`, `tlEquiv_symm_val`; first compile (6 minutes, 5.5 GB peak, the import baseline).
   Bisection first (`bisect/B1.lean`, `B1.result`): run 0027Z's A12 had its two linearity fields failing to ELABORATE
   (`rw [Submodule.coe_add]`: motive not type correct, the membership proof in `toFun` depends on the rewritten term),
   so Lean replaced them by `sorry`; B1 (only those two fields real, the inverse laws `sorry`) passed the kernel; so
   A12's kill came from `left_inv`/`right_inv`. Diagnosis by printing the instance terms (`pp.explicit`): the module
   structures of `Tl` and of `piEquiv` agree up to universe spelling (`(max v w)+1` against `max (v+1) (w+1)`) and
   elided proofs, so the kill is not an instance mismatch; it is the kernel unfolding `piEquiv` (an `abbrev`) into
   reader B's `Ext` groups when it checks `Subtype.ext (symm_apply_apply _)` at the concrete objects. Fix: build the
   structure once over variables (`subEquiv`), instantiate it.
2. **`BConst.lean`, `BFunctor.lean`, `BInv.lean`** (`Closure.UnivTateBConst`, `UnivTateBFunctor`, `UnivTateBInv`):
   runs 2026-12-23T1627Z/2027Z's universe-0 `TateBConst`, `TateBFunctor`, `TateBInv` (section Functor) and
   `TateBPullZB.pullH_eq` at `Scheme.{u}`, `AddCommGrpCat.{u + 1}`, proofs unchanged; `TateBGmPull.transpose_app`
   (which imported OpenAI) replaced by run 2227Z's `transpose_gmMap`, copied in; added `pullH_comp_of` (any coefficient
   maps), `mu_compat`, `pullH_comp_mu`. Compiled at the first attempt except `mu_compat` (second: `mu Y N` is a `def`
   of a kernel, `rw` fails on it; a bookkeeping lemma over variables, `mu_square`, closed it).
3. **`BId.lean`** (`Closure.UnivTateBId`): `fstIso`, `bcId`, `eSid`, `pushId`, `adjId`, **`iota : pull (𝟙 X) ≅ 𝟭`**,
   `transpose_iota`, `units_id`, `gm_id`, `rB_id`, `const_id`, `mu_id`, general **`pullExt_id`**, **`pullH_id`**,
   **`pullH_id_mu`**; third compile (Mathlib at the pin has no `MorphismProperty.Over.pullbackId`; `asIso
   (pullback.fst f (𝟙 X))` finds no `IsIso` instance there: `fstIso` by hand).
4. **`BIsoH.lean`** (`Closure.UnivTateBIsoH`): **`pullHIso`**, `pullHIsoMu`, `h2Iso`, `piIso`, `mem_iso`,
   `mem_iso_symm`, **`tlIso`**, `tlIso_apply` (again by `subEquiv`); first compile (6 minutes, one declaration slow,
   not located).
5. **`XbarLift.lean`** (`Closure.UnivXbarLift`): `ring_square`, `eq_snd`, `eq_fst`, `xbarMap`, **`xbarIso`**,
   `xbarIso_fst`, `xbarIso_snd`, `aut_square`, **`xbarIso_conj`**, for the data of `UnivReaderLower.reader_lower`;
   `UnivSpecNat` (run 0427Z's `specLiftIso_naturality`, copied: its module imports reader A's abelian varieties and is
   not in this line's build); fourth compile.

## Measure

Operations of reader B moved along the universe lift as reader B's own on the lift: 5 → 7 (`Tl`, `Xbar` with its
Galois action). Reader B's pullback laws at every universe: 0 → 4 (`pullH_comp`, `pullH_comp_mu`, `pullH_id`,
`pullH_id_mu`). Pieces of the universe route open: 5 (`Tl`, functoriality, `pullH` along isomorphisms, `Xbar`,
assembly) → 1 (assembly). Kernel memory kills: the `tlEquiv` cause found and removed (no memory kill this run; one compile of
`UnivTateBIsoH` was stopped by the session's two-minute tool limit, not by memory, and re-run in the background).

## Annex LIV

PROMPT working note: an equivalence (or any structure with proof fields) between reader B's concrete objects is built
once over variables and instantiated (`subEquiv`), not field by field; a field whose tactic fails to elaborate becomes
`sorry` silently in a killed compile, so a bisection must read the errors of the variant that survives. Oldest note to
`PROMPT_NOTES.md`.
