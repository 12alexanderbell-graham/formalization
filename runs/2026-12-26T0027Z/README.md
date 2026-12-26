# Run 2026-12-26T0027Z

Scheduled. No `LOCK` or `EXTERNAL_LOCK` at the start (run 2227Z released `LOCK`); this run took `LOCK` at 00:31Z
(heartbeat by `scripts/external/heartbeat.sh`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface reader B): the last step of the universe route, moving the two
claims along an identification of their data, is now one general lemma, and reader B's cycle classes and Galois action
move along the universe lift for any morphism. The `Tl` equivalence is still not compiled: its memory kill is the
kernel, located to the membership proofs, half fixed.

**What a scientist can now trust without checking, that they could not before:** (1) that reader B's two Tate claims
(integral and rational) depend only on the data `(Pic, Tl, cl, Gal, gal)`: any additive equivalence of the `Pic` groups,
linear equivalence of the `Tl` modules and bijection of the Galois groups that intertwine `cl` and `gal` carries each
claim to the other (**`TateClaimTransport.integral_iff`**, **`rational_iff`**, general, Mathlib only, any universes,
any coefficient ring `R` and `R`-algebra `S`); (2) that reader B's cycle class levels `x ↦ (pullH g (gmMap g) x).comp
delta n` and Galois levels `pullH c (muMap c ℓⁿ)` along ANY morphism `g`, endomorphism `c` commute with the universe lift
(**`UnivClLift.clFam_lift`**, **`galFam_lift`**, in levels: `UnivTlLift.piEquiv`; at `g = pullback.fst`, `c = conj σ` they are reader B's `cl` and
`galPi`, by `rfl`: `clFam_eq_cl`, `galFam_eq_galPi`).

Local compile at OpenAI's pin (toolchain v4.34.1, Mathlib d13f23b7). Axioms: see `O/tate/universe/axioms.txt`.

**Weakest unchecked step behind it:** the CI compile of this run's modules (coverage-only dispatch at the end of this
run), and, for the Tate claims at every universe, the rest of (u4)/(u5): the `Tl` equivalence (kernel memory, see Work 1), `Xbar` along the lift and reader B's `pullH`
along an ISOMORPHISM of schemes at one universe (functoriality `pullH (a ≫ b) = pullH a ∘ pullH b` at every universe:
run 2026-12-23T2027Z's `TateBInv.pullH_comp` is at universe 0 only), then the assembly through `integral_iff`,
`rational_iff`.

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head and a stale local `main`; `add_repo` is not a tool of this
session; `git checkout -B main origin/main`, then `start_run.sh`). Lean: elan by `start_run.sh`. Pin environment
`/home/claude/ext/pin` by `pin_env.sh` from a two-file directory (toolchain and manifest of openai/math at 25d68c071
from a blobless clone; Mathlib cache downloaded, about 3 minutes). O-tatediv-b build of run 51845182014 fetched
(`fetch_build.sh`, 1018 MB); run 2227Z's five modules compiled locally (absent from that build; `UnivTlLift` about 8
minutes, 5.6 GB peak). 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51853441832** (05e9e251, run 2027Z's seven modules and FFUniv's three), job 160311630233:
   every module 0 non-standard at the pin (`UnivProjLift` 15 declarations, `UnivProjProd` 33, `UnivProjectiveLower`
   14, `UnivSurfaceLower` 2, `UnivReaderLower` 1, `UnivAlgClosureLower` 8, `UnivKummerEll` 2, `FFUnivFiniteTypeULift`
   2, `FFUnivSeparatedULift` 3, `FFUnivSmoothULift` 2), COMPARE OK, **`COVERAGE 0/2`** (both claims
   UNIVERSE-SPECIALIZED), as expected; exit 1 is the coverage-only not-closed exit.
2. Coverage-only **51864281862** (5448c1a5, run 2227Z's four modules), job 160346498682: still running at the end of
   this run.
3. Coverage-only **51879552691** dispatched at 46dc770f (O-tatediv-b with `UnivTlLift`, `TateClaimTransport`,
   `UnivClLift`): expect every module standard axioms, `COVERAGE 0/2`.

## Work (`O/tate/universe/`)

1. `TlEquiv_draft.lean` (STATE step 2(a), **NOT compiled**): `UnivTlLift.tlEquiv : Tl Y₀ ℓ ≃ₗ[ℤ_ℓ] Tl (L Y₀) ℓ`,
   `tlEquiv_val`, `tlEquiv_apply` (levelwise `hMu`), `mem_lift`, `mem_tl_symm`. Run 2227Z's draft (`ofSubmodules`)
   was killed for memory; in its own module, field by field, it was killed again (twice). **Bisection (ten
   variant compiles, `/home/claude/ext/bisect`, variants recorded below): the KERNEL, not elaboration.** With
   `set_option debug.skipKernelTC true in` the stub version compiles in 80 s; with the membership proof of `toFun`
   replaced by `sorry` it passes the kernel; with `(mem_tl_iff a.1).1 a.2` (the same statement, elaborated in
   `Closure.UnivTlLift`) it is killed; with the membership proved in this module (`mem_lift`: `show` to reader B's
   carrier, `hMu_trans`) it passes (A10). The full version with `mem_lift` was killed again (7.5 minutes, 5.8 GB peak
   before the kill), so a second field also trips the kernel. A11 (`invFun` by `mem_tl_symm` added to A10) passes; A12
   (every field real, without `tlEquiv_val`/`tlEquiv_apply`) is killed: **the second cause is among `left_inv`,
   `right_inv`, `map_add'`, `map_smul'`** (`bisect/A11.result`, `A12.result`). Variant files: `bisect/`. The two printed statements agree up to `pp`'s elision of deep subterms, so the
   difference is inside those (not located). Adding TlLift's local instances did not help.
   Variants: A (all fields `sorry`, membership by `mem_tl_iff`) killed; A0 (`mem_tl_symm` alone) OK; A1 (instance
   synthesis on `Tl`) OK; A2 (A with `skipKernelTC`) OK; A5 (explicit types printed: `Submodule.addCommMonoid`,
   `Submodule.module` on both sides) OK; A6 (`toFun` only) killed; A7 (both membership statements printed) OK; A8 (A6
   with the membership `sorry`) OK; A9 (A6 with TlLift's local instances) killed; A10 (A6 with `mem_lift`) OK.
2. `ClaimTransport.lean` (`Closure.TateClaimTransport`, general, Mathlib only): `clZ`, `clQ` (reader B's shapes),
   `clZ_comm`, `clQ_comm`, `gal_comm_bc`, `image_fixed`, **`integral_iff`**, **`rational_iff`**; first compile.
3. `ClLift.lean` (`Closure.UnivClLift`, STATE step 2(b)): `clFam`, `clFam_eq_cl`, **`clFam_lift`**, `galFam`,
   `galFam_eq_galPi`, **`galFam_lift`**; second compile (a `rw` across the spellings `ReaderTateB.Sh` / `Sheaf (J _) _`
   of the `extClass` failed, replaced by `.trans` and `congrArg`, as the PROMPT notes say).

## Measure

Operations of reader B moved along the universe lift as reader B's own on the lift: 4 (`pull`, `pullH` with
`constMap`, `gmMap`, `muMap`) → 5 (the levels of `cl` and `gal` for any morphism; `Tl` itself not yet: kernel). The algebraic last step of
the route (claims along an identification of their data): 0 → 1 (general). Open: `Tl` (`tlEquiv`), `Xbar`,
`pullH` along an isomorphism, assembly.

## Annex LIV

PROMPT working note (a memory kill can be the kernel: test with `debug.skipKernelTC` first, then `sorry` the proof
terms one by one; a lemma imported from another module can carry a statement that is equal only after deep unfolding:
re-prove it in the module that uses it). Oldest note to `PROMPT_NOTES.md`.
