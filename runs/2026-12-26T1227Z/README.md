# Run 2026-12-26T1227Z

Scheduled. No `LOCK` or `EXTERNAL_LOCK` at the start (run 1027Z released `LOCK`); this run took `LOCK` at 12:33Z
(heartbeat by `scripts/external/heartbeat.sh`). Released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's release, row O176, TateDivisorsSurface): the second blind reading (reader A) moved from "its
cohomology groups are reader B's" to "its maps are reader B's": change of coefficients, the Kummer boundary and the
ℓ-adic transition maps.

**What a scientist can now trust without checking, that they could not before:** that blind reader A's cohomology of
any scheme `Y` over `k` (`Extⁿ(ℤ[h_Y]^sh, F)` on the big étale site of `Spec k`) is reader B's small-site cohomology of
`Y` **as a functor of the sheaf**: **`TateANatB.hhB_comp`** (composition with ANY `Ext` class `e` on reader A's side
is composition with `e.mapExactFunctor (bFun g)` on reader B's), so reader A's `Pic Y` is reader B's `Pic Y`
(**`TateANatB.phi`**), reader A's `H²(Y, μ_{ℓⁿ})` is reader B's `H2 Y ℓ n` (**`TateANatB.psi`**), reader A's change of level is reader B's
`trans` (**`psi_tr`**), and reader A's Kummer boundary is reader B's Kummer class (**`psi_kummer`**, through
**`kummerIso`**: the transported Kummer sequence is reader B's `kummer Y (ℓ ^ n)`). Local compile at OpenAI's pin
(Mathlib d13f23b7), axioms `propext, Classical.choice, Quot.sound` (`O/tate/A/nat/axioms_*.txt`).

**Weakest unchecked step behind it:** no CI compile of this run's three modules yet (coverage-only 51956247633, running).
For the TateDivisorsSurface verdict: reader A's naturality in the SCHEME (a6: reader A's `pull` along `X_K → X` and
`galAut σ` against reader B's `picBar` and `conj`), the transport a7, the two-kernel replay of reader B
(51928445262, running) and the excerpt check (STATE open question 1). Row O176 stays **NOT DONE**.

## Environment

Repository reachable (session clone at a detached head; `add_repo` is not a tool of this session). Lean: elan by
`start_run.sh` (second start, see Annex LIV 1). Pin environment `/home/claude/ext/pin` by `pin_env.sh` (blobless
clone of openai/math at 25d68c071, only `lean/lakefile.lean`, `lean-toolchain`, `lake-manifest.json` checked out).
8 GB, 2 cores, 8 GB swap (`start_run.sh`; peak swap use 1.8 GB, in a compile stopped by hand, below). CI working.

## CI read by run ID

- **51928150276** (02832e20, coverage-only O-tatediv-b, job 160551005527), finished 13:13Z: every one of the 87
  closure modules 0 non-standard at the pin, COMPARE OK, **`COVERAGE 2/2`**: `ReaderTateB.reading_tate_integral`
  closed by `UnivTateBClaims.closure_B_integral_univ`, `reading_tate_rational` by `closure_B_rational_univ`, as
  expected (run 0827Z's local count confirmed in CI). Coverage-only, not a replay verdict.
- **51928445262** (two-kernel replay of O-tatediv-b, job 160551958567), **51942209167** (coverage-only O-tatediv-a,
  job 160595291598): still running at 13:45Z; not read.

## Work (`O/tate/A/nat/`)

Route `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md`, piece a5 second half, steps (i) and (ii) of STATE's step 3, done
as run 1027Z's experiment (c) proposed: one naturality statement for right composition with ANY `Ext` class.

1. **`ExtNat.lean`** (`Closure.ExtNat`, general tool, Mathlib only): `chgUniv_comp` (Mathlib's change of `Ext`
   universe commutes with composition), `mapExactFunctor_chgUniv`, `chgUniv_mapExactFunctor` (and with
   `mapExactFunctor`, target and source), `comp_mk₀_inv_natIso` (postcomposition with `α.inv.app` of `α : G ≅ 𝟭` turns
   `e` into `e.mapExactFunctor G`), `mk₀_comp_comp`. Three compiles.
2. **`TateANat.lean`** (`Closure.TateANat`, general tool, imports only the general modules of run 1027Z):
   `extZEquiv_comp` (`Ext` from `ℤ[h_U]^sh` = cohomology of the slice, natural: `e ↦ e.mapExactFunctor
   (J.overPullback A U)`), `extEquiv_comp`, `hEquiv_comp` (along an equivalence of sites), `hEquivU_comp`,
   `hEquivU_symm_comp`, `hSmallBig_comp`. Three compiles.
3. **`TateANatB.lean`** (`Closure.TateANatB`, imports `Closure.TateAGm`): at every object `Xo g` of reader A's site
   (`g : Y ⟶ Spec k`, so `X` and `X_K` alike): `class_eq`, `hhBig_comp`, `hhSmall_comp`, **`hhB_comp`**,
   `hhB_mk₀`, `hhB_extClass`; `muIso_hom_ι`, `bFun_kum`, **`kummerIso`**, **`muIso_trans`**; **`TateANatB.phi`**, **`TateANatB.psi`**,
   **`psi_tr`**, **`psi_kummer`**. Seven compiles of about 5-9 minutes each. The first was stopped by hand at 1.8 GB
   of swap and bisected with progress markers (PROMPT note): the cost was not the kernel but `simp only` and `rw`
   failing on the unfolded transports; the causes were three, each now a PROMPT note item: (a) a universe-ambiguous
   `HasExt` instance (a local `HasExt.{u+2}` on reader B's sheaves made `hS.extClass`, `Sheaf.H.map` and
   `postIso` elaborate at the wrong universe; removed); (b) `rw` with a lemma whose instance-implicit `HasExt.{w}`
   has a free universe synthesizes the instance at a universe of its choice, so the pattern is never found: give an
   explicit argument that fixes the universe, or rewrite by `congrArg … |>.trans` instead of `rw`; (c) a lemma whose
   implicit short complex `S` is only fixed by a later argument (`hhB_extClass g hA x`) fails to unify `S.X₃` with
   `Gm k`: pass `(S := …)`.

4. **`gal/TateAGal.lean`** (`Closure.TateAGal`, imports both readings; after the records commit, under a re-taken
   `LOCK`): `xk_left` (reader A's `X_K` is reader B's `Xbar f K`, `rfl`), `proj_left` (`rfl`), **`galAut_left`**
   (`(galAut f σ).left = conj f K σ`): the scheme-level half of a6 (iii). Three compiles.

## Manifest and CI dispatched

Line **O-tatediv-a** extended by `Closure.ExtNat`, `Closure.TateANat`, `Closure.TateANatB` (comment line above it);
`check_manifest.py` OK; coverage-only **51956247633** dispatched at 431508f6 (`TateAGal`, added after, is on the line but not in that run; expect
`COVERAGE 0/4`, every module standard axioms). 51942209167 (the line without these modules) left running.

## Measure

Pieces of reader A's route (A_ROUTE.md, a0-a8): a5 done (both halves: coefficients and naturality in the sheaf with
the Kummer class); proved 4 → **5** of the 7 that need work (a0-a3, a5; open: a6, a7). General tools +2 files
(`ExtNat`, `TateANat`, 10 lemmas). Reading claims closed: unchanged (reader B 2/2, now confirmed in CI; reader A 0/2).

## Annex LIV

1. **Root cause: `start_run.sh` stopped after "swap file added".** The swap line was `add_swap.sh 2>&1 | head -1`;
   `head` exits after one line, `add_swap.sh` gets SIGPIPE writing its next lines (`swapon --show; free -m`), and under
   `set -euo pipefail` the pipeline's status 141 ends the script: no Lean install, no Mathlib cache, no commit-msg
   hook, no standalone-helper check, with no error printed. It hit this run first because run 1027Z's re-run fix made
   the swap section run for the first time from a fresh start. Fix: `| sed -n 1p` (reads all of its input). Second
   start of the script completed (elan, Lean 4.35.0, cache). Experiment: the next start log must end with the
   commit-msg hook section, and show "== Lean" with a version line. Run 1027Z's experiment (a) is evaluated
   **positive**: the start log showed "== Memory" with the swap line.
2. Run 0827Z's swap experiment (b): no exit-137 kill this run; peak swap 1.8 GB in a compile stopped by hand (a), others
   under 0.9 GB.
3. Run 1027Z's note (c) (Ext comparisons by explicit exact adjoint pairs; naturality for right composition with any
   class): **positive**: one statement (`hhB_comp`) gave both `psi_tr` (a `mk₀` class) and `psi_kummer` (an
   `extClass`), each a few lines.
4. PROMPT working note (universe-ambiguous `HasExt` instances and `rw`; `(S := …)`; markers locate elaboration cost
   too, not only kernel kills); oldest note to PROMPT_NOTES.md.
