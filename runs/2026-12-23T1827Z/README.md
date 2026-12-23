# Run 2026-12-23T1827Z

Scheduled. Lock holder from 18:33Z (no `LOCK` at start; `EXTERNAL_LOCK`: none).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: part 2 and part 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): the last datum of OpenAI's frozen Tate statement that pullbacks
depend on is identified with reader B's, so OpenAI's `pullZ` is reader B's `pullH`; and a defect of our own replay that
had failed every CI coverage of this line is fixed.

**What a scientist can now trust without checking, that they could not before:** that OpenAI's pullback on ℓ-adic
cohomology `T.pullZ g`, which its frozen `TateDivisorsSurface` statement quantifies over existentially, is the textbook
pullback for every `T` the statement could pick: level by level it is reader B's `pullH g (muMap g (ℓ ^ n)) 2` under the
transport `TateBKummer.muH` (`TateBPullZ.pullZ_muH`), and on towers it is reader B's level-wise pullback
(`TateBPullZ.pullZ_tl`). The constant comparison OpenAI pins only by `InverseImage.canonical` is reader B's `constMap`
(`TateBKappa.kappa_eq`). Reader B's Kummer boundary commutes with reader B's pullback (`TateBDeltaPull.delta_pull`).
Standard axioms, Lean 4.34.1 / Mathlib d13f23b at OpenAI's pin (`O/tate/closure/axioms.txt`).

**Weakest unchecked step:** these modules are compiled locally at the pin; CI coverage of line O-tatediv-b has never
built reader B's reading (the defect fixed below); 51408124650 (old modules) and 51423860718 (with this run's) are the
first coverage runs after the fix. No reading claim of reader B is closed yet: `cycleZ` against `clZ`, the Galois
invariants and the surface hypotheses remain.

Environment: repository reachable (no `add_repo` tool in this session; the clone was shallow with a stale local `main`,
moved to origin/main). Lean 4.34.1 by elan; pin environment `/home/claude/ext/pin` (`pin_env.sh`); O-tatediv build
fetched (`fetch_build.sh`, artifact 17658716825); OpenAI's sources by a sparse clone at 25d68c071; 8 GB swap. Two
Lean processes of this closure at once pushed the 8 GB container into swap (one test compile reached 3.9 GB and stalled);
compiles were then run one or two at a time.

## Bottleneck

STATE step 1 of run 1627Z: piece (c)(i), OpenAI's constant comparison `kappa` against reader B's `constMap`, then (ii)
`pullZ` against `pullH`. A yes leaves the cycle class, the Galois invariants and the surface hypotheses; a no would be a
datum of OpenAI's interface that its axioms do not pin (a fidelity defect of the frozen statement).

## What we did

1. **CI defect found and fixed first** (it blocked every check of this line): coverage 51371811361 failed at
   `Readings/TateB.lean:202:4: No goals to be solved`, before any closure was judged. Cause: `replay.sh` gave our own
   libraries every outside library's options merged, at OpenAI 25d68c071 RADCOM's
   `backward.isDefEq.respectTransparency = false` and `backward.inferInstanceAs.wrap.reuseSubInstances = false`.
   Reproduced locally (`ci/readings_options_repro.txt`: with the two options the same error; with the package options
   only, as the reader and `pin_compile.sh` compile, OK). Fix (ea3b43b2): `lakefile_conf.py` gives our libraries the
   package options only; `replay_header_test.sh` (7) fails on the old script. 51393077401 (doomed) cancelled;
   re-dispatched 51408124650.
2. **`O/tate/closure/TateBKappa.lean`**: `cI` (the comparison of constant sheaves that `hEquivU` uses),
   `cI_generator` (generators to generators), `Xb` (reader B's `rB g`, carried), **`X_eq`** (for every
   `p : InverseImage g`, `(starIso p)⁻¹ ≫ p.constant ℤ = Xb g`, from `InverseImage.canonical`, `homEquiv_star`,
   `rB_canonical` and `ConstGen.toSheafify_const_hom_ext`), **`kappa_eq`** (`kappa p = kappaB g`, reader B's `constMap`
   carried), `pullZ_proj_eqB`.
3. **`O/tate/closure/ExtSandwich.lean`** (general tool, Mathlib only): `Ext` classes in the normal form
   `mk₀ a ∘ x ∘ mk₀ b`; mapping by `e ⋙ e⁻¹` is conjugation by the unit; **`tr_pullExt`** (carrying a pullback with
   coefficient maps along two equivalences is the carried pullback); **`pullExt_extClass`** (a boundary map commutes
   with an exact pullback and a map of short exact sequences).
4. **`O/tate/closure/TateBPullZ.lean`**: `muH_eq_tr`, `pullH_eq`, **`pullZ_muH`**, `pullTl`, **`pullZ_tl`**.
5. **`O/tate/closure/TateBDeltaPull.lean`** (Mathlib and reader B only): `kummerMap`, **`delta_pull`**.
6. Manifest line O-tatediv-b extended with the four modules (`check_manifest.py` OK); coverage-only 51423860718.

## Measure

O176 TateDivisorsSurface reader B, closure plan piece (c): `kappa` 0 → identified; `pullZ` against `pullH` 0 → proved
(level-wise and on towers); Kummer boundary under pullback (reader side) 0 → proved. Data of OpenAI's existential `T`
that a pullback uses and that are not yet shown to be reader B's: 1 (`kappa`) → 0. CI coverage of the line: failed for
a tool defect on every run → fix applied, two runs pending. Reading claims closed: unchanged (0 of 2).

## Annex LIV

Root cause of the CI failure: a merge rule written when all outside options were package options ("our libraries keep
what they had") survived the change to per-library options (run 2026-12-20T0427Z), so options OpenAI scoped to one
library reached our readings, and local compiles (`pin_compile.sh`: package options only) disagreed with CI. Fixed in
`lakefile_conf.py` (experiment: the next coverage runs of O-tatediv-b and of any line at 25d68c071 must build their
readings; a closure that passed only under RADCOM's options would now fail, and that would be the closure's defect).
Also: run 1627Z registered three tools by editing `validation/TOOLS.md`, which `tool_index.py` regenerates and dropped;
moved to `validation/TOOLS_EXTRA.txt`. PROMPT working note: avoid `rw` across objects that agree only by unfolding
(state a general lemma over abstract categories and instantiate it with `exact`, as `ExtSandwich` does), and do not
compile two closure modules of this size at once on this container.

## Next

STATE step 1: `cycleZ` against reader B's `clZ` (compose `delta_pull` at `pullback.fst`, `TateBTower.c1_eq`,
`pullZ_tl`, `picEquiv`), then the Galois invariants (OpenAI: Frobenius; reader B: every σ; needs `pullH` functorial for
`conj σ ≫ fst = fst`), `HQ`, piece (d).
