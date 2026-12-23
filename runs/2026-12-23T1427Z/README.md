# Run 2026-12-23T1427Z

Scheduled. Lock holder from 14:40Z (no `LOCK` at start; `EXTERNAL_LOCK`: none).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: part 2 and part 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): three of the four closure pieces of TateDivisorsSurface reader B that
live on a single scheme are Lean facts against OpenAI's frozen comparator data.

**What a scientist can now trust without checking, that they could not before:** that the objects OpenAI's frozen Tate
statement quantifies over existentially are the textbook ones: any `Gm Y` (a sheaf on Mathlib's small étale site with
sections `Γ(U, 𝒪)ˣ` compatible with restriction) IS reader B's 𝔾_m (sheafified units), any `Kummer` datum's `F Y n` IS
reader B's μ_{ℓⁿ} = ker(ℓⁿ on 𝔾_m), its `HZ Y` IS reader B's lim H²(Y, μ_{ℓⁿ}) as a ℤ_ℓ-module, and its `c1` on one scheme
IS reader B's family of Kummer boundaries; standard axioms, Lean 4.34.1 / Mathlib d13f23b at OpenAI's pin.

**Weakest unchecked step:** these modules are compiled locally at the pin only; CI coverage-only run 51371811361
(line O-tatediv-b) was dispatched at 15:44Z and had not finished when this record was written. Beyond them, no reading
claim of reader B is closed: pullbacks along `X_K → X` and the Galois maps (OpenAI's abstract `InverseImage` and `pullZ`
against reader B's `pullH`), `HQ` against `ℚ_ℓ ⊗ Tl`, and the surface hypotheses (`Projective`, `krullDim ≤ 2`) are
plans, not Lean facts.

Environment: repository reachable (no `add_repo` tool; the clone's local `main` was stale: `start_run.sh` moved it to
origin/main). elan installed by the official script; Lean 4.34.1 / Mathlib d13f23b environment at `/home/claude/ext/pin`
(two-line lakefile, `lake update && lake exe cache get`, about 7 minutes); O-tatediv build fetched (`fetch_build.sh`,
artifact 17658716825 of run 51297280415, 996 MB). One memory kill (two Lean processes at once on 8 GB); an 8 GB swap file
added (`scripts/external/add_swap.sh`). CI: judge 51342382973 (run 1227Z's final commit) "checked (strict)" 158617082648
success, nanoda and leanchecker shards success, "work" 158617083515 in progress at 15:40Z; judge 51326567154's "work"
158563167484 success (13:42Z).

## Bottleneck

STATE step 1: close TateDivisorsSurface reader B from the frozen comparator `Surface`, whose data (`Gm`, `Kummer`) is
existentially quantified and pinned only by axioms. A yes for the single-scheme pieces (𝔾_m, μ, boundary, tower) leaves
only maps between schemes (pullbacks, Galois action) and the surface hypotheses; a no would name a datum the axioms do
not pin (a fidelity defect of the comparator).

## What we did

1. **`O/tate/closure/TateBMu.lean`** (Mathlib only): reader B's `μ_N → 𝔾_m` carried to `Y.smallEtaleTopology` by
   `SheafHTransport.congrU`, mono, its composite with `N` zero, its transitions, exactness of the carried Kummer complex.
2. **`O/tate/closure/TateBKummer.lean`** (imports OpenAI's `TateForDivisors`): `wIso`/`gmIso` (for EVERY `G : Gm Y`,
   reader B's 𝔾_m carried ≅ `G.sheaf`: componentwise `G.sections`, naturality from `G.res`, then the sheafification
   counit), `muIso` (reader B's μ_{ℓⁿ} carried ≅ `T.F Y n`, both kernels of ℓⁿ, through `Exact.lift`), `kummerHom` (the
   two Kummer complexes isomorphic), `gmH`, `muH`, and **`boundary`**: under `hEquivU` and these isomorphisms reader B's
   boundary `x ↦ x.comp hB.extClass` is OpenAI's `x ↦ x.comp hT.extClass`, every degree (`hEquiv_comp_extClass` and
   `extClass_naturality`).
3. **`O/tate/closure/TateBTower.lean`**: `muH_trans` (transitions match: reader B's `trans`, OpenAI's `lower`),
   **`tlEquiv : ReaderTateB.Tl Y ℓ ≃ₗ[ℤ_[ℓ]] T.HZ Y`** (by `Adic.limit`, `Adic.compat`, `Adic.smul`), `picEquiv :
   ReaderTateB.Pic Y ≃+ P.Pic Y` (through `T.picIso`), and **`c1_eq`**: at one scheme, reader B's family of Kummer
   boundaries of `x` is `T.c1 h (picEquiv T x)` (`Kummer.c1_proj`).
4. Axioms (`O/tate/closure/axioms.txt`, from `Axioms.lean`): `gmIso`, `muIso`, `boundary`, `tlEquiv`, `picEquiv`,
   `c1_eq`: propext, Classical.choice, Quot.sound.
5. Manifest line **O-tatediv-b** (reader B's reading, `ExtTransport`, the three modules), `check_manifest.py` OK;
   coverage-only dispatch 51371811361.

## Measure

O176 TateDivisorsSurface reader B: closure pieces proved in Lean (plan of run 1227Z, four pieces) 0 → 2 of 4 complete
((a) Kummer boundary; (b) rigidity of 𝔾_m, μ, ℓ-adic tower), plus the cycle class at one scheme; (c) pullbacks and
Galois action and (d) surface hypotheses open. Reading claims closed: unchanged (0 of 2).

## Annex LIV

Two Lean traps cost about 40 minutes and three compiles; recorded as a PROMPT working note: (1) in a universe-polymorphic
section (`Scheme.{u}`), `Mono (kernel.ι (N • 𝟙 (ReaderTateB.Gm Y)))` is not found by instance search at the pin, while
at `Scheme.{0}` it is; and a `def` wrapper (`ReaderTateB.mu`, `kummer`) blocks `rw` through `Functor.map_comp` ("motive is
not type correct"): state such facts in a Mathlib-only helper module with explicit types and term proofs
(`TateBMu.lean`), then use them by `exact`; (2) `TateBTower.lean` takes about 12 minutes to compile on 2 cores: before
killing a slow compile, check whether its `.olean` was written (this run killed a finished compile and started a needless
bisection).

## Next

STATE step 1 (rewritten): piece (c), pullbacks: compare OpenAI's `InverseImage f` (`star` left adjoint to
`(baseChange f).sheafPushforwardContinuous`) with reader B's `pull g` carried by `congrU` (uniqueness of left adjoints,
once the two pushforwards are identified), `coeff` with `gmMap`/`muMap` (by `Kummer.canonical`), so that `pullZ` is
reader B's `pullH` on towers; then `cycleQ` against `clQ` (naturality of the boundary under pullback) and `galMap
(geometric k Ω)` against `conj σ`.
