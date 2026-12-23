# Run 2026-12-23T1627Z

Scheduled. Lock holder from 16:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: part 2 and part 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): the maps between schemes in OpenAI's frozen Tate statement (inverse
image, coefficient maps, Galois maps) are Lean facts against reader B's textbook ones, except one constant-sheaf datum.

**What a scientist can now trust without checking, that they could not before:** that the pullback machinery OpenAI's
frozen `TateDivisorsSurface` statement quantifies over existentially is the textbook one: for every `T : Kummer P ℓ` and
every `g : Y ⟶ Z`, OpenAI's abstract inverse image `T.invImage g` is (canonically isomorphic to) Mathlib's sheaf pullback
along base change (`TateBPull.starIso`), its coefficient map `T.coeff g n` is reader B's pullback of `μ_{ℓⁿ}` built from
the pullback of units (`TateBCoeff.coeff_eq`), each level of `T.pullZ g` is computed by Mathlib's pullback functor and
reader B's `muMap` with only OpenAI's constant comparison `kappa` left abstract (`TateBPullH.pullZ_proj_eq`), and OpenAI's
`galMap f σ` is reader B's `conj f Ω σ` (`TateBGal.galMap_eq`). Standard axioms, Lean 4.34.1 / Mathlib d13f23b at
OpenAI's pin.

**Weakest unchecked step:** `kappa` (OpenAI's `(T.invImage g).constant ℤ`, pinned by `InverseImage.canonical` on
generators) is not yet identified with reader B's `constMap`: both are now shown to send generators to generators
(`InverseImage.canonical`; `TateBConst.rB_canonical`), but the transport between the two sites
(`SheafHTransport.constIso` on generators) is not proved; until it is,
`pullZ_proj_eq` does not yet say "OpenAI's `pullZ` is reader B's `pullH`". These modules are compiled locally at the pin
only; CI coverage-only 51393077401 (line O-tatediv-b, extended with seven modules) was dispatched at 17:24Z. No reading claim of reader B is
closed.

Environment: repository reachable (no `add_repo` tool in this session; the clone's local `main` was stale and
`start_run.sh` moved it to origin/main). Lean 4.34.1 by elan; pin environment `/home/claude/ext/pin` (two-line lakefile,
`lake update && lake exe cache get`); O-tatediv build fetched (`fetch_build.sh`, artifact 17658716825, 996 MB); OpenAI's
sources of the `FunctionField` directory and the challenge by a sparse clone of openai/math at 25d68c071 (about 1 MB);
8 GB swap added (`add_swap.sh`); two Lean processes at once ran without a memory kill. CI: judge 51342382973 (run 1227Z's
final commit) success; coverage-only 51371811361 (job 158718854872) and judge 51372258544 "work" (158720281866) still in
progress at 17:10Z.

## Bottleneck

STATE step 1 of run 1427Z: piece (c) of the reader-B closure of TateDivisorsSurface, the maps between schemes. OpenAI's
`Kummer` data has an abstract `invImage f : InverseImage f` (any left adjoint of the pushforward with a constant iso) and
`coeff f n`, pinned only by `InverseImage.adj`, `InverseImage.canonical` and `Kummer.canonical`. A yes (they are the
textbook pullbacks) leaves the boundary-under-pullback naturality and the Galois invariants; a no would be a datum the
axioms do not pin, a fidelity defect of the frozen statement.

## What we did

1. **`O/tate/closure/TateBPull.lean`**: `pushIso` (reader B's pushforward, carried by `congrU`, is OpenAI's
   `(baseChange g).sheafPushforwardContinuous`, componentwise the identity), `adjB`/`adjT` (reader B's carried
   adjunction), **`starIso p : p.star ≅ pullB g` for every `p : InverseImage g`** (uniqueness of left adjoints), and
   `homEquiv_starIso`/`homEquiv_star` (the two adjunctions have the same transposes).
2. **`O/tate/closure/TateBGal.lean`**: `bar f Ω = Xbar f Ω` (`rfl`) and **`galMap_eq : galMap f σ = conj f Ω σ`**.
3. **`O/tate/closure/TateBGmPull.lean`**: the unit and counit of `congrU` are the identity on sections;
   `gmIso_toSheafify` (OpenAI's `G.sheaf` against reader B's sheafified units on sections); **`transpose_sections`**:
   reader B's `gmMap g`, carried and transposed, is `unitMap (pullback.fst U.hom g)` after `GY.sections` (the property
   `Kummer.canonical` states for OpenAI's `coeff`).
4. **`O/tate/closure/TateBCoeff.lean`**: `coeffB` (reader B's `muMap g (ℓ ^ n)` carried through `muIso`),
   `coeffB_incl`, **`coeff_eq : T.coeff g n = (starIso (T.invImage g)).hom.app _ ≫ coeffB g T n`** for every `T`: by
   transposes, `cancel_mono` on the pushforward of `T.incl Y n`, sections, `Kummer.canonical` and `transpose_sections`.
5. **`O/tate/closure/TateBPullH.lean`**: **`pull_eq`** (OpenAI's `InverseImage.pull` through `pullB g`, with the one
   remaining datum `kappa p = (p.constant ℤ).inv ≫ starIso`; Mathlib's `mapExactFunctor_comp_mk₀_natTransApp`) and
   **`pullZ_proj_eq`** (each level of `T.pullZ g` through `pullB g`, `coeffB` and `kappa`).
6. After the records commit 7600c8c8 the lock was re-taken (17:13Z) for step 1(i), the constant datum:
   **`O/tate/closure/ConstGen.lean`** (Mathlib only, general: on any site with a terminal object, maps out of a sheafified
   constant presheaf are determined by generators, and `constantSheafAdj` in both directions on generators) and
   **`O/tate/closure/TateBConst.lean`** (Mathlib and reader B only): `rB g` (reader B's inverse of `constMap g`, from its
   `isIso_constMap`), **`rB_canonical`** (reader B's constant comparison satisfies OpenAI's normalization
   `InverseImage.canonical`, on reader B's site: generators to generators), `constMap_rB`, `inv_constMap`.
7. Axioms (`O/tate/closure/axioms.txt`, from `Axioms.lean`): all nineteen listed declarations: propext, Classical.choice,
   Quot.sound. Manifest line O-tatediv-b extended with the seven modules (`check_manifest.py` OK); coverage-only dispatch
   51390203936 (17:08Z, five modules) cancelled and re-dispatched with all seven: 51393077401.

## Measure

O176 TateDivisorsSurface reader B: closure pieces proved (plan of run 1227Z, four pieces): (a) and (b) complete since run
1427Z; (c) pullbacks and Galois action: inverse image, coefficient maps and Galois maps proved, `pullZ` reduced to one
constant datum `kappa`, and reader B's side of `kappa`'s normalization proved (`rB_canonical`); (d) surface hypotheses
open. Reading claims closed: unchanged (0 of 2).

## Annex LIV

Every `rw` that crossed reader B's `def`-wrapped objects (`ReaderTateB.mu`, `Gm`, `push`) or `Equivalence.sheafCongr`'s
unit and counit failed ("motive is not type correct", "not type-correct under the implicit transparency"), as run 1427Z
recorded for kernels; what worked every time: (1) prove once that `congrU`'s unit and counit are the identity on sections
(`simp only [congrU, Equivalence.sheafCongr_unitIso, Equivalence.sheafCongr.unitIso_inv_app_hom_app]` then
`exact CategoryTheory.Functor.map_id _ _`), (2) state facts about sections componentwise (`transpose_app`), never as an
equation of composites whose objects only agree up to unfolding, (3) chain them with `congrArg`/`Eq.trans` and
`ConcreteCategory.congr_hom`, letting `exact` check defeq. Recorded as the PROMPT working note of this run.

## Next

STATE step 1 (rewritten): `SheafHTransport.constIso` sends generators to generators (`ConstGen.homEquiv_generator`,
`Adjunction.homEquiv_leftAdjointUniq_hom_app`), so `kappa` is reader B's `constMap` carried (by
`ConstGen.toSheafify_const_hom_ext`, `homEquiv_star`, `InverseImage.canonical` and `TateBConst.rB_canonical`), then `pullZ` against reader B's `pullH` through `muH` (formal: `comp_mapExactFunctor`,
`ExtTransport.extEquiv_apply`, the natural isos of `congrU`), then `cycleZ` against `clZ` (Kummer boundary under
pullback), the Galois invariants (range = Frobenius invariants ⇒ range = all invariants needs `pullH` functorial for
`conj σ ≫ fst = fst`), `HQ`, and piece (d).
