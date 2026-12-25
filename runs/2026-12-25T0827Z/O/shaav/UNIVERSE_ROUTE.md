# Route: ShaAV reader A from universe 0 to every universe (row O176, line O-shaav-h1)

Run 2026-12-25T0827Z. Sized from the library before any Lean (PROMPT sizing note); first piece built the same run.

**Why it matters.** `ShaAVMainA.readerA_claim0` (run 2026-12-23T0627Z) closes reader A's ShaAV claim
(`ReaderShaAVA.reading_shaav_finite`: for every number field `k`, abelian variety `A` and embeddings
`jinf`, `jfin`, `Ш(A/k)` is finite) at `k : Type` only, because OpenAI's `SAV.Theorem1_2` quantifies over `k : Type`.
The reader states every universe, so the CI coverage count calls it `UNIVERSE-SPECIALIZED` (blocker line "O176 ShaAV
(reader A …) the universe"). Closing it raises the ShaAV statement-level count by one.

**Status (end of run 2026-12-25T0827Z):** piece (s1)-(s3) done, general and over VARIABLE fields
(`runs/2026-12-25T0827Z/O/shaav/universe/SAVLowerGen.lean`, `Closure.SAVUnivGen`, compiled at the pin, standard axioms):
`toF`/`toS` (the reader's abelian varieties are FunctionFieldBSD reader A's, so **`lowerS e A := toS (FFUniv.lowerAV e (toF A))`**),
`acE` (Mathlib's `IsAlgClosure.equivOfEquiv`), `galE` with **`continuous_galE_symm`** (through Mathlib's continuous
`Field.absoluteGaloisGroup.mapOfAlgebra`, across universes; the reader's own `galRes` is single-universe), `ptsE`,
`ptsE_map`, `ptsE_act`, `cocLow`, **`h1Low : H¹(F, A) → H¹(F₀, lowerS e A)`** for any field `F` over `k` with a compatible
`eF : F₀ ≃+* F`, `h1Low_zero`, **`h1Low_injective`**, `jLow` (embeddings `k̄ → F̄` lowered), `galRes_jLow`,
**`h1Low_res`** (`h1Low` commutes with the reader's `H1.res`). Not yet on a manifest line (see (s7)).

**Status, later the same run:** (s4)-(s5) done (`runs/2026-12-25T0827Z/O/shaav/universe/SAVInf.lean`,
`Closure.SAVUnivInf`): `small_numberField` (by `FFUniv.countable_of_finite ℚ k`), `instNumberFieldShrink`
(`NumberField.of_ringEquiv k (Shrink k) …`: `K L` explicit), `infEquiv`, `wabsE` (`WithAbs.congr`; the norm is preserved by
`rfl`), `cE` (`InfinitePlace.Completion.equiv` with `mapRingEquiv`), `cE_alg` (`mapRingHom_coe` after `ext`). Next: (s6).

**Status, end of run 2026-12-25T0827Z: DONE locally.** (s6) `SAVFin.lean` (`idealE`, general `intValuation_transport`,
`valuation_transport_dd`, `fE`, `fE_alg`), (s7) `SAVAssembly.lean` (`finEquiv`, `jinfLow`, `jfinLow`, `mem_sha_lower`,
`sha_finite_of_lower`, **`reading_univ_of_claim0`**) and `SAVUnivA.lean` (**`SAVUnivA.readerA_claim_univ`**, from
`ShaAVMainA.readerA_claim0`), 54 declarations, standard axioms; local coverage: reader A closed. Manifest line
O-shaav-univ (separate, because the FFUniv tools import `Readings.FFBSDA`, whose claims the count includes: README Annex
LIV of the run). Two Lean traps: a `rw` with `jinfLow_apply` (a `piCongrLeft` family at `infEquiv e v`) timed out in
`isDefEq`, `congrArg (fun j => H1.res j x) (jinfLow_apply …)` passed at once; `def`s drop a hypothesis used only in
their proofs even with `include` (give it as an explicit binder: `jLow … (hF' : …)`, `fE … (hK : …)`).

**Pieces.**
- (s1)-(s7) done (above).
- **(s4) the number field** (small): `k : Type u` with `[NumberField k]` is countable (finite over `ℚ`), so
  `k₀ := Shrink.{0} k`, `Shrink.ringEquiv`, `NumberField k₀` by Mathlib's `NumberField.of_ringEquiv` (as `FFUniv.lower`
  does for function fields). Search first: a `Countable` instance for number fields at the pin (else
  `Module.Finite ℚ k` gives a surjection from `Fin n → ℚ`).
- **(s5) infinite places** (sized ~60 lines): `InfinitePlace k ≃ InfinitePlace k₀` by Mathlib's
  `NumberField.InfinitePlace.comap` along `e` and `e.symm` (`comap_comp`, `comap_id`, `comap_apply`); completions:
  `InfinitePlace.Completion` is a one-field structure over `v.1.Completion = Completion (WithAbs v.1)`
  (`InfinitePlace.Completion.equiv`); `WithAbs (w.comap e).1 ≃+* WithAbs w.1` along `e` preserves the absolute value, so
  `UniformSpace.Completion.mapRingEquiv` with continuity from the isometry, wrapped by `equiv`; compatibility with
  `algebraMap k₀`, `algebraMap k` (the `hF` of (s1)-(s3)).
- **(s6) finite places** (sized ~70 lines): `HeightOneSpectrum (𝓞 k) ≃ HeightOneSpectrum (𝓞 k₀)` by Mathlib's
  `IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv` with `NumberField.RingOfIntegers.mapRingEquiv e.symm`; the
  valuations agree along `e` (search Mathlib for the `equivOfRingEquiv` valuation lemma first; else the uniformizer
  argument of run 0627Z's `FFUniv.valuation_transport` for DVRs, localized at the prime); `adicCompletion` iso as
  run 0627Z's `kvB` (`adicCompletion.equiv`, `mapRingEquiv`, `continuous_of_valued_eq`).
- **(s7) assembly** (~60 lines): transported families `jinf₀`, `jfin₀` by `Equiv.piCongrLeft` over the place
  equivalences (run 0827Z's `FFUniv.lowerFamily` pattern), each `jLow` of the original; `Sha A jinf jfin` maps into
  `Sha (lowerS e A) jinf₀ jfin₀` by `h1Low` (`h1Low_res`, `h1Low_zero`), injectively (`h1Low_injective`); finiteness from
  `ShaAVMainA.readerA_claim0` at `k₀`; then the manifest: the module needs the FunctionFieldBSD universe modules
  (Mathlib only, but `FFUnivAVLower` imports `Readings.FFBSDA`): put them on line O-shaav-h1 as `Closure.*` copies
  and check that the coverage count there does not pick up `Readings.FFBSDA`'s claims (if it does, import only a
  copy of reader A's `AbelianVariety` structure through a new module, or move the universe tools off `Readings`).
