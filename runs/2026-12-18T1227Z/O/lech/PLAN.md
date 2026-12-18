# O104 (Lech / Dutta corollary): closure plan against the frozen `OAI.Lech.dutta_domain` (run 2026-12-18T1227Z)

O104's line O-lech had a replay (PASSED 2026-12-02, 46862451992) but no closure was ever attempted (the row said
"Closures not attempted"). This run re-replayed the line for a build (50298200196, replay PASSED; leanchecker running
at 13:40Z) and read the frozen statement with `lib_probe.sh -p` (artifact `ext-build-O-lech`):

    OAI.Lech.dutta_domain : DuttaDomainClaim.{u}
    DuttaDomainClaim := ∀ (D : Type u) [CommRing D] [IsNoetherianRing D] [IsLocalRing D] [IsDomain D]
      [IsAdicComplete (maximalIdeal D) D] (p : ℕ) [Fact p.Prime] [CharP D p] (F : CochainComplex (ModuleCat D) ℤ),
      IsShortComplex D F →
        (∀ n (i : ℤ), IsFiniteLength D (homology (frobeniusComplex D p n F) i)) ∧
        Tendsto (duttaSequence D p F) atTop (𝓝 (duttaMultiplicity D p F)) ∧
        multiplicity D ≤ duttaMultiplicity D p F
    IsShortComplex R F : every F.X i free and finite; F.X i zero for i < -dimension R or 0 < i;
      every homology of finite length (`IsFiniteLength`); ¬ IsZero (F.homology 0)
    frobeniusComplex R p n F = ((ModuleCat.extendScalars (iterateFrobenius R p n)).mapHomologicalComplex _).obj F
    duttaSequence R p F n = p ^ (-(n * dimension R) : ℤ) * shortEuler R (frobeniusComplex R p n F)
    shortEuler R F = ∑ i ∈ range (dimension R + 1), (-1)^i * (length (F.homology (-i))).toNat
    duttaMultiplicity = limUnder atTop duttaSequence;  multiplicity A = limUnder atTop (normalizedColength A)
    normalizedColength A N = (dimension A)! * colength A N / N ^ dimension A,  colength = (length (A ⧸ m^N)).toNat
    dimension A = (WithBot.unbotD 0 (ringKrullDim A)).toNat

The frozen statement asserts the limit exists, so a reader's `c` (any value the reader's sequence tends to) is the
frozen `duttaMultiplicity` once the two sequences agree term by term; a reader's `e` is the frozen `multiplicity`.

## Bridges

1. **Hilbert–Samuel (done this run):** `HS.lean` (`Closure.LechHS`): `multiplicity_eq_A/B/C`, standard axioms at the
   pin. Each reader's predicate fixes the frozen `multiplicity R` (dimension = d, same sequence, `limUnder_eq`).
2. **Matrix complex ⇒ cochain complex (done this run, `Cx.lean`, `Closure.LechCx`: `chainOf` = `ChainComplex.of` on ℕ with `mulVecLin (D n)`, no casts; `cochainOf` = its `extend` along `ComplexShape.embeddingDownNat`; `isZero_cochainOf_pos`, `isZero_cochainOf_low`, `free_finite`; compiled at the pin; the construction below was the first idea, replaced by the extension):** from a reader's `FreeComplex R d` (ranks `r i`, matrices `D i`,
   `D i * D (i+1) = 0`) build `G : CochainComplex (ModuleCat R) ℤ` with `G.X (-i) = ModuleCat.of R (Fin (r i) → R)`
   (`i ≤ d`), `0` elsewhere, `G.d (-(i+1)) (-i) = mulVecLin (D i)`. Easiest construction: `CochainComplex.of` on
   `ℤ` with an `X : ℤ → ModuleCat R` defined by cases on `Int.toNat (-j)` and `d_comp_d` from `D_comp`; or build a
   `ChainComplex` on ℕ and use `ComplexShape.embeddingDownNat`/`ChainComplex.toCochain`-style reindexing if Mathlib
   has it at the pin (check `HomologicalComplex.extend`). Free, finite, bounded: immediate.
3. **Homology = the readers' Z/B quotient (next):** `HomologicalComplex.extendHomologyIso (chainOf …) embeddingDownNat (hn : f i = -i)` reduces to the ℕ-complex; then `K.isoSc' (i+1) i (i-1)` (and `sc' 1 0 0` at 0, where `d 0 0 = 0`) with `ChainComplex.of_d`, and `G.homology (-i) ≅ ModuleCat.of R (cycles i ⧸ comap … boundaries i)`
   as R-modules, via `HomologicalComplex.sc`, `ShortComplex.moduleCatHomologyIso` / `moduleCatLeftHomologyData`
   (homology ≅ ker g ⧸ range of f into ker g). Degree 0: `cycles 0 = ⊤` (no outgoing map). Lengths of isomorphic
   modules agree (`LinearEquiv.length_eq`); finite length = `IsFiniteLength` ⇔ `length ≠ ⊤` (`isFiniteLength_iff…`
   at the pin; check name); H₀ nonzero ⇔ ¬ IsZero.
4. **Frobenius base change commutes with the construction:** `frobeniusComplex R p n G ≅ G(F.frob p n)`: termwise
   `(Fin r → R) ⊗[R, Frob^n] R ≅ Fin r → R` (`ModuleCat.extendScalars` of a free module: `TensorProduct` with the
   base, `Finsupp`/`Pi` base change, e.g. `TensorProduct.piScalarRight` or `Module.Free` basis change), and the
   square with `mulVecLin (D i)` vs `mulVecLin ((D i).map (iterateFrobenius R p n))` commutes on basis vectors.
   Readers A, B map entries by `iterateFrobenius R p n`, reader C by `r ↦ r ^ (p ^ n)` (`iterateFrobenius_def`).
5. Compose: duttaSequence G = reader's sequence (degrees `-i ↔ i`, `p^(-(n d)) = ((p:ℝ)^(n d))⁻¹`, reader A divides),
   `c = duttaMultiplicity G` by `tendsto_nhds_unique`, and `e = multiplicity R ≤ c`.

Size estimate: 2 about 100 lines, 3 about 150, 4 about 200 (the base change of a free module along an
endomorphism and naturality are the work), 5 about 60. Readers' universes: A and C take `R : Type`, B `Type*`
(frozen is universe-polymorphic: fine). Manifest: add `Readings.Lech=runs/2026-12-18T1227Z/O/lech/Readings.lean`
(the three readings concatenated, code unchanged) and the closures to line O-lech when the closure is written.
