# Writer brief: Hecke reader B at every universe (row O174, run 2026-12-16T1027Z)

Goal: remove the hypothesis `hsm` of `TargetO.HAHecke.B.hecke_closes_B_of_small` (and of `..._omit_...`,
`..._exists_...`) by proving `TargetO.HAHecke.B.SmallModel χ` for every number field `K : Type u` and every
`χ : ReaderHAB.FinOrdHecke K`. Then state the three closures with no extra hypothesis, in the gate's form:

```lean
theorem hecke_closes_B_univ
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke := ...
theorem hecke_omit_closes_B_univ (h : type_of% @...exists_heckeLFunction) : type_of% @ReaderHAB.reading_hecke_omit := ...
theorem hecke_exists_closes_B_univ (h : type_of% @...exists_heckeLFunction) : type_of% @ReaderHAB.reading_hecke_exists := ...
```
(no `.{0}`; the universe of `K` must stay a universe parameter of the closure theorem).

Read first: `runs/2026-12-16T0827Z/O/heckeartin/closure/Hecke.lean` (lines 376-495: `SmallModel`,
`uniformizer_val`, `value_indep`, `smallModel_of_type`, `hecke_*_closes_B_of_small`), `.../closure/ArtinUniv.lean`
(lines 55-110: `hsMap`, `mem_hsMap`, `hsEquiv`, `card_quot`; lines 296-337: the small model `ιK.fieldRange` of a
number field in `ℂ` and `NumberField.of_ringEquiv`), the reading `.../B/reading.lean`, and the frozen file
`/home/claude/ext/oai/lean/ComparatorChallenges/HeckeArtin.lean`.

Mathlib (OpenAI's pin d13f23b) has no transport of adèles along a field isomorphism; that is what you build.

## Plan
Let `K : Type u` be a number field, `ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift`, `K' := ι.fieldRange` (in `Type`),
`e : K ≃+* K' := ι.equivFieldRange.toRingEquiv`, `NumberField K'` by `NumberField.of_ringEquiv _ _ e`,
`eO := RingOfIntegers.mapRingEquiv e : 𝓞 K ≃+* 𝓞 K'`, `σ := hsEquiv eO` (from `Closure.HAArtinUniv`). Do steps 1-5
for a general ring isomorphism `e : K ≃+* K'` of number fields in arbitrary universes where convenient.

1. **Valuations.** `(σ v).valuation K' (e x) = v.valuation K x` for `x : K`. Route: `IsFractionRing` (x = a/b with
   a, b in `𝓞 K`), `valuation_of_algebraMap`, then `intValuation`: both sides are determined by
   `intValuation_le_pow_iff_mem` and `mem_hsMap` (powers of ideals commute with `comap` along a ring isomorphism).
2. **Local isomorphism.** `loc v : v.adicCompletion K →+* (σ v).adicCompletion K'` (and the inverse direction, or
   a `RingEquiv`), the completion map of `e` (an isometry of the valued fields by step 1;
   `UniformSpace.Completion.mapRingHom`, `WithVal.congr`/`WithVal.map`), continuous, with
   `Valued.v (loc v x) = Valued.v x` for every `x` (equal on the dense image of `K` by step 1 and
   `valuedAdicCompletion_eq_valuation'`; both sides continuous, `Valued.continuous_extension`; extend by
   `UniformSpace.Completion.induction_on` and `isClosed_eq`). Bijective (inverse from `e.symm`, same construction).
3. **Adèle map.** A continuous ring hom `T : AdeleRing (𝓞 K') K' →+* AdeleRing (𝓞 K) K` (from `e.symm`):
   infinite part: for `w : InfinitePlace K`, `τ w := w.comap e.symm.toRingHom : InfinitePlace K'`, and the
   completion map `(τ w).Completion → w.Completion` of the isometry `e.symm`; then the Pi map (continuous by
   `continuous_pi`); finite part: `RestrictedProduct.mapAlongRingHom` with index map `σ` (cofinite to cofinite: it
   is injective) and local maps the inverse local isomorphisms of step 2 (they map integers to integers by the
   valuation equality), continuous by `RestrictedProduct.mapAlong_continuous`. Lemmas:
   (a) `T (algebraMap K' _ y) = algebraMap K _ (e.symm y)`;
   (b) `T (AdeleRing.ofAdicCompletion (𝓞 K') K' (σ v) x) = AdeleRing.ofAdicCompletion (𝓞 K) K v (locInv v x)`
   (the finite component is a `mulSingle`; the other coordinates are `locInv 1 = 1`, using `σ` injective).
4. **The small character.** `ψ : OAI...HeckeCharacter K'`, `ψ.character := (Units.coeHom ℂ) ∘ χ.toChar ∘
   Units.map T` (continuity: `Units.map` of a continuous monoid hom is continuous on units), principal by 3(a) and
   `χ.trivial_on_principal`, finite order from `χ.finite_order`.
5. **SmallModel.** With `σ`: norms by `card_quot`/`Ideal.absNorm` (as in ArtinUniv's `absNorm_transport`);
   `IsUnramifiedAt ψ (σ v) ↔ χ.Unramified v` by 3(b) and the bijection of step 2 on units of valuation 1; the value
   at an `x` of valuation `exp (-1)` is `χ` at `locInv v x` (valuation `exp (-1)`), equal to the value at
   `uniformizer v` when unramified (copy `value_indep` and `uniformizer_val` from Hecke.lean, restated for
   `K : Type u`; only the universe changes). Conclude `smallModel_all : SmallModel χ` and the three closures from
   `hecke_closes_B_of_small` and its two siblings.

If a step is false as stated, stop and say exactly why. If a step needs a Mathlib fact that does not exist at this
pin and is long, isolate it as one named lemma with `sorry`, finish everything else, and report it.

## Practical
Prebuilt oleans in `/home/claude/w7` (modules `ComparatorChallenges.HeckeArtin`, `Readings.HAA`, `Readings.HAB`,
`Readings.HAC`, `Closure.HAHecke`, `Closure.HAArtinUniv`). Your file:
`/home/claude/formalization/runs/2026-12-16T1027Z/O/heckeuniv/HeckeUniv.lean`, module `Closure.HAHeckeUniv`,
namespace `TargetO.HAHeckeUniv`, imports `Mathlib`, `ComparatorChallenges.HeckeArtin`, `Readings.HAB`,
`Closure.HAHecke`, `Closure.HAArtinUniv`. Compile (one compile at a time on this 2-core machine):
`cd /home/claude/formalization && flock /tmp/pinlean.lock scripts/external/mk_module.sh /home/claude/w7 Closure.HAHeckeUniv /home/claude/formalization/runs/2026-12-16T1027Z/O/heckeuniv/HeckeUniv.lean`.
For quick experiments put scratch files in `/home/claude/w7/Scratch/` and compile the same way with another module
name. End the file with `#print axioms` of the three closure theorems. Standard axioms only; no `sorry` in the
closure theorems. Do not git commit. Budget about 90 minutes. Reply: file path, compile result, the axioms lines,
and anything left open (with the exact reason).
