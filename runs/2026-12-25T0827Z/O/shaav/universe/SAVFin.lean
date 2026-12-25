import Closure.SAVUnivInf
import Closure.FFUnivComplLower

/-!
# ShaAV reader A across universes: finite places (row O176; the Dedekind-domain lemmas are a general tool)

Run 2026-12-25T0827Z, piece (s6) of `runs/2026-12-25T0827Z/O/shaav/UNIVERSE_ROUTE.md`. Mathlib only.
* `idealE f` (general): ideals along a ring isomorphism, as a `MulEquiv` (`Ideal.map`, `Ideal.map_mul`);
* **`intValuation_transport`**, **`valuation_transport_dd`** (general): the `v`-adic (int) valuation of a Dedekind
  domain along a ring isomorphism `f : R₀ ≃+* R` and compatible fraction fields, at `HeightOneSpectrum.equivOfRingEquiv`
  (Mathlib's `multiplicity_map_eq` on ideals; no such lemma in Mathlib at the pin);
* `withValF`, **`fE`** (adic completions along the isomorphism), **`fE_alg`**;
* `finEquiv e`: finite places of number fields along `e`, with `fE` at `𝓞 k`.
-/

universe w v

open NumberField IsDedekindDomain

namespace SAVUniv

section DD

variable {R₀ R : Type*} [CommRing R₀] [CommRing R] (f : R₀ ≃+* R)

/-- Ideals along a ring isomorphism, as monoids. -/
def idealE : Ideal R₀ ≃* Ideal R where
  toFun I := I.map f
  invFun J := J.map f.symm
  left_inv I := by
    change (I.map (f : R₀ →+* R)).map (f.symm : R →+* R₀) = I
    rw [Ideal.map_map]
    convert Ideal.map_id I using 2
    ext x
    simp
  right_inv J := by
    change (J.map (f.symm : R →+* R₀)).map (f : R₀ →+* R) = J
    rw [Ideal.map_map]
    convert Ideal.map_id J using 2
    ext x
    simp
  map_mul' I J := Ideal.map_mul f I J

variable [IsDedekindDomain R₀] [IsDedekindDomain R]

/-- **The `v`-adic valuation of a Dedekind domain along a ring isomorphism.** -/
theorem intValuation_transport (v : HeightOneSpectrum R) (r : R₀) :
    (HeightOneSpectrum.equivOfRingEquiv f.symm v).intValuation r = v.intValuation (f r) := by
  by_cases hr : r = 0
  · rw [hr, map_zero, map_zero, map_zero]
  have hr' : f r ≠ 0 := (map_ne_zero_iff f f.injective).mpr hr
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hr,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hr']
  congr 3
  rw [← multiplicity_map_eq (idealE f)]
  change multiplicity (((v.asIdeal.comap (f.symm.symm : R₀ →+* R))).map (f : R₀ →+* R))
    ((Ideal.span {r}).map (f : R₀ →+* R)) = _
  rw [Ideal.map_span, Set.image_singleton]
  congr 1
  exact Ideal.map_comap_eq_self_of_equiv f v.asIdeal

variable {K₀ K : Type*} [Field K₀] [Field K] [Algebra R₀ K₀] [IsFractionRing R₀ K₀] [Algebra R K]
  [IsFractionRing R K] (eK : K₀ ≃+* K) (hK : ∀ r : R₀, eK (algebraMap R₀ K₀ r) = algebraMap R K (f r))

include hK in
/-- **The `v`-adic valuation on fraction fields along compatible isomorphisms.** -/
theorem valuation_transport_dd (v : HeightOneSpectrum R) (a : K₀) :
    (HeightOneSpectrum.equivOfRingEquiv f.symm v).valuation K₀ a = v.valuation K (eK a) := by
  obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := R₀) a
  rw [map_div₀, map_div₀, map_div₀, hK, hK, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_transport, intValuation_transport]

variable (v : HeightOneSpectrum R)

/-- `K₀` and `K` with corresponding valuations. -/
noncomputable def withValF :
    WithVal ((HeightOneSpectrum.equivOfRingEquiv f.symm v).valuation K₀) ≃+* WithVal (v.valuation K) :=
  (WithVal.equiv _).trans (eK.trans (WithVal.equiv _).symm)

include hK in
theorem valued_withValF (y : WithVal ((HeightOneSpectrum.equivOfRingEquiv f.symm v).valuation K₀)) :
    Valued.v (withValF f eK v y) = Valued.v y :=
  (valuation_transport_dd f eK hK v _).symm

/-- **Adic completions along the isomorphism.** -/
noncomputable def fE (hK : ∀ r : R₀, eK (algebraMap R₀ K₀ r) = algebraMap R K (f r)) :
    (HeightOneSpectrum.equivOfRingEquiv f.symm v).adicCompletion K₀ ≃+* v.adicCompletion K :=
  (HeightOneSpectrum.adicCompletion.equiv _ _).trans
    ((UniformSpace.Completion.mapRingEquiv (withValF f eK v)
      (FFUniv.continuous_of_valued_eq _ (valued_withValF f eK hK v))
      (FFUniv.continuous_of_valued_eq (withValF f eK v).symm (fun y => by
        rw [← valued_withValF f eK hK v, RingEquiv.apply_symm_apply]))).trans
      (HeightOneSpectrum.adicCompletion.equiv _ _).symm)

include hK in
/-- **`fE` is compatible with the maps from the fraction fields.** -/
theorem fE_alg (a : K₀) :
    fE f eK v hK (algebraMap K₀ ((HeightOneSpectrum.equivOfRingEquiv f.symm v).adicCompletion K₀) a) =
      algebraMap K (v.adicCompletion K) (eK a) := by
  have hc := FFUniv.continuous_of_valued_eq _ (valued_withValF f eK hK v)
  change (HeightOneSpectrum.adicCompletion.equiv _ _).symm (UniformSpace.Completion.mapRingHom
    (withValF f eK v).toRingHom hc (((WithVal.equiv ((HeightOneSpectrum.equivOfRingEquiv f.symm v).valuation
      K₀)).symm a : WithVal _) : UniformSpace.Completion _)) = _
  exact (congrArg _ (UniformSpace.Completion.mapRingHom_coe (f := (withValF f eK v).toRingHom) hc _)).trans rfl

end DD

end SAVUniv
