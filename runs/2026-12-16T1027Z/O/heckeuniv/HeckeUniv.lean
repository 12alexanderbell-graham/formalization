import Mathlib
import ComparatorChallenges.HeckeArtin
import Readings.HAB
import Closure.HAHecke
import Closure.HAArtinUniv

/-!
# Hecke reader B at every universe (run 2026-12-16T1027Z, row O174)

Removes the transport hypothesis `hsm` of `TargetO.HAHecke.B.hecke_*_closes_B_of_small`: for every
number field `K : Type u` and every `χ : ReaderHAB.FinOrdHecke K`, `smallModel_all : SmallModel χ`.

Construction, for a ring isomorphism `e : K ≃+* K'` of number fields (any universes):
* `valuation_hsMap`: `(σ v).valuation K' (e x) = v.valuation K x`, `σ = hsEquiv (mapRingEquiv e)`;
* `loc`: the completion of `e` at `v` (via `WithVal.congr`, uniformly continuous by `uc_of_val`),
  valuation-preserving (`loc_val`), with inverse `loc e.symm` (`loc_symm_loc`);
* `adeleMap : 𝔸_{K'} →+* 𝔸_K`, continuous: infinite part `infMap` (completions of the isometries
  `e.symm` at `w.comap e.symm`), finite part `finMap` (`RestrictedProduct.mapAlongRingHom` along `σ`);
  `adeleMap_algebraMap`, `adeleMap_ofAdic`;
* `smallChar e χ : HeckeCharacter K'` (`χ ∘ Units.map adeleMap`), with `smallChar_single`,
  `smallChar_unram`; `smallModel_of_equiv`; `smallModel_all` uses `K' = (IsAlgClosed.lift).fieldRange`.
Closures: `hecke_closes_B_univ`, `hecke_omit_closes_B_univ`, `hecke_exists_closes_B_univ`
(universe of `K` a universe parameter).
-/

namespace TargetO.HAHeckeUniv

open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis
open TargetO.HAArtinUniv (hsMap mem_hsMap hsEquiv card_quot)

universe u

/-! ## Step 0: valuation-preserving surjective ring homs are uniformly continuous -/

theorem uc_of_val {A B Γ : Type*} [Ring A] [Ring B] [LinearOrderedCommGroupWithZero Γ]
    [Valued A Γ] [Valued B Γ] (f : A →+* B) (hs : Function.Surjective f)
    (hf : ∀ x, Valued.v (f x) = Valued.v x) : UniformContinuous f := by
  refine uniformContinuous_of_continuousAt_zero f ?_
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
  intro γ
  obtain ⟨r, s, hr, hs0, hrs⟩ := Valuation.exists_div_eq_of_unit (Valued.v : Valuation B Γ) γ
  obtain ⟨r', rfl⟩ := hs r
  obtain ⟨s', rfl⟩ := hs s
  have hs0'' : 0 < (Valued.v : Valuation B Γ).restrict (f s') :=
    (Valuation.restrict_pos_iff _ _).2 hs0
  rw [hf] at hr hs0
  have hs0' : 0 < (Valued.v : Valuation A Γ).restrict s' := (Valuation.restrict_pos_iff _ _).2 hs0
  refine ⟨Units.mk0 ((Valued.v : Valuation A Γ).restrict r' /
    (Valued.v : Valuation A Γ).restrict s') ?_, fun x hx => ?_⟩
  · exact div_ne_zero (by rw [Ne, Valuation.restrict_eq_zero_iff]; exact hr.ne') hs0'.ne'
  · simp only [Set.mem_ofPred_eq, Units.val_mk0] at hx ⊢
    rw [← hrs, lt_div_iff₀ hs0'', ← map_mul, Valuation.restrict_lt_iff, ← map_mul, hf, hf]
    rw [lt_div_iff₀ hs0', ← map_mul, Valuation.restrict_lt_iff] at hx
    exact hx

/-! ## Step 1: valuations along a ring isomorphism -/

section val

variable {R : Type*} {R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R']
  [IsDedekindDomain R']

omit [IsDedekindDomain R] [IsDedekindDomain R'] in
theorem mem_pow_hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) (n : ℕ) (r : R) :
    f r ∈ (hsMap f P).asIdeal ^ n ↔ r ∈ P.asIdeal ^ n := by
  have : (hsMap f P).asIdeal = P.asIdeal.map f := Ideal.comap_symm f
  rw [this, ← Ideal.map_pow, ← Ideal.comap_symm, Ideal.mem_comap, RingEquiv.symm_apply_apply]

theorem exp_eq_of_le_iff {a b : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : a ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) : a = b := by
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at h ⊢
  rw [← WithZero.exp_log ha, ← WithZero.exp_zero, WithZero.exp_le_exp] at ha1
  have h1 := h (-WithZero.log a).toNat
  have h2 := h ((-WithZero.log a).toNat + 1)
  simp only [WithZero.exp_le_exp] at h1 h2
  congr 1
  push_cast at h2
  omega

theorem intValuation_hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) (r : R) :
    (hsMap f P).intValuation (f r) = P.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hfr : f r ≠ 0 := fun h0 => hr (f.injective (by rw [h0, map_zero]))
  refine (exp_eq_of_le_iff (P.intValuation_ne_zero r hr) ((hsMap f P).intValuation_ne_zero _ hfr)
    (P.intValuation_le_one r) fun n => ?_).symm
  rw [intValuation_le_pow_iff_mem, intValuation_le_pow_iff_mem, mem_pow_hsMap]

variable {K : Type*} {K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']

theorem valuation_hsMap (e : K ≃+* K') (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (hsMap (RingOfIntegers.mapRingEquiv e) v).valuation K' (e x) = v.valuation K x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hc : ∀ c : 𝓞 K, e (algebraMap (𝓞 K) K c) =
      algebraMap (𝓞 K') K' (RingOfIntegers.mapRingEquiv e c) := fun c => rfl
  rw [map_div₀, hc, hc, map_div₀, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, valuation_of_algebraMap, intValuation_hsMap, intValuation_hsMap]

end val

/-! ## Step 2: local isomorphisms -/

section loc

variable {K : Type*} {K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']
  (e : K ≃+* K') (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 K'))
  (h : ∀ x, w.valuation K' (e x) = v.valuation K x)

/-- `e` on the valued fields. -/
noncomputable def locW : WithVal (v.valuation K) ≃+* WithVal (w.valuation K') := WithVal.congr _ _ e

include h in
theorem locW_val (x : WithVal (v.valuation K)) : Valued.v (locW e v w x) = Valued.v x :=
  h x.ofVal

include h in
theorem locW_uc : UniformContinuous (locW e v w).toRingHom :=
  uc_of_val (locW e v w).toRingHom (locW e v w).surjective (locW_val e v w h)

/-- The completion of `e` at `v`. -/
noncomputable def loc : v.adicCompletion K →+* w.adicCompletion K' :=
  (adicCompletion.equiv K' w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom (locW e v w).toRingHom (locW_uc e v w h).continuous).comp
      (adicCompletion.equiv K v).toRingHom)

theorem loc_continuous : Continuous (loc e v w h) :=
  (adicCompletion.continuous_ofCompletion K' w).comp
    ((UniformSpace.Completion.continuous_map).comp (adicCompletion.continuous_toCompletion K v))

theorem loc_coe (x : K) : loc e v w h (x : v.adicCompletion K) = (e x : w.adicCompletion K') := by
  apply adicCompletion.ext
  show UniformSpace.Completion.mapRingHom (locW e v w).toRingHom (locW_uc e v w h).continuous
    ((WithVal.toVal (v.valuation K) x : WithVal (v.valuation K)) :
      UniformSpace.Completion (WithVal (v.valuation K))) = _
  rw [UniformSpace.Completion.mapRingHom_apply, UniformSpace.Completion.map_coe (locW_uc e v w h)]
  rfl

theorem loc_algebraMap (x : K) :
    loc e v w h (algebraMap K (v.adicCompletion K) x) = algebraMap K' (w.adicCompletion K') (e x) :=
  loc_coe e v w h x

open scoped WithZeroTopology in
theorem loc_val (x : v.adicCompletion K) : Valued.v (loc e v w h x) = Valued.v x := by
  refine (denseRange_algebraMap (K := K) (v := v)).induction_on x ?_ fun a => ?_
  · exact isClosed_eq ((Valued.continuous_valuation_of_surjective
      (valuedAdicCompletion_surjective K' w)).comp (loc_continuous e v w h))
      (Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective K v))
  · rw [loc_algebraMap]
    show Valued.v ((e a : K') : w.adicCompletion K') = Valued.v (a : v.adicCompletion K)
    rw [adicCompletion.valued_coe, adicCompletion.valued_coe, h]

include h in
theorem symm_val : ∀ y, v.valuation K (e.symm y) = w.valuation K' y := by
  intro y
  rw [← h, RingEquiv.apply_symm_apply]

theorem loc_symm_loc (x : v.adicCompletion K) :
    loc e.symm w v (symm_val e v w h) (loc e v w h x) = x := by
  refine (denseRange_algebraMap (K := K) (v := v)).induction_on x ?_ fun a => ?_
  · exact isClosed_eq ((loc_continuous _ _ _ _).comp (loc_continuous e v w h)) continuous_id
  · rw [loc_algebraMap, loc_algebraMap, RingEquiv.symm_apply_apply]

end loc

/-! ## Step 3: the adèle map -/

section inf

variable {K : Type*} {K' : Type*} [Field K] [Field K'] (e : K ≃+* K')

/-- `e.symm` on the normed fields at an infinite place `w` of `K` and its pullback to `K'`. -/
noncomputable def infW (w : InfinitePlace K) :
    WithAbs (w.comap (e.symm : K' →+* K)).1 →+* WithAbs w.1 :=
  WithAbs.map _ _ (e.symm : K' →+* K)

theorem infW_isometry (w : InfinitePlace K) : Isometry (infW e w) :=
  AddMonoidHomClass.isometry_of_norm _ fun _ => rfl

/-- The completion of `e.symm` at an infinite place. -/
noncomputable def infLoc (w : InfinitePlace K) :
    (w.comap (e.symm : K' →+* K)).Completion →+* w.Completion :=
  (InfinitePlace.Completion.equiv w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom (infW e w) (infW_isometry e w).continuous).comp
      (InfinitePlace.Completion.equiv _).toRingHom)

theorem infLoc_continuous (w : InfinitePlace K) : Continuous (infLoc e w) :=
  (InfinitePlace.Completion.continuous_ofCompletion w).comp
    (UniformSpace.Completion.continuous_map.comp
      (InfinitePlace.Completion.continuous_toCompletion _))

theorem infLoc_coe (w : InfinitePlace K) (y : K') :
    infLoc e w (y : (w.comap (e.symm : K' →+* K)).Completion) = (e.symm y : w.Completion) := by
  apply InfinitePlace.Completion.ext
  show UniformSpace.Completion.mapRingHom (infW e w) (infW_isometry e w).continuous
    ((WithAbs.toAbs _ y : WithAbs (w.comap (e.symm : K' →+* K)).1) :
      UniformSpace.Completion (WithAbs (w.comap (e.symm : K' →+* K)).1)) = _
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

/-- The infinite part of the adèle map. -/
noncomputable def infMap : InfiniteAdeleRing K' →+* InfiniteAdeleRing K :=
  RingHom.pi fun w => (infLoc e w).comp
    (Pi.evalRingHom (fun w' : InfinitePlace K' => w'.Completion) (w.comap (e.symm : K' →+* K)))

theorem infMap_continuous : Continuous (infMap e) :=
  continuous_pi fun w => (infLoc_continuous e w).comp (continuous_apply _)

theorem infMap_algebraMap (y : K') :
    infMap e (algebraMap K' (InfiniteAdeleRing K') y) = algebraMap K (InfiniteAdeleRing K) (e.symm y) :=
  funext fun w => infLoc_coe e w y

end inf

section fin

variable {K : Type*} {K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']
  (e : K ≃+* K')

/-- The local isomorphism at `v`. -/
noncomputable def locF (v : HeightOneSpectrum (𝓞 K)) :
    v.adicCompletion K →+* (hsMap (RingOfIntegers.mapRingEquiv e) v).adicCompletion K' :=
  loc e v _ (valuation_hsMap e v)

/-- Its inverse. -/
noncomputable def locInv (v : HeightOneSpectrum (𝓞 K)) :
    (hsMap (RingOfIntegers.mapRingEquiv e) v).adicCompletion K' →+* v.adicCompletion K :=
  loc e.symm _ v (symm_val e v _ (valuation_hsMap e v))

theorem locF_val (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    Valued.v (locF e v x) = Valued.v x :=
  loc_val _ _ _ _ x

theorem locInv_val (v : HeightOneSpectrum (𝓞 K))
    (x : (hsMap (RingOfIntegers.mapRingEquiv e) v).adicCompletion K') :
    Valued.v (locInv e v x) = Valued.v x :=
  loc_val _ _ _ _ x

theorem locInv_locF (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    locInv e v (locF e v x) = x :=
  loc_symm_loc _ _ _ _ x

theorem locInv_continuous (v : HeightOneSpectrum (𝓞 K)) : Continuous (locInv e v) :=
  loc_continuous _ _ _ _

theorem locInv_coe (v : HeightOneSpectrum (𝓞 K)) (y : K') :
    locInv e v (y : (hsMap (RingOfIntegers.mapRingEquiv e) v).adicCompletion K') =
      (e.symm y : v.adicCompletion K) :=
  loc_coe _ _ _ _ y

theorem locInv_maps (v : HeightOneSpectrum (𝓞 K)) :
    Set.MapsTo (locInv e v)
      ((hsMap (RingOfIntegers.mapRingEquiv e) v).adicCompletionIntegers K' : Set _)
      (v.adicCompletionIntegers K : Set _) := by
  intro x hx
  have hx' : Valued.v x ≤ 1 := hx
  show Valued.v (locInv e v x) ≤ 1
  rw [locInv_val]
  exact hx'

/-- The finite part of the adèle map. -/
noncomputable def finMap : FiniteAdeleRing (𝓞 K') K' →+* FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.mapAlongRingHom (fun w : HeightOneSpectrum (𝓞 K') => w.adicCompletion K')
    (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (B₁ := fun w => w.adicCompletionIntegers K') (B₂ := fun v => v.adicCompletionIntegers K)
    (hsMap (RingOfIntegers.mapRingEquiv e))
    (hsEquiv (RingOfIntegers.mapRingEquiv e)).injective.tendsto_cofinite
    (fun v => locInv e v) (Filter.Eventually.of_forall fun v => locInv_maps e v)

theorem finMap_apply (a : FiniteAdeleRing (𝓞 K') K') (v : HeightOneSpectrum (𝓞 K)) :
    finMap e a v = locInv e v (a (hsMap (RingOfIntegers.mapRingEquiv e) v)) := rfl

theorem finMap_continuous : Continuous (finMap e) :=
  RestrictedProduct.mapAlong_continuous _ _ _
    (hsEquiv (RingOfIntegers.mapRingEquiv e)).injective.tendsto_cofinite _
    (Filter.Eventually.of_forall fun v => locInv_maps e v) fun v => locInv_continuous e v

/-- The adèle map. -/
noncomputable def adeleMap : AdeleRing (𝓞 K') K' →+* AdeleRing (𝓞 K) K :=
  RingHom.prodMap (infMap e) (finMap e)

theorem adeleMap_continuous : Continuous (adeleMap e) :=
  (infMap_continuous e).prodMap (finMap_continuous e)

theorem adeleMap_algebraMap (y : K') :
    adeleMap e (algebraMap K' (AdeleRing (𝓞 K') K') y) =
      algebraMap K (AdeleRing (𝓞 K) K) (e.symm y) := by
  refine Prod.ext (infMap_algebraMap e y) (FiniteAdeleRing.ext _ fun v => ?_)
  exact locInv_coe e v y

theorem adeleMap_ofAdic (v : HeightOneSpectrum (𝓞 K))
    (x : (hsMap (RingOfIntegers.mapRingEquiv e) v).adicCompletion K') :
    adeleMap e (AdeleRing.ofAdicCompletion (𝓞 K') K' (hsMap (RingOfIntegers.mapRingEquiv e) v) x) =
      AdeleRing.ofAdicCompletion (𝓞 K) K v (locInv e v x) := by
  refine Prod.ext ?_ (FiniteAdeleRing.ext _ fun u => ?_)
  · show infMap e 1 = 1
    exact map_one _
  · show finMap e (FiniteAdeleRing.ofAdicCompletion K' _ x) u =
      FiniteAdeleRing.ofAdicCompletion K v (locInv e v x) u
    rw [finMap_apply]
    classical
    by_cases hu : u = v
    · subst hu
      have h1 : (FiniteAdeleRing.ofAdicCompletion K' (hsMap (RingOfIntegers.mapRingEquiv e) u) x)
          (hsMap (RingOfIntegers.mapRingEquiv e) u) = x :=
        RestrictedProduct.mulSingle_eq_same _ _ _
      have h2 : (FiniteAdeleRing.ofAdicCompletion K u (locInv e u x)) u = locInv e u x :=
        RestrictedProduct.mulSingle_eq_same _ _ _
      rw [h1, h2]
    · have hσ : hsMap (RingOfIntegers.mapRingEquiv e) u ≠ hsMap (RingOfIntegers.mapRingEquiv e) v :=
        fun h' => hu ((hsEquiv (RingOfIntegers.mapRingEquiv e)).injective h')
      have h1 : (FiniteAdeleRing.ofAdicCompletion K' (hsMap (RingOfIntegers.mapRingEquiv e) v) x)
          (hsMap (RingOfIntegers.mapRingEquiv e) u) = 1 :=
        RestrictedProduct.mulSingle_eq_of_ne _ _ hσ
      have h2 : (FiniteAdeleRing.ofAdicCompletion K v (locInv e v x)) u = 1 :=
        RestrictedProduct.mulSingle_eq_of_ne _ _ hu
      rw [h1, h2, map_one]

end fin

/-! ## Step 4: the small character -/

section char

open ReaderHAB

variable {K : Type u} [Field K] [NumberField K] {K' : Type} [Field K'] [NumberField K']
  (e : K ≃+* K')

/-- The adèle map on idèles. -/
noncomputable def ideleMap : Ideles K' →* IdeleGroup (𝓞 K) K :=
  Units.map (adeleMap e).toMonoidHom

theorem ideleMap_continuous : Continuous (ideleMap e) :=
  Units.continuous_map (adeleMap_continuous e)

/-- B's character `χ` of `K`, moved to `K'` along `e`, as a frozen `HeckeCharacter`. -/
noncomputable def smallChar (χ : FinOrdHecke K) : HeckeCharacter K' where
  character :=
    { toMonoidHom := (Units.coeHom ℂ).comp (χ.toChar.toMonoidHom.comp (ideleMap e))
      continuous_toFun := by
        exact Units.continuous_val.comp ((map_continuous χ.toChar).comp (ideleMap_continuous e)) }
  principal x := by
    show ((χ.toChar (ideleMap e (Units.map (algebraMap K' (AdeleRing (𝓞 K') K')).toMonoidHom x)) :
      ℂˣ) : ℂ) = 1
    have hx : ideleMap e (Units.map (algebraMap K' (AdeleRing (𝓞 K') K')).toMonoidHom x) =
        IdeleGroup.unitEmbedding (𝓞 K) K (Units.map e.symm.toMulEquiv.toMonoidHom x) := by
      apply Units.ext
      exact adeleMap_algebraMap e (x : K')
    rw [hx, χ.trivial_on_principal, Units.val_one]
  finite_order := by
    obtain ⟨n, hn, h⟩ := χ.finite_order
    refine ⟨n, hn, fun x => ?_⟩
    show ((χ.toChar (ideleMap e x) : ℂˣ) : ℂ) ^ n = 1
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

theorem smallChar_single (χ : FinOrdHecke K) (v : HeightOneSpectrum (𝓞 K))
    (x : ((hsMap (RingOfIntegers.mapRingEquiv e) v).adicCompletion K')ˣ) :
    (smallChar e χ).character (ideleSingle (hsMap (RingOfIntegers.mapRingEquiv e) v) x) =
      ((χ.toChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v
        (Units.map (locInv e v).toMonoidHom x)) : ℂˣ) : ℂ) := by
  rw [TargetO.HAHecke.ideleSingle_eq]
  show ((χ.toChar (ideleMap e (IdeleGroup.ofAdicCompletion (𝓞 K') K'
    (hsMap (RingOfIntegers.mapRingEquiv e) v) x)) : ℂˣ) : ℂ) = _
  congr 2
  apply Units.ext
  exact adeleMap_ofAdic e v (x : _)

end char

/-! ## Step 5: the small model -/

section small

open ReaderHAB

variable {K : Type u} [Field K] [NumberField K]

/-- Every completion has an element of valuation `exp (-1)`, so B's `uniformizer` is one. -/
theorem uniformizer_valU (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v (uniformizer v : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨y, hy⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K v (WithZero.exp (-1 : ℤ))
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact WithZero.exp_ne_zero hy.symm
  have h : ∃ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = WithZero.exp (-1 : ℤ) :=
    ⟨Units.mk0 y hy0, hy⟩
  unfold uniformizer
  rw [dite_cond_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- For an unramified character, the value at a uniformizer does not depend on its choice. -/
theorem value_indepU (χ : FinOrdHecke K) (v : HeightOneSpectrum (𝓞 K))
    (hu : χ.Unramified v) (x : (v.adicCompletion K)ˣ) (hx : Valued.v x.val = WithZero.exp (-1 : ℤ)) :
    χ.toChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) =
      χ.toChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v (uniformizer v)) := by
  have hϖ := uniformizer_valU v
  have hunit : Valued.v ((x * (uniformizer v)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_mul, map_mul, hx, Units.val_inv_eq_inv_val, map_inv₀, hϖ,
      mul_inv_cancel₀ (WithZero.exp_ne_zero)]
  have := hu _ hunit
  rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at this
  exact this

theorem absNorm_hsMap {K' : Type*} [Field K'] [NumberField K'] (e : K ≃+* K')
    (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm (hsMap (RingOfIntegers.mapRingEquiv e) v).asIdeal = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact card_quot _ _

theorem smallChar_unram {K' : Type} [Field K'] [NumberField K'] (e : K ≃+* K')
    (χ : FinOrdHecke K) (v : HeightOneSpectrum (𝓞 K)) :
    IsUnramifiedAt (smallChar e χ) (hsMap (RingOfIntegers.mapRingEquiv e) v) ↔ χ.Unramified v := by
  constructor
  · intro hU u hu
    have hx : Valued.v ((Units.map (locF e v).toMonoidHom u :
        ((hsMap (RingOfIntegers.mapRingEquiv e) v).adicCompletion K')ˣ) :
          (hsMap (RingOfIntegers.mapRingEquiv e) v).adicCompletion K') = 1 := by
      show Valued.v (locF e v u) = 1
      rw [locF_val]; exact hu
    have := hU _ hx
    rw [smallChar_single] at this
    have hu' : Units.map (locInv e v).toMonoidHom (Units.map (locF e v).toMonoidHom u) = u :=
      Units.ext (locInv_locF e v u)
    rw [hu'] at this
    exact Units.val_eq_one.1 this
  · intro hU x hx
    rw [smallChar_single, hU _ (by show Valued.v (locInv e v x) = 1; rw [locInv_val]; exact hx),
      Units.val_one]

/-- `SmallModel` from any isomorphism with a number field in `Type`. -/
theorem smallModel_of_equiv {K' : Type} [Field K'] [NumberField K'] (e : K ≃+* K')
    (χ : FinOrdHecke K) : TargetO.HAHecke.B.SmallModel χ :=
  ⟨K', inferInstance, inferInstance, smallChar e χ, hsEquiv (RingOfIntegers.mapRingEquiv e),
    fun v => ⟨absNorm_hsMap e v, smallChar_unram e χ v, fun hu x hx =>
      (smallChar_single e χ v x).trans (congrArg (fun z : ℂˣ => (z : ℂ))
        (value_indepU χ v hu _ ((locInv_val e v x.val).trans hx)))⟩⟩

/-- `SmallModel` holds for every number field in every universe (small model: the image in `ℂ`). -/
theorem smallModel_all (χ : FinOrdHecke K) : TargetO.HAHecke.B.SmallModel χ := by
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e : K ≃+* ι.fieldRange := ι.equivFieldRange.toRingEquiv
  let _ : NumberField ι.fieldRange := NumberField.of_ringEquiv _ _ e
  exact smallModel_of_equiv e χ

end small

/-! ## The closures, every universe -/

theorem hecke_closes_B_univ
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke :=
  TargetO.HAHecke.B.hecke_closes_B_of_small (fun _ _ _ χ => smallModel_all χ) h

theorem hecke_omit_closes_B_univ
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke_omit :=
  TargetO.HAHecke.B.hecke_omit_closes_B_of_small (fun _ _ _ χ => smallModel_all χ) h

theorem hecke_exists_closes_B_univ
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke_exists :=
  TargetO.HAHecke.B.hecke_exists_closes_B_of_small (fun _ _ _ χ => smallModel_all χ) h

end TargetO.HAHeckeUniv

#print axioms TargetO.HAHeckeUniv.smallModel_all
#print axioms TargetO.HAHeckeUniv.hecke_closes_B_univ
#print axioms TargetO.HAHeckeUniv.hecke_omit_closes_B_univ
#print axioms TargetO.HAHeckeUniv.hecke_exists_closes_B_univ
