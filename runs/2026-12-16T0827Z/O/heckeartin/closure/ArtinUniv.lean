import Mathlib
import ComparatorChallenges.HeckeArtin

/-!
# Closure Artin, universe transport (run 2026-12-16T0827Z, family 384)

The frozen `exists_artinLFunction` quantifies over `K F V : Type`; readers A (`k K V : Type*`) and
B (`k K : Type*`) quantify over all universes. This module transports the frozen statement to any
universes: a universe-polymorphic copy `ArtinFactorsU` of the frozen `HasArtinEulerFactors` (same
fields, same definitions), and `frozen_univ`: for `k K V` in any universes, the frozen statement
applied to small models (`k`, `K` embedded in `ℂ`, `V ≃ ℂⁿ`) gives `D` with `ArtinFactorsU ρ D`
and an `L` meromorphic on `ℂ`, with Euler product `∏ (D v s)⁻¹` on `Re s > 1`, regular off the
critical line in the strip.
-/

namespace TargetO.HAArtinUniv

open NumberField IsDedekindDomain

open OAI.NumberTheory.ExtendedRiemannHypothesis
  (IsLFunction RegularOffCriticalLine HasArtinEulerFactors inertiaInvariants)

universe u₁ u₂ u₃ u₄ u₅ u₆

section defs

variable {k : Type u₁} {K : Type u₂} [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] {V : Type u₃} [AddCommGroup V] [Module ℂ V]

/-- The frozen `inertiaInvariants`, any universes. -/
noncomputable def invU (ρ : Representation ℂ (K ≃ₐ[k] K) V) (w : HeightOneSpectrum (𝓞 K)) : Submodule ℂ V :=
  Representation.invariants (ρ.comp (w.asIdeal.inertia (K ≃ₐ[k] K)).subtype)

variable [IsGalois k K]

/-- The frozen `HasArtinEulerFactors`, any universes (same fields). -/
structure ArtinFactorsU (ρ : Representation ℂ (K ≃ₐ[k] K) V)
    (D : HeightOneSpectrum (𝓞 k) → ℂ → ℂ) : Prop where
  exists_prime (v : HeightOneSpectrum (𝓞 k)) :
    ∃ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal
  exists_frobenius (w : HeightOneSpectrum (𝓞 K)) :
    ∃ g : K ≃ₐ[k] K, IsArithFrobAt (𝓞 k) g w.asIdeal
  formula (v : HeightOneSpectrum (𝓞 k)) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal.LiesOver v.asIdeal) (g : K ≃ₐ[k] K) (hg : IsArithFrobAt (𝓞 k) g w.asIdeal) :
    ∃ h : ∀ x ∈ invU ρ w, ρ g x ∈ invU ρ w, ∀ s : ℂ,
      D v s = LinearMap.det (1 - ((v.asIdeal.absNorm : ℂ) ^ (-s)) • (ρ g).restrict h)

end defs

lemma of_frozen {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K] {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (K ≃ₐ[k] K) V} {D : HeightOneSpectrum (𝓞 k) → ℂ → ℂ}
    (hD : HasArtinEulerFactors ρ D) : ArtinFactorsU ρ D :=
  ⟨hD.exists_prime, hD.exists_frobenius, hD.formula⟩

/-! ## Primes along ring isomorphisms -/

section hs

variable {R : Type u₁} {R' : Type u₂} [CommRing R] [IsDedekindDomain R] [CommRing R']
  [IsDedekindDomain R']

/-- The image of a nonzero prime under a ring isomorphism. -/
def hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) : HeightOneSpectrum R' where
  asIdeal := P.asIdeal.comap f.symm
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    apply P.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have : f x ∈ P.asIdeal.comap f.symm := by
      rw [Ideal.mem_comap, RingEquiv.symm_apply_apply]; exact hx
    rw [h, Ideal.mem_bot] at this
    rw [Ideal.mem_bot]
    simpa using congrArg f.symm this

lemma mem_hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) (x : R') :
    x ∈ (hsMap f P).asIdeal ↔ f.symm x ∈ P.asIdeal := Iff.rfl

lemma hsMap_symm_hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) :
    hsMap f.symm (hsMap f P) = P := by
  apply HeightOneSpectrum.ext
  ext x
  rw [mem_hsMap, mem_hsMap, RingEquiv.symm_symm, RingEquiv.symm_apply_apply]

lemma hsMap_hsMap_symm (f : R ≃+* R') (P : HeightOneSpectrum R') :
    hsMap f (hsMap f.symm P) = P := by
  apply HeightOneSpectrum.ext
  ext x
  rw [mem_hsMap, mem_hsMap, RingEquiv.symm_symm, RingEquiv.apply_symm_apply]

/-- Nonzero primes correspond along a ring isomorphism. -/
def hsEquiv (f : R ≃+* R') : HeightOneSpectrum R ≃ HeightOneSpectrum R' where
  toFun := hsMap f
  invFun := hsMap f.symm
  left_inv := hsMap_symm_hsMap f
  right_inv := hsMap_hsMap_symm f

lemma card_quot (f : R ≃+* R') (I : Ideal R) :
    Nat.card (R' ⧸ I.comap f.symm) = Nat.card (R ⧸ I) :=
  (Nat.card_congr (Ideal.quotientEquiv I _ f (Ideal.comap_symm f)).toEquiv).symm

end hs

/-! ## Galois groups along compatible field isomorphisms -/

section gal

variable {k : Type u₁} {K : Type u₂} {k' : Type u₃} {K' : Type u₄} [Field k] [Field K] [Field k']
  [Field K'] [Algebra k K] [Algebra k' K']

/-- `σ ↦ e_K ∘ σ ∘ e_K⁻¹`. -/
def galMap (ek : k ≃+* k') (eK : K ≃+* K')
    (hc : ∀ x, eK (algebraMap k K x) = algebraMap k' K' (ek x)) (σ : K ≃ₐ[k] K) :
    K' ≃ₐ[k'] K' :=
  AlgEquiv.ofRingEquiv (f := eK.symm.trans (σ.toRingEquiv.trans eK)) (fun y => by
    obtain ⟨x, rfl⟩ := ek.surjective y
    rw [← hc]
    simp)

variable {ek : k ≃+* k'} {eK : K ≃+* K'} (hc : ∀ x, eK (algebraMap k K x) = algebraMap k' K' (ek x))

lemma galMap_apply (σ : K ≃ₐ[k] K) (y : K') : galMap ek eK hc σ y = eK (σ (eK.symm y)) := rfl

include hc in
lemma hc_symm : ∀ x, eK.symm (algebraMap k' K' x) = algebraMap k K (ek.symm x) := by
  intro x
  obtain ⟨x, rfl⟩ := ek.surjective x
  rw [← hc, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

lemma galMap_galMap_symm (g : K' ≃ₐ[k'] K') :
    galMap ek eK hc (galMap ek.symm eK.symm (hc_symm hc) g) = g := by
  ext y
  simp [galMap_apply]

lemma galMap_symm_galMap (g : K ≃ₐ[k] K) :
    galMap ek.symm eK.symm (hc_symm hc) (galMap ek eK hc g) = g := by
  ext y
  simp [galMap_apply]

lemma galMap_one : galMap ek eK hc 1 = 1 := by
  ext y; simp [galMap_apply]

lemma galMap_mul (a b : K ≃ₐ[k] K) :
    galMap ek eK hc (a * b) = galMap ek eK hc a * galMap ek eK hc b := by
  ext y; simp [galMap_apply]

end gal

/-! ## Transport of the Euler-factor data -/

section transport

variable {k : Type u₁} {K : Type u₂} {k' : Type u₃} {K' : Type u₄} [Field k] [Field K] [Field k']
  [Field K'] [NumberField k] [NumberField K] [NumberField k'] [NumberField K']
  [Algebra k K] [Algebra k' K'] [IsGalois k K] [IsGalois k' K']
  {ek : k ≃+* k'} {eK : K ≃+* K'} (hc : ∀ x, eK (algebraMap k K x) = algebraMap k' K' (ek x))

local notation "Ek" => RingOfIntegers.mapRingEquiv ek
local notation "EK" => RingOfIntegers.mapRingEquiv eK

include hc in
lemma alg_compat (x : 𝓞 k) :
    algebraMap (𝓞 k') (𝓞 K') (Ek x) = EK (algebraMap (𝓞 k) (𝓞 K) x) :=
  RingOfIntegers.ext (hc (x : k)).symm

include hc in
lemma alg_compat_symm (y : 𝓞 k') :
    (EK).symm (algebraMap (𝓞 k') (𝓞 K') y) = algebraMap (𝓞 k) (𝓞 K) ((Ek).symm y) := by
  obtain ⟨x, rfl⟩ := (Ek).surjective y
  rw [alg_compat hc, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

lemma smul_compat (σ : K ≃ₐ[k] K) (x : 𝓞 K) : galMap ek eK hc σ • EK x = EK (σ • x) :=
  RingOfIntegers.ext (by
    show galMap ek eK hc σ (eK (x : K)) = eK (σ (x : K))
    rw [galMap_apply, RingEquiv.symm_apply_apply])

include hc in
lemma under_transport (w : HeightOneSpectrum (𝓞 K)) :
    (hsMap EK w).asIdeal.under (𝓞 k') = (w.asIdeal.under (𝓞 k)).comap (Ek).symm := by
  ext y
  rw [Ideal.under, Ideal.mem_comap, mem_hsMap, alg_compat_symm hc, Ideal.mem_comap, Ideal.under,
    Ideal.mem_comap]

lemma absNorm_transport (v : HeightOneSpectrum (𝓞 k)) :
    Ideal.absNorm (hsMap Ek v).asIdeal = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact card_quot _ _

include hc in
lemma liesOver_transport (v : HeightOneSpectrum (𝓞 k)) (w : HeightOneSpectrum (𝓞 K)) :
    (hsMap EK w).asIdeal.LiesOver (hsMap Ek v).asIdeal ↔ w.asIdeal.LiesOver v.asIdeal := by
  rw [Ideal.liesOver_iff, Ideal.liesOver_iff, under_transport hc]
  constructor
  · intro h
    exact Ideal.comap_injective_of_surjective _ (Ek).symm.surjective h
  · intro h
    show v.asIdeal.comap (Ek).symm = _
    rw [h]

lemma frob_transport (σ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) :
    IsArithFrobAt (𝓞 k) σ w.asIdeal ↔
      IsArithFrobAt (𝓞 k') (galMap ek eK hc σ) (hsMap EK w).asIdeal := by
  change (∀ x : 𝓞 K, σ • x - x ^ Nat.card (𝓞 k ⧸ w.asIdeal.under (𝓞 k)) ∈ w.asIdeal) ↔
    (∀ y : 𝓞 K', galMap ek eK hc σ • y - y ^ Nat.card (𝓞 k' ⧸ (hsMap EK w).asIdeal.under (𝓞 k')) ∈
      (hsMap EK w).asIdeal)
  rw [under_transport hc, card_quot, (EK).surjective.forall]
  refine forall_congr' fun x => ?_
  rw [mem_hsMap, smul_compat hc, ← map_pow, ← map_sub, RingEquiv.symm_apply_apply]

lemma inertia_transport (σ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) :
    σ ∈ w.asIdeal.inertia (K ≃ₐ[k] K) ↔
      galMap ek eK hc σ ∈ (hsMap EK w).asIdeal.inertia (K' ≃ₐ[k'] K') := by
  change (∀ x : 𝓞 K, σ • x - x ∈ w.asIdeal) ↔
    (∀ y : 𝓞 K', galMap ek eK hc σ • y - y ∈ (hsMap EK w).asIdeal)
  rw [(EK).surjective.forall]
  refine forall_congr' fun x => ?_
  rw [mem_hsMap, smul_compat hc, ← map_sub, RingEquiv.symm_apply_apply]

variable {V : Type u₅} {V' : Type u₆} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] (eV : V ≃ₗ[ℂ] V')
  {ρ : Representation ℂ (K ≃ₐ[k] K) V} {ρ' : Representation ℂ (K' ≃ₐ[k'] K') V'}
  (hρ : ∀ g x, ρ' (galMap ek eK hc g) (eV x) = eV (ρ g x))

include hρ in
lemma inv_transport (w : HeightOneSpectrum (𝓞 K)) :
    invU ρ' (hsMap EK w) = (invU ρ w).map (eV : V →ₗ[ℂ] V') := by
  ext y
  obtain ⟨x, rfl⟩ := eV.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  simp only [invU, Representation.mem_invariants, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype, Subtype.forall]
  constructor
  · intro H g hg
    apply eV.injective
    rw [← hρ]
    exact H _ ((inertia_transport hc g w).1 hg)
  · intro H g' hg'
    rw [← galMap_galMap_symm hc g'] at hg' ⊢
    rw [hρ, H _ ((inertia_transport hc _ w).2 hg')]

omit [NumberField k] [NumberField K] [NumberField k'] [NumberField K'] in
lemma det_transport (W : Submodule ℂ V) (W' : Submodule ℂ V')
    (hW : W' = W.map (eV : V →ₗ[ℂ] V')) (T : Module.End ℂ V) (T' : Module.End ℂ V')
    (hT : ∀ x, T' (eV x) = eV (T x)) (h : ∀ x ∈ W, T x ∈ W) (h' : ∀ x ∈ W', T' x ∈ W')
    (c : ℂ) :
    LinearMap.det (1 - c • T.restrict h) = LinearMap.det (1 - c • T'.restrict h') := by
  subst hW
  rw [← LinearMap.det_conj (1 - c • T.restrict h) (eV.submoduleMap W)]
  congr 1
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  obtain ⟨x, rfl⟩ := (eV.submoduleMap W).surjective y
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.smul_apply, map_sub, map_smul, LinearEquiv.submoduleMap_apply,
    Submodule.coe_sub, Submodule.coe_smul, LinearMap.restrict_coe_apply, hT]


include hρ in
theorem transfer {D' : HeightOneSpectrum (𝓞 k') → ℂ → ℂ} (hD' : ArtinFactorsU ρ' D') :
    ArtinFactorsU ρ (fun v => D' (hsMap Ek v)) where
  exists_prime v := by
    obtain ⟨w', hw'⟩ := hD'.exists_prime (hsMap Ek v)
    refine ⟨hsMap (EK).symm w', ?_⟩
    rw [← liesOver_transport hc, hsMap_hsMap_symm]
    exact hw'
  exists_frobenius w := by
    obtain ⟨g', hg'⟩ := hD'.exists_frobenius (hsMap EK w)
    refine ⟨galMap ek.symm eK.symm (hc_symm hc) g', ?_⟩
    rw [frob_transport hc, galMap_galMap_symm]
    exact hg'
  formula v w hw g hg := by
    obtain ⟨h', hD⟩ := hD'.formula (hsMap Ek v) (hsMap EK w) ((liesOver_transport hc v w).2 hw)
      (galMap ek eK hc g) ((frob_transport hc g w).1 hg)
    have hW := inv_transport hc eV hρ w
    have h : ∀ x ∈ invU ρ w, ρ g x ∈ invU ρ w := by
      intro x hx
      have hx' : eV x ∈ invU ρ' (hsMap EK w) := by
        rw [hW]; exact Submodule.mem_map_of_mem hx
      have := h' _ hx'
      rw [hρ, hW, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at this
      exact this
    refine ⟨h, fun s => ?_⟩
    rw [hD s, absNorm_transport]
    exact (det_transport eV _ _ hW _ _ (hρ g) h h' _).symm

end transport

/-! ## Small models -/

/-- The frozen statement, transported to any universes (with `S = ∅`). -/
theorem frozen_univ
    (hfr : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction)
    (k : Type u₁) (K : Type u₂) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsGalois k K] (V : Type u₃) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (K ≃ₐ[k] K) V) :
    ∃ D : HeightOneSpectrum (𝓞 k) → ℂ → ℂ, ArtinFactorsU ρ D ∧
      ∃ L : ℂ → ℂ, MeromorphicOn L Set.univ ∧
        (∀ s : ℂ, 1 < s.re → HasProd (fun v => (D v s)⁻¹) (L s)) ∧ RegularOffCriticalLine L := by
  let ιk : k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ιK : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ek : k ≃+* ιk.fieldRange := ιk.equivFieldRange.toRingEquiv
  let eK : K ≃+* ιK.fieldRange := ιK.equivFieldRange.toRingEquiv
  let _ : NumberField ιk.fieldRange := NumberField.of_ringEquiv _ _ ek
  let _ : NumberField ιK.fieldRange := NumberField.of_ringEquiv _ _ eK
  let _ : Algebra ιk.fieldRange ιK.fieldRange :=
    (eK.toRingHom.comp ((algebraMap k K).comp ek.symm.toRingHom)).toAlgebra
  have hc : ∀ x, eK (algebraMap k K x) = algebraMap ιk.fieldRange ιK.fieldRange (ek x) := by
    intro x
    rw [RingHom.algebraMap_toAlgebra]
    simp
  have : IsGalois ιk.fieldRange ιK.fieldRange :=
    IsGalois.of_equiv_equiv (f := ek) (g := eK) (RingHom.ext fun x => (hc x).symm)
  let eV : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let ρ' : Representation ℂ (ιK.fieldRange ≃ₐ[ιk.fieldRange] ιK.fieldRange)
      (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun g => eV.conj (ρ (galMap ek.symm eK.symm (hc_symm hc) g))
      map_one' := by
        apply LinearMap.ext; intro y
        simp [LinearEquiv.conj_apply_apply, galMap_one]
      map_mul' := fun a b => by
        apply LinearMap.ext; intro y
        simp [LinearEquiv.conj_apply_apply, galMap_mul, Module.End.mul_apply] }
  have hρ : ∀ g x, ρ' (galMap ek eK hc g) (eV x) = eV (ρ g x) := by
    intro g x
    show eV.conj (ρ (galMap ek.symm eK.symm (hc_symm hc) (galMap ek eK hc g))) (eV x) = _
    rw [galMap_symm_galMap, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  obtain ⟨D', hD', hL⟩ := hfr _ _ _ ρ'
  obtain ⟨L, hLf, hreg⟩ := hL ∅
  refine ⟨fun v => D' (hsMap (RingOfIntegers.mapRingEquiv ek) v),
    transfer hc eV hρ (of_frozen hD'), L, hLf.nf.meromorphicOn, fun s hs => ?_, hreg⟩
  have hp : HasProd (fun v => (D' v s)⁻¹) (L s) := by simpa using hLf.euler s hs
  exact (hsEquiv (RingOfIntegers.mapRingEquiv ek)).hasProd_iff.2 hp

end TargetO.HAArtinUniv

#print axioms TargetO.HAArtinUniv.frozen_univ
