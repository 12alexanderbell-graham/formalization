import Mathlib
import ComparatorChallenges.HeckeArtin
import Readings.HAA
import Readings.HAB
import Readings.HAC

/-!
# Hecke closures (run 2026-12-16T0827Z, family 384, Corollary `r:divisors`)

Frozen: `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`
(ComparatorChallenges/HeckeArtin.lean). Readings: `ReaderHAA/B/C.reading_hecke`, B's
`reading_hecke_omit`, `reading_hecke_exists`.

Common tool (`re_eq_half_of_frozen`): a function `f` meromorphic on a preconnected `U` containing
`Re s > 1` and the strip, whose Euler product on `Re s > 1` has the same factors as the frozen
`IsLFunction D S L`, equals `L` on `Re s > 1` (`HasProd.unique`), hence has the same order as `L`
at every point of `U` (identity theorem, `meromorphicOrderAt_eq_top_of_isPreconnected` applied to
`f - L`); at a strip point off the line `L` is in normal form and nonzero, so its order is `0`.

Results (all sorry-free, standard axioms):
* C: `C.hecke_closes_C` (C's fields are in `Type`; unconditional).
* B, fields in `Type`: `B.hecke_closes_B`, `B.hecke_omit_closes_B`, `B.hecke_exists_closes_B`
  (`.{0}` instances; unconditional).
* B, every universe: `B.hecke_*_closes_B_of_small`, given the transport hypothesis `B.SmallModel`
  (true at `Type` with the identity: `B.smallModel_of_type`).
* A, fields in `Type`: `A.hecke_closes_A_of_bridge`, given the ray-class-to-idèle dictionary
  `A.RayClassBridge` (not proved here); every universe: `A.hecke_closes_A_of_bridgeU` given
  `A.RayClassBridgeU` (implied at `Type` by `RayClassBridge`: `A.bridgeU_of_bridge`).
-/

namespace TargetO.HAHecke

open NumberField IsDedekindDomain Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Common tools -/

open scoped Classical in

/-- Identity theorem: `f`, `L` meromorphic on a preconnected `U ⊇ {Re s > 1}` that agree on
`Re s > 1` have the same order at every point of `U`. -/
theorem order_eq_of_agree {U : Set ℂ} (hU : IsPreconnected U)
    (hsub : ∀ s : ℂ, 1 < s.re → s ∈ U) {f L : ℂ → ℂ} (hf : MeromorphicOn f U)
    (hL : MeromorphicOn L U) (heq : ∀ s : ℂ, 1 < s.re → f s = L s) {z : ℂ} (hz : z ∈ U) :
    meromorphicOrderAt f z = meromorphicOrderAt L z := by
  have h2 : (2 : ℂ) ∈ U := hsub 2 (by norm_num)
  have htop : meromorphicOrderAt (f - L) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : ∀ᶠ w in 𝓝 (2 : ℂ), 1 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun w hw => by simp [heq w hw]
  have := (hf.sub hL).meromorphicOrderAt_eq_top_of_isPreconnected hU h2 hz htop
  rw [meromorphicOrderAt_eq_top_iff] at this
  exact meromorphicOrderAt_congr (this.mono fun w hw => by simpa [sub_eq_zero] using hw)

/-- The frozen data for one character, as returned by `exists_heckeLFunction K χ`. -/
abbrev FrozenData {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K) : Prop :=
  ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
/-- Main tool. Let `E v s` be Euler factors that agree with the frozen factors (with `S` omitted)
for every frozen `D` with `HasHeckeEulerFactors χ D`. Then every `f` meromorphic on a preconnected
`U` (containing `Re s > 1` and the strip) with Euler product `E` on `Re s > 1` has order `0` at
every strip point off the critical line. -/
theorem re_eq_half_of_frozen {χ : HeckeCharacter K} (hfz : FrozenData χ)
    (S : Finset (FinitePrime K)) (E : FinitePrime K → ℂ → ℂ)
    (hE : ∀ D, HasHeckeEulerFactors χ D → ∀ v s, 1 < s.re →
      E v s = if v ∈ S then 1 else (D v s)⁻¹)
    {U : Set ℂ} (hU : IsPreconnected U) (hsub : ∀ s : ℂ, 1 < s.re → s ∈ U)
    (hstrip : ∀ s : ℂ, 0 < s.re → s.re < 1 → s ∈ U)
    {f : ℂ → ℂ} (hf : MeromorphicOn f U) (hprod : ∀ s : ℂ, 1 < s.re → HasProd (fun v => E v s) (f s))
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hord : meromorphicOrderAt f s ≠ 0) :
    s.re = 1 / 2 := by
  obtain ⟨D, hD, hall⟩ := hfz
  obtain ⟨L, hL, -, hreg⟩ := hall S
  by_contra hne
  apply hord
  have heq : ∀ w : ℂ, 1 < w.re → f w = L w := by
    intro w hw
    refine (hprod w hw).unique ?_
    have := hL.euler w hw
    convert this using 2 with v
    exact hE D hD v w hw
  rw [order_eq_of_agree hU hsub hf (hL.nf.meromorphicOn.mono_set (Set.subset_univ U)) heq
    (hstrip s h0 h1)]
  exact (hL.nf (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff.2 (hreg s h0 h1 hne).2

open scoped Classical in
/-- Existence: with factors as in `re_eq_half_of_frozen`, the frozen `L` is a meromorphic function
on `ℂ` with Euler product `E` on `Re s > 1`. -/
theorem exists_of_frozen {χ : HeckeCharacter K} (hfz : FrozenData χ)
    (S : Finset (FinitePrime K)) (E : FinitePrime K → ℂ → ℂ)
    (hE : ∀ D, HasHeckeEulerFactors χ D → ∀ v s, 1 < s.re →
      E v s = if v ∈ S then 1 else (D v s)⁻¹) :
    ∃ f : ℂ → ℂ, MeromorphicOn f Set.univ ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun v => E v s) (f s) := by
  obtain ⟨D, hD, hall⟩ := hfz
  obtain ⟨L, hL, -, -⟩ := hall S
  refine ⟨L, hL.nf.meromorphicOn, fun s hs => ?_⟩
  convert hL.euler s hs using 2 with v
  exact hE D hD v s hs

open scoped Classical in
/-- `re_eq_half_of_frozen` with the Euler product indexed by a type in bijection with the primes
(used to transport from a number field in a higher universe). -/
theorem re_eq_half_of_frozen_equiv {ι : Type*} {χ : HeckeCharacter K} (hfz : FrozenData χ)
    (σ : ι ≃ FinitePrime K) (S : Finset (FinitePrime K)) (E : ι → ℂ → ℂ)
    (hE : ∀ D, HasHeckeEulerFactors χ D → ∀ i s, 1 < s.re →
      E i s = if σ i ∈ S then 1 else (D (σ i) s)⁻¹)
    {U : Set ℂ} (hU : IsPreconnected U) (hsub : ∀ s : ℂ, 1 < s.re → s ∈ U)
    (hstrip : ∀ s : ℂ, 0 < s.re → s.re < 1 → s ∈ U)
    {f : ℂ → ℂ} (hf : MeromorphicOn f U) (hprod : ∀ s : ℂ, 1 < s.re → HasProd (fun i => E i s) (f s))
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hord : meromorphicOrderAt f s ≠ 0) :
    s.re = 1 / 2 :=
  re_eq_half_of_frozen hfz S (fun v w => E (σ.symm v) w)
    (fun D hD v w hw => by rw [hE D hD (σ.symm v) w hw, σ.apply_symm_apply])
    hU hsub hstrip hf (fun w hw => by exact (σ.symm.hasProd_iff).2 (hprod w hw)) h0 h1 hord

open scoped Classical in
theorem exists_of_frozen_equiv {ι : Type*} {χ : HeckeCharacter K} (hfz : FrozenData χ)
    (σ : ι ≃ FinitePrime K) (S : Finset (FinitePrime K)) (E : ι → ℂ → ℂ)
    (hE : ∀ D, HasHeckeEulerFactors χ D → ∀ i s, 1 < s.re →
      E i s = if σ i ∈ S then 1 else (D (σ i) s)⁻¹) :
    ∃ f : ℂ → ℂ, MeromorphicOn f Set.univ ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun i => E i s) (f s) := by
  obtain ⟨f, hf, hp⟩ := exists_of_frozen hfz S (fun v w => E (σ.symm v) w)
    (fun D hD v w hw => by rw [hE D hD (σ.symm v) w hw, σ.apply_symm_apply])
  exact ⟨f, hf, fun w hw => (σ.symm.hasProd_iff).1 (hp w hw)⟩

/-- The local embedding used by Mathlib's idèle group is the frozen `ideleSingle`. -/
theorem ideleSingle_eq (v : FinitePrime K) (x : (v.adicCompletion K)ˣ) :
    ideleSingle v x = IdeleGroup.ofAdicCompletion (𝓞 K) K v x := by
  apply Units.ext
  rfl

/-- A unit of valuation `≥ exp (-1)` and `< 1` has valuation `exp (-1)`. -/
theorem eq_exp_neg_one {a : WithZero (Multiplicative ℤ)} (h1 : WithZero.exp (-1 : ℤ) ≤ a) (h2 : a < 1) :
    a = WithZero.exp (-1 : ℤ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (le_antisymm h1 zero_le)
  rw [← WithZero.exp_log ha] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
  congr 1
  omega

/-! ## Reader B -/

namespace B

open ReaderHAB

/-- B's idelic character as a frozen `HeckeCharacter` (compose with `ℂˣ → ℂ`). -/
noncomputable def toFrozen (χ : FinOrdHecke K) : HeckeCharacter K where
  character :=
    { toMonoidHom := (Units.coeHom ℂ).comp χ.toChar.toMonoidHom
      continuous_toFun := by exact Units.continuous_val.comp (map_continuous χ.toChar) }
  principal x := by
    show ((χ.toChar (IdeleGroup.unitEmbedding (𝓞 K) K x) : ℂˣ) : ℂ) = 1
    rw [χ.trivial_on_principal x, Units.val_one]
  finite_order := by
    obtain ⟨n, hn, h⟩ := χ.finite_order
    refine ⟨n, hn, fun x => ?_⟩
    show ((χ.toChar x : ℂˣ) : ℂ) ^ n = 1
    rw [← Units.val_pow_eq_pow_val, h x, Units.val_one]

theorem toFrozen_apply (χ : FinOrdHecke K) (x : Ideles K) :
    (toFrozen χ).character x = ((χ.toChar x : ℂˣ) : ℂ) := rfl

theorem unramified_iff (χ : FinOrdHecke K) (v : FinitePrime K) :
    IsUnramifiedAt (toFrozen χ) v ↔ χ.Unramified v := by
  unfold IsUnramifiedAt FinOrdHecke.Unramified
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [ideleSingle_eq, toFrozen_apply, Units.val_eq_one]

theorem uniformizer_spec (χ : HeckeCharacter K) (D : FinitePrime K → ℂ → ℂ)
    (hD : HasHeckeEulerFactors χ D) (v : FinitePrime K) :
    Valued.v (uniformizer v : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  have h := hD.exists_uniformizer v
  unfold uniformizer
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem eulerFactor_eq (χ : FinOrdHecke K) (D : FinitePrime K → ℂ → ℂ)
    (hD : HasHeckeEulerFactors (toFrozen χ) D) (v : FinitePrime K) (s : ℂ) :
    χ.eulerFactor v s = (D v s)⁻¹ := by
  rw [hD.formula v (uniformizer v) (uniformizer_spec _ D hD v) s]
  unfold FinOrdHecke.eulerFactor
  by_cases h : χ.Unramified v
  · rw [if_pos h, if_pos ((unramified_iff χ v).2 h), ideleSingle_eq, toFrozen_apply]
  · rw [if_neg h, if_neg (fun h' => h ((unramified_iff χ v).1 h')), inv_one]

theorem hecke_closes_B
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke.{0} := by
  intro K _ _ χ F hF s hs hz
  exact re_eq_half_of_frozen (h K (toFrozen χ)) ∅ χ.eulerFactor
    (fun D hD v w _ => by rw [if_neg (Finset.notMem_empty v)]; exact eulerFactor_eq χ D hD v w)
    isPreconnected_univ (fun _ _ => trivial) (fun _ _ _ => trivial) hF.1 hF.2 hs.1 hs.2
    (ne_of_gt hz)

theorem hecke_omit_closes_B
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke_omit.{0} := by
  intro K _ _ χ S F hF s hs hz
  exact re_eq_half_of_frozen (h K (toFrozen χ)) S (χ.eulerFactorOmit S)
    (fun D hD v w _ => by
      unfold FinOrdHecke.eulerFactorOmit
      by_cases hv : v ∈ S
      · rw [if_pos hv, if_pos hv]
      · rw [if_neg hv, if_neg hv]; exact eulerFactor_eq χ D hD v w)
    isPreconnected_univ (fun _ _ => trivial) (fun _ _ _ => trivial) hF.1 hF.2 hs.1 hs.2
    (ne_of_gt hz)

theorem hecke_exists_closes_B
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke_exists.{0} := by
  intro K _ _ χ
  exact exists_of_frozen (h K (toFrozen χ)) ∅ χ.eulerFactor
    (fun D hD v w _ => by rw [if_neg (Finset.notMem_empty v)]; exact eulerFactor_eq χ D hD v w)

end B

/-! ## Reader C -/

namespace C

open ReaderHAC

/-- C's idèle class character, pulled back to the idèles, as a frozen `HeckeCharacter`. -/
noncomputable def toFrozen (χ : IdeleClassGroup (𝓞 K) K →* ℂˣ) (hχ : IsFiniteOrderHecke K χ) :
    HeckeCharacter K where
  character :=
    { toMonoidHom := (Units.coeHom ℂ).comp
        (χ.comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)))
      continuous_toFun := by exact hχ.continuous.comp continuous_quot_mk }
  principal x := by
    show ((χ (QuotientGroup.mk (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x)) :
      ℂˣ) : ℂ) = 1
    have hmem : (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x) ∈
        IdeleGroup.principalSubgroup (𝓞 K) K := ⟨x, rfl⟩
    rw [(QuotientGroup.eq_one_iff _).2 hmem, map_one, Units.val_one]
  finite_order := by
    obtain ⟨n, hn, h⟩ := hχ.finite_order
    refine ⟨n, hn, fun x => ?_⟩
    show ((χ (QuotientGroup.mk x) : ℂˣ) : ℂ) ^ n = 1
    rw [← Units.val_pow_eq_pow_val, h _, Units.val_one]

theorem toFrozen_apply (χ : IdeleClassGroup (𝓞 K) K →* ℂˣ) (hχ : IsFiniteOrderHecke K χ)
    (x : Ideles K) : (toFrozen χ hχ).character x = ((χ (QuotientGroup.mk x) : ℂˣ) : ℂ) := rfl

theorem unramified_iff (χ : IdeleClassGroup (𝓞 K) K →* ℂˣ) (hχ : IsFiniteOrderHecke K χ)
    (v : FinitePrime K) : IsUnramifiedAt (toFrozen χ hχ) v ↔ HeckeUnramifiedAt K χ v := by
  unfold IsUnramifiedAt HeckeUnramifiedAt
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [ideleSingle_eq, toFrozen_apply, Units.val_eq_one]
  rfl

theorem normP_eq (v : FinitePrime K) : (normP K v : ℂ) = (v.asIdeal.absNorm : ℂ) := by
  rw [normP, Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- C's uniformizer condition gives valuation `exp (-1)`, using the frozen field
`exists_uniformizer` for an element of valuation `exp (-1)`. -/
theorem uniformizer_val (χ : HeckeCharacter K) (D : FinitePrime K → ℂ → ℂ)
    (hD : HasHeckeEulerFactors χ D) (v : FinitePrime K) (u : v.adicCompletion K)
    (hu : IsUniformizer K v u) : Valued.v u = WithZero.exp (-1 : ℤ) := by
  obtain ⟨x, hx⟩ := hD.exists_uniformizer v
  have hx1 : Valued.v (x : v.adicCompletion K) < 1 := by
    rw [hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have := hu.2 x hx1
  exact eq_exp_neg_one (hx ▸ this) hu.1

theorem heckeEuler_eq (χ : IdeleClassGroup (𝓞 K) K →* ℂˣ) (hχ : IsFiniteOrderHecke K χ)
    (uni : (v : FinitePrime K) → (v.adicCompletion K)ˣ) (huni : ∀ v, IsUniformizer K v (uni v))
    (D : FinitePrime K → ℂ → ℂ) (hD : HasHeckeEulerFactors (toFrozen χ hχ) D)
    (v : FinitePrime K) (s : ℂ) : heckeEuler K χ uni v s = D v s := by
  rw [hD.formula v (uni v) (uniformizer_val _ D hD v _ (huni v)) s]
  unfold heckeEuler
  by_cases h : HeckeUnramifiedAt K χ v
  · rw [if_pos h, if_pos ((unramified_iff χ hχ v).2 h), ideleSingle_eq, toFrozen_apply, normP_eq]
    rfl
  · rw [if_neg h, if_neg (fun h' => h ((unramified_iff χ hχ v).1 h'))]

theorem hecke_closes_C
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAC.reading_hecke := by
  intro K _ _ χ hχ uni huni L hL s h0 h1 hz
  exact re_eq_half_of_frozen (h K (toFrozen χ hχ)) ∅ (fun v w => (heckeEuler K χ uni v w)⁻¹)
    (fun D hD v w _ => by rw [if_neg (Finset.notMem_empty v), heckeEuler_eq χ hχ uni huni D hD])
    isPreconnected_univ (fun _ _ => trivial) (fun _ _ _ => trivial) hL.1 hL.2 h0 h1
    (ne_of_gt hz)

end C

/-! ## Reader A (ray class characters on ideals)

The frozen statement is about idèle class characters; A's characters are ray class characters
`χ` modulo `𝔪 · 𝔪∞` on integral ideals. The missing step is the classical dictionary (class field
theory not needed, only weak approximation and the idèle-to-ideal map): from `χ`, an idèle class
character `ψ` of finite order, unramified at every prime `𝔭 ∤ 𝔪`, with `ψ(ι_𝔭 ϖ_𝔭) = χ(𝔭)` for
every uniformizer. It is stated here as the explicit hypothesis `RayClassBridge` (not proved in this
file); everything else (finite set of omitted factors = primes dividing `𝔪`, where `χ(𝔭) = 0` so A's
factor is `1`; the identity theorem on `Re s > 0`) is proved. -/

namespace A

open ReaderHAA

/-- The dictionary step from ray class characters to idèle class characters (not proved here). -/
def RayClassBridge (χ : FiniteOrderHeckeCharacter K) : Prop :=
  ∃ ψ : HeckeCharacter K, ∀ v : FinitePrime K, v.asIdeal ⊔ χ.modulus = ⊤ →
    IsUnramifiedAt ψ v ∧ ∀ x : (v.adicCompletion K)ˣ, Valued.v x.val = WithZero.exp (-1 : ℤ) →
      ψ.character (ideleSingle v x) = χ.toFun v.asIdeal

/-- Primes not coprime to the modulus. -/
theorem finite_bad (χ : FiniteOrderHeckeCharacter K) :
    {v : FinitePrime K | v.asIdeal ⊔ χ.modulus ≠ ⊤}.Finite := by
  refine (Ideal.finite_factors χ.modulus_ne_bot).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq] at hv ⊢
  rw [Ideal.dvd_iff_le]
  have := v.isMaximal.eq_of_le hv le_sup_left
  rw [this]; exact le_sup_right

/-- The omitted primes: those dividing the modulus. -/
noncomputable def badSet (χ : FiniteOrderHeckeCharacter K) : Finset (FinitePrime K) :=
  (finite_bad χ).toFinset

theorem mem_badSet (χ : FiniteOrderHeckeCharacter K) (v : FinitePrime K) :
    v ∈ badSet χ ↔ v.asIdeal ⊔ χ.modulus ≠ ⊤ := by
  rw [badSet, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

/-- A's Euler factor. -/
noncomputable def factorA (χ : FiniteOrderHeckeCharacter K) (v : FinitePrime K) (s : ℂ) : ℂ :=
  (1 - χ.toFun v.asIdeal * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹

open scoped Classical in
theorem factorA_eq (χ : FiniteOrderHeckeCharacter K) (ψ : HeckeCharacter K)
    (hψ : ∀ v : FinitePrime K, v.asIdeal ⊔ χ.modulus = ⊤ →
      IsUnramifiedAt ψ v ∧ ∀ x : (v.adicCompletion K)ˣ,
        Valued.v x.val = WithZero.exp (-1 : ℤ) → ψ.character (ideleSingle v x) = χ.toFun v.asIdeal)
    (D : FinitePrime K → ℂ → ℂ) (hD : HasHeckeEulerFactors ψ D) (v : FinitePrime K) (s : ℂ) :
    factorA χ v s = if v ∈ badSet χ then 1 else (D v s)⁻¹ := by
  unfold factorA
  by_cases hv : v ∈ badSet χ
  · rw [if_pos hv, (χ.eq_zero_iff _ v.ne_bot).2 ((mem_badSet χ v).1 hv)]
    simp
  · have hcop : v.asIdeal ⊔ χ.modulus = ⊤ := by
      by_contra hc; exact hv ((mem_badSet χ v).2 hc)
    obtain ⟨x, hx⟩ := hD.exists_uniformizer v
    rw [if_neg hv, hD.formula v x hx s, if_pos (hψ v hcop).1, (hψ v hcop).2 x hx]

/-- frozen ⇒ reading A (fields in `Type`), given the ray-class-to-idèle dictionary. -/
theorem hecke_closes_A_of_bridge
    (hbr : ∀ (K : Type) [Field K] [NumberField K] (χ : FiniteOrderHeckeCharacter K),
      RayClassBridge χ)
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAA.reading_hecke.{0} := by
  intro K _ _ χ
  obtain ⟨ψ, hψ⟩ := hbr K χ
  have hE := fun D hD v s (_ : 1 < s.re) => factorA_eq χ ψ hψ D hD v s
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hp⟩ := exists_of_frozen (h K ψ) (badSet χ) (factorA χ) hE
    exact ⟨f, hf, hp⟩
  · intro f hf hp s hs hz
    have hU : IsPreconnected rightHalfPlane := by
      exact (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
    exact re_eq_half_of_frozen (h K ψ) (badSet χ) (factorA χ) hE hU
      (fun w hw => show 0 < w.re by linarith) (fun w h0 _ => h0) hf hp hs.1 hs.2 (ne_of_gt hz)

end A

/-! ## All universes (B and A)

The frozen statement quantifies over number fields `K : Type`; readers A and B quantify over
`K : Type*`. Every number field is isomorphic to one in `Type` (e.g. its image in `ℂ`), but moving
B's idèle character (resp. A's ray class character) along such an isomorphism needs a transport of
the adèle ring, its local embeddings, valuations and topology, which Mathlib does not provide. That
isomorphism-invariance step is the explicit hypothesis `B.SmallModel` (resp. `A.RayClassBridgeU`,
which also contains A's dictionary step); for `K : Type` both hold with the identity
(`B.smallModel_of_type`, `A.bridgeU_of_bridge`), so they add nothing beyond universe transport. -/

universe u

namespace B

open ReaderHAB

/-- A copy of B's character over a number field in `Type`, with the same Euler factors. -/
def SmallModel {K : Type u} [Field K] [NumberField K] (χ : FinOrdHecke K) : Prop :=
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ψ : HeckeCharacter K')
    (σ : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K')),
    ∀ v, Ideal.absNorm (σ v).asIdeal = Ideal.absNorm v.asIdeal ∧
      (IsUnramifiedAt ψ (σ v) ↔ χ.Unramified v) ∧
      (χ.Unramified v → ∀ x : ((σ v).adicCompletion K')ˣ,
        Valued.v x.val = WithZero.exp (-1 : ℤ) →
          ψ.character (ideleSingle (σ v) x) =
            ((χ.toChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v (uniformizer v)) : ℂˣ) : ℂ))

/-- Every completion has an element of valuation `exp (-1)`, so B's `uniformizer` is one. -/
theorem uniformizer_val {K : Type} [Field K] [NumberField K] (v : FinitePrime K) :
    Valued.v (uniformizer v : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨y, hy⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K v (WithZero.exp (-1 : ℤ))
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact WithZero.exp_ne_zero hy.symm
  have h : ∃ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = WithZero.exp (-1 : ℤ) :=
    ⟨Units.mk0 y hy0, hy⟩
  unfold uniformizer
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- For an unramified character, the value at a uniformizer does not depend on its choice. -/
theorem value_indep {K : Type} [Field K] [NumberField K] (χ : FinOrdHecke K) (v : FinitePrime K)
    (hu : χ.Unramified v) (x : (v.adicCompletion K)ˣ) (hx : Valued.v x.val = WithZero.exp (-1 : ℤ)) :
    (toFrozen χ).character (ideleSingle v x) =
      ((χ.toChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v (uniformizer v)) : ℂˣ) : ℂ) := by
  rw [ideleSingle_eq, toFrozen_apply]
  congr 1
  have hϖ := uniformizer_val v
  have hunit : Valued.v ((x * (uniformizer v)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_mul, map_mul, hx, Units.val_inv_eq_inv_val, map_inv₀, hϖ,
      mul_inv_cancel₀ (WithZero.exp_ne_zero)]
  have := hu _ hunit
  rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at this
  exact this

/-- At `K : Type`, `SmallModel` holds with `K' = K`. -/
theorem smallModel_of_type {K : Type} [Field K] [NumberField K] (χ : FinOrdHecke K) :
    SmallModel χ :=
  ⟨K, inferInstance, inferInstance, toFrozen χ, Equiv.refl _, fun v => ⟨rfl,
    unramified_iff χ v, fun hu x hx => value_indep χ v hu x hx⟩⟩

theorem eulerFactor_eq_small {K : Type u} [Field K] [NumberField K] (χ : FinOrdHecke K)
    {K' : Type} [Field K'] [NumberField K'] (ψ : HeckeCharacter K')
    (σ : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K'))
    (hσ : ∀ v, Ideal.absNorm (σ v).asIdeal = Ideal.absNorm v.asIdeal ∧
      (IsUnramifiedAt ψ (σ v) ↔ χ.Unramified v) ∧
      (χ.Unramified v → ∀ x : ((σ v).adicCompletion K')ˣ,
        Valued.v x.val = WithZero.exp (-1 : ℤ) →
          ψ.character (ideleSingle (σ v) x) =
            ((χ.toChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v (uniformizer v)) : ℂˣ) : ℂ)))
    (D : FinitePrime K' → ℂ → ℂ) (hD : HasHeckeEulerFactors ψ D) (v : HeightOneSpectrum (𝓞 K))
    (s : ℂ) : χ.eulerFactor v s = (D (σ v) s)⁻¹ := by
  obtain ⟨hN, hU, hval⟩ := hσ v
  obtain ⟨x, hx⟩ := hD.exists_uniformizer (σ v)
  rw [hD.formula (σ v) x hx s]
  unfold FinOrdHecke.eulerFactor
  by_cases h : χ.Unramified v
  · rw [if_pos h, if_pos (hU.2 h), hval h x hx, hN]
  · rw [if_neg h, if_neg (fun h' => h (hU.1 h')), inv_one]

/-- frozen ⇒ reading B in every universe, given the universe transport `SmallModel`. -/
theorem hecke_closes_B_of_small
    (hsm : ∀ (K : Type u) [Field K] [NumberField K] (χ : FinOrdHecke K), SmallModel χ)
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke.{u} := by
  intro K _ _ χ F hF s hs hz
  obtain ⟨K', _, _, ψ, σ, hσ⟩ := hsm K χ
  exact re_eq_half_of_frozen_equiv (h K' ψ) σ ∅ χ.eulerFactor
    (fun D hD v w _ => by
      rw [if_neg (Finset.notMem_empty _)]; exact eulerFactor_eq_small χ ψ σ hσ D hD v w)
    isPreconnected_univ (fun _ _ => trivial) (fun _ _ _ => trivial) hF.1 hF.2 hs.1 hs.2
    (ne_of_gt hz)

theorem hecke_omit_closes_B_of_small
    (hsm : ∀ (K : Type u) [Field K] [NumberField K] (χ : FinOrdHecke K), SmallModel χ)
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke_omit.{u} := by
  intro K _ _ χ S F hF s hs hz
  obtain ⟨K', _, _, ψ, σ, hσ⟩ := hsm K χ
  exact re_eq_half_of_frozen_equiv (h K' ψ) σ (S.map σ.toEmbedding) (χ.eulerFactorOmit S)
    (fun D hD v w _ => by
      unfold FinOrdHecke.eulerFactorOmit
      have hm : σ v ∈ S.map σ.toEmbedding ↔ v ∈ S := Finset.mem_map' σ.toEmbedding
      by_cases hv : v ∈ S
      · rw [if_pos hv, if_pos (hm.2 hv)]
      · rw [if_neg hv, if_neg (fun h' => hv (hm.1 h'))]
        exact eulerFactor_eq_small χ ψ σ hσ D hD v w)
    isPreconnected_univ (fun _ _ => trivial) (fun _ _ _ => trivial) hF.1 hF.2 hs.1 hs.2
    (ne_of_gt hz)

theorem hecke_exists_closes_B_of_small
    (hsm : ∀ (K : Type u) [Field K] [NumberField K] (χ : FinOrdHecke K), SmallModel χ)
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke_exists.{u} := by
  intro K _ _ χ
  obtain ⟨K', _, _, ψ, σ, hσ⟩ := hsm K χ
  exact exists_of_frozen_equiv (h K' ψ) σ ∅ χ.eulerFactor
    (fun D hD v w _ => by
      rw [if_neg (Finset.notMem_empty _)]; exact eulerFactor_eq_small χ ψ σ hσ D hD v w)

end B

namespace A

open ReaderHAA

/-- A's dictionary step together with universe transport: an idèle class character over a number
field in `Type`, unramified at (the image of) every prime coprime to the modulus, with value
`χ(𝔭)` at every uniformizer there. -/
def RayClassBridgeU {K : Type u} [Field K] [NumberField K] (χ : FiniteOrderHeckeCharacter K) :
    Prop :=
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ψ : HeckeCharacter K')
    (σ : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K')),
    ∀ v, Ideal.absNorm (σ v).asIdeal = Ideal.absNorm v.asIdeal ∧
      (v.asIdeal ⊔ χ.modulus = ⊤ → IsUnramifiedAt ψ (σ v) ∧
        ∀ x : ((σ v).adicCompletion K')ˣ, Valued.v x.val = WithZero.exp (-1 : ℤ) →
          ψ.character (ideleSingle (σ v) x) = χ.toFun v.asIdeal)

theorem bridgeU_of_bridge {K : Type} [Field K] [NumberField K] (χ : FiniteOrderHeckeCharacter K)
    (h : RayClassBridge χ) : RayClassBridgeU χ := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨K, inferInstance, inferInstance, ψ, Equiv.refl _, fun v => ⟨rfl, hψ v⟩⟩

theorem finite_badU {K : Type u} [Field K] [NumberField K] (χ : FiniteOrderHeckeCharacter K) :
    {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ⊔ χ.modulus ≠ ⊤}.Finite := by
  refine (Ideal.finite_factors χ.modulus_ne_bot).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq] at hv ⊢
  rw [Ideal.dvd_iff_le]
  have := v.isMaximal.eq_of_le hv le_sup_left
  rw [this]; exact le_sup_right

open scoped Classical in
/-- frozen ⇒ reading A in every universe, given `RayClassBridgeU` (dictionary + transport). -/
theorem hecke_closes_A_of_bridgeU
    (hbr : ∀ (K : Type u) [Field K] [NumberField K] (χ : FiniteOrderHeckeCharacter K),
      RayClassBridgeU χ)
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAA.reading_hecke.{u} := by
  intro K _ _ χ
  obtain ⟨K', _, _, ψ, σ, hσ⟩ := hbr K χ
  let E : HeightOneSpectrum (𝓞 K) → ℂ → ℂ := fun v s =>
    (1 - χ.toFun v.asIdeal * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹
  let S : Finset (FinitePrime K') := (finite_badU χ).toFinset.map σ.toEmbedding
  have hE : ∀ D, HasHeckeEulerFactors ψ D → ∀ v s, 1 < s.re →
      E v s = if σ v ∈ S then 1 else (D (σ v) s)⁻¹ := by
    intro D hD v s _
    have hm : σ v ∈ S ↔ v.asIdeal ⊔ χ.modulus ≠ ⊤ := by
      show σ.toEmbedding v ∈ (finite_badU χ).toFinset.map σ.toEmbedding ↔ _
      rw [Finset.mem_map' σ.toEmbedding, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    obtain ⟨hN, hψ⟩ := hσ v
    by_cases hv : v.asIdeal ⊔ χ.modulus = ⊤
    · obtain ⟨x, hx⟩ := hD.exists_uniformizer (σ v)
      rw [if_neg (fun h' => hm.1 h' hv), hD.formula (σ v) x hx s, if_pos (hψ hv).1,
        (hψ hv).2 x hx, hN]
    · rw [if_pos (hm.2 hv)]
      show (1 - χ.toFun v.asIdeal * _)⁻¹ = 1
      rw [(χ.eq_zero_iff _ v.ne_bot).2 hv]
      simp
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hp⟩ := exists_of_frozen_equiv (h K' ψ) σ S E hE
    exact ⟨f, hf, hp⟩
  · intro f hf hp s hs hz
    have hU : IsPreconnected rightHalfPlane := by
      exact (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
    exact re_eq_half_of_frozen_equiv (h K' ψ) σ S E hE hU
      (fun w hw => show 0 < w.re by linarith) (fun w h0 _ => h0) hf hp hs.1 hs.2 (ne_of_gt hz)

end A

end TargetO.HAHecke

#print axioms TargetO.HAHecke.B.hecke_closes_B
#print axioms TargetO.HAHecke.B.hecke_omit_closes_B
#print axioms TargetO.HAHecke.B.hecke_exists_closes_B
#print axioms TargetO.HAHecke.C.hecke_closes_C
#print axioms TargetO.HAHecke.A.hecke_closes_A_of_bridge
#print axioms TargetO.HAHecke.B.smallModel_of_type
#print axioms TargetO.HAHecke.B.hecke_closes_B_of_small
#print axioms TargetO.HAHecke.B.hecke_omit_closes_B_of_small
#print axioms TargetO.HAHecke.B.hecke_exists_closes_B_of_small
#print axioms TargetO.HAHecke.A.bridgeU_of_bridge
#print axioms TargetO.HAHecke.A.hecke_closes_A_of_bridgeU
