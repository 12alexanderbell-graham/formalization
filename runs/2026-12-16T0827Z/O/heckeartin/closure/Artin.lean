import Mathlib
import ComparatorChallenges.HeckeArtin
import Readings.HAA
import Readings.HAB
import Readings.HAC
import Closure.HAArtinUniv

/-!
# Closure Artin (run 2026-12-16T0827Z, family 384, Corollary `r:divisors`)

Writer R: the readers' `reading_artin` (A, B, C) and B's `reading_artin_exists` from OpenAI's frozen
`OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction`.

* The frozen `D` (with `S = ∅`) is the readers' Euler denominator at every prime: the frozen
  `HasArtinEulerFactors.formula` holds for EVERY prime above and EVERY arithmetic Frobenius, so each
  reader's choice (B's `Classical.choose`, C's `Q v`, `σ v`, A's "every choice") is covered.
  Bridges: A's and C's hand-made lying-over / inertia / Frobenius against Mathlib's; A's and B's
  inertia invariants against `Representation.invariants`; C's projector determinant
  `det(1 - c ρ(σ) P)` on `V` against `det(1 - c ρ(σ)|V^I)` (`det_proj`, block triangular, with
  `ρ(σ) V^I ⊆ V^I` supplied by the frozen formula).
* `HasProd.unique` identifies the reader's function with the frozen `L` on `Re s > 1`; the identity
  theorem gives equal orders on the (connected) domain; at a strip point off the line the frozen `L`
  is analytic and nonzero, so the order is `0`.
* Universes: the frozen statement quantifies over `Type`; A (`k K V : Type*`) and B (`k K : Type*`)
  are closed at every universe through `Closure.HAArtinUniv.frozen_univ` (small models of `k`, `K`
  inside `ℂ`, `V ≃ ℂⁿ`, and transport of primes, norms, lying-over, Frobenius, inertia, invariants
  and determinants along the isomorphisms).
-/

namespace TargetO.HAArtin

open NumberField IsDedekindDomain Filter Topology

open OAI.NumberTheory.ExtendedRiemannHypothesis
  (IsLFunction RegularOffCriticalLine HasArtinEulerFactors inertiaInvariants)
open TargetO.HAArtinUniv (ArtinFactorsU invU frozen_univ)

/-! ## Analytic part -/

/-- Identity principle: two functions meromorphic on a preconnected `U ∋ 2` (resp. on `ℂ`) that
agree on `Re s > 1` have the same order at every point of `U`. -/
lemma order_eq {U : Set ℂ} (hU : IsPreconnected U) (h2 : (2 : ℂ) ∈ U) {f L : ℂ → ℂ}
    (hf : MeromorphicOn f U) (hL : MeromorphicOn L Set.univ)
    (h : ∀ s : ℂ, 1 < s.re → f s = L s) {z : ℂ} (hz : z ∈ U) :
    meromorphicOrderAt f z = meromorphicOrderAt L z := by
  have hD : MeromorphicOn (f - L) U := hf.sub (fun w _ => hL w trivial)
  have ht : meromorphicOrderAt (f - L) z = ⊤ := by
    refine hD.meromorphicOrderAt_eq_top_of_isPreconnected hU h2 hz ?_
    rw [meromorphicOrderAt_eq_top_iff]
    have : ∀ᶠ w in 𝓝 (2 : ℂ), 1 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun w hw => by simp [h w hw]
  rw [meromorphicOrderAt_eq_top_iff] at ht
  exact meromorphicOrderAt_congr (ht.mono fun w hw => by simpa [sub_eq_zero] using hw)

/-- A function with the frozen `L`'s orders has order `0` at strip points off the line. -/
lemma re_eq_half {L f : ℂ → ℂ} (hR : RegularOffCriticalLine L) {z : ℂ}
    (h0 : 0 < z.re) (h1 : z.re < 1) (heq : meromorphicOrderAt f z = meromorphicOrderAt L z)
    (hne : meromorphicOrderAt f z ≠ 0) : z.re = 1 / 2 := by
  by_contra hh
  obtain ⟨hA, hnz⟩ := hR z h0 h1 hh
  apply hne
  rw [heq, hA.meromorphicOrderAt_eq, hA.analyticOrderAt_eq_zero.mpr hnz]
  simp

/-! ## Linear algebra -/

section linalg

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma det_congr {W₁ W₂ : Submodule ℂ V} (e : W₁ = W₂) (T : V →ₗ[ℂ] V)
    (h₁ : ∀ x ∈ W₁, T x ∈ W₁) (h₂ : ∀ x ∈ W₂, T x ∈ W₂) (c : ℂ) :
    LinearMap.det (1 - c • T.restrict h₁) = LinearMap.det (1 - c • T.restrict h₂) := by
  subst e; rfl

/-- `det(1 - c T P) = det(1 - c T|W)` for a projector `P` onto `W` and `T W ⊆ W`. -/
lemma det_proj [FiniteDimensional ℂ V] (W : Submodule ℂ V) (P T : V →ₗ[ℂ] V)
    (hP1 : ∀ x, P x ∈ W) (hP2 : ∀ x ∈ W, P x = x) (hT : ∀ x ∈ W, T x ∈ W) (c : ℂ) :
    LinearMap.det (1 - c • (T ∘ₗ P)) = LinearMap.det (1 - c • T.restrict hT) := by
  set e : V →ₗ[ℂ] V := 1 - c • (T ∘ₗ P) with he_def
  have hex : ∀ x, e x = x - c • T (P x) := fun x => rfl
  have he : W ≤ W.comap e := by
    intro x hx
    rw [Submodule.mem_comap, hex, hP2 x hx]
    exact W.sub_mem hx (W.smul_mem c (hT x hx))
  rw [LinearMap.det_eq_det_mul_det W e he]
  have h1 : e.restrict he = 1 - c • T.restrict hT := by
    ext x
    simp only [LinearMap.restrict_coe_apply, hex, hP2 x x.2, LinearMap.sub_apply,
      Module.End.one_apply, LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul]
  have h2 : W.mapQ W e he = LinearMap.id := by
    apply Submodule.linearMap_qext
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, LinearMap.id_coe, id_eq]
    rw [Submodule.Quotient.eq]
    have : e x - x = -(c • T (P x)) := by rw [hex]; abel
    rw [this]
    exact W.neg_mem (W.smul_mem c (hT _ (hP1 x)))
  rw [h1, h2, LinearMap.det_id, mul_one]

/-- The averaging map over a subgroup `H` (as C writes it, a `finsum` over the set `H`) is a
projector onto the `H`-invariants. -/
lemma avg_proj {G : Type} [Group G] [Finite G] (ρ : Representation ℂ G V) (H : Subgroup G) :
    (∀ x, ((Nat.card (H : Set G) : ℂ)⁻¹ • ∑ᶠ g ∈ (H : Set G), ρ g) x ∈
        Representation.invariants (ρ.comp H.subtype)) ∧
      ∀ x ∈ Representation.invariants (ρ.comp H.subtype),
        ((Nat.card (H : Set G) : ℂ)⁻¹ • ∑ᶠ g ∈ (H : Set G), ρ g) x = x := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  have hc : (Nat.card (H : Set G) : ℂ) ≠ 0 := by
    have : 0 < Nat.card (H : Set G) := Nat.card_pos (α := (H : Set G))
    exact_mod_cast this.ne'
  constructor
  · intro x g
    show ρ g.1 _ = _
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_bijective (fun a : (H : Set G) => (⟨g * a.1, H.mul_mem g.2 a.2⟩ : (H : Set G)))
      ?_ _ _ ?_
    · constructor
      · intro a b hab
        exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hab))
      · intro b
        exact ⟨⟨g⁻¹ * b.1, H.mul_mem (H.inv_mem g.2) b.2⟩, Subtype.ext (by simp)⟩
    · intro a
      show ρ g.1 (ρ a.1 x) = ρ (g.1 * a.1) x
      rw [map_mul, Module.End.mul_apply]
  · intro x hx
    have hx' : ∀ a : (H : Set G), ρ a.1 x = x := fun a => hx ⟨a.1, a.2⟩
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [hx', Finset.sum_const, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc,
      one_smul]

end linalg

/-! ## Arithmetic bridges -/

section arith

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K]

lemma coe_alg (x : 𝓞 k) : ((algebraMap (𝓞 k) (𝓞 K) x : 𝓞 K) : K) = algebraMap k K (x : k) :=
  rfl

lemma coe_smul (g : K ≃ₐ[k] K) (x : 𝓞 K) : ((g • x : 𝓞 K) : K) = g (x : K) := rfl

lemma coe_sub' (a b : 𝓞 K) : ((a - b : 𝓞 K) : K) = (a : K) - (b : K) :=
  map_sub (algebraMap (𝓞 K) K) a b

lemma coe_pow' (a : 𝓞 K) (n : ℕ) : ((a ^ n : 𝓞 K) : K) = (a : K) ^ n :=
  map_pow (algebraMap (𝓞 K) K) a n

lemma alg_injective : Function.Injective (algebraMap (𝓞 k) (𝓞 K)) := fun x y h =>
  RingOfIntegers.ext ((algebraMap k K).injective (by
    have := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa only [coe_alg] using this))

lemma ne_bot_of_over {P : Ideal (𝓞 K)} {p : Ideal (𝓞 k)} (hp : p ≠ ⊥) (hP : P.LiesOver p) :
    P ≠ ⊥ := by
  intro hb
  apply hp
  rw [hP.over, hb]
  exact Ideal.comap_bot_of_injective _ alg_injective

lemma frob_iff (σ : K ≃ₐ[k] K) (P : Ideal (𝓞 K)) :
    IsArithFrobAt (𝓞 k) σ P ↔ ∀ x : 𝓞 K, σ • x - x ^ Ideal.absNorm (P.under (𝓞 k)) ∈ P := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

section A

lemma A_liesOver_iff (P : Ideal (𝓞 K)) (p : Ideal (𝓞 k)) :
    ReaderHAA.LiesOver P p ↔ P.LiesOver p := by
  rw [Ideal.liesOver_iff]
  have key : ∀ x : 𝓞 k, (∃ y ∈ P, (y : K) = algebraMap k K (x : k)) ↔
      x ∈ P.under (𝓞 k) := by
    intro x
    rw [Ideal.under, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = algebraMap (𝓞 k) (𝓞 K) x := RingOfIntegers.ext (by rw [hyx, coe_alg])
      rw [← this]; exact hy
    · intro hx; exact ⟨_, hx, coe_alg x⟩
  constructor
  · intro h; ext x; rw [h x, key]
  · intro h x; rw [h, key]

lemma A_isInertia_iff (P : Ideal (𝓞 K)) (σ : K ≃ₐ[k] K) :
    ReaderHAA.IsInertia P σ ↔ σ ∈ P.inertia (K ≃ₐ[k] K) := by
  change _ ↔ ∀ x : 𝓞 K, σ • x - x ∈ P
  constructor
  · intro h x
    obtain ⟨y, hy, hyx⟩ := h x
    have : σ • x - x = y := RingOfIntegers.ext (by rw [coe_sub', coe_smul, hyx]; ring)
    rw [this]; exact hy
  · intro h x
    exact ⟨σ • x - x, h x, by rw [coe_sub', coe_smul]; ring⟩

lemma A_frob_iff (P : Ideal (𝓞 K)) (p : Ideal (𝓞 k)) (hP : P.LiesOver p) (σ : K ≃ₐ[k] K) :
    ReaderHAA.IsArithFrobenius P (Ideal.absNorm p) σ ↔ IsArithFrobAt (𝓞 k) σ P := by
  rw [frob_iff, ← hP.over]
  constructor
  · intro h x
    obtain ⟨y, hy, hyx⟩ := h x
    have : σ • x - x ^ Ideal.absNorm p = y :=
      RingOfIntegers.ext (by rw [coe_sub', coe_smul, coe_pow', hyx]; ring)
    rw [this]; exact hy
  · intro h x
    exact ⟨σ • x - x ^ Ideal.absNorm p, h x, by rw [coe_sub', coe_smul, coe_pow']; ring⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma A_inv (ρ : Representation ℂ (K ≃ₐ[k] K) V) (w : HeightOneSpectrum (𝓞 K)) :
    ReaderHAA.inertiaInvariants ρ w.asIdeal = invU ρ w := by
  ext x
  simp only [ReaderHAA.inertiaInvariants, invU, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_coe, id_eq, sub_eq_zero,
    Representation.mem_invariants, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype, A_isInertia_iff, Subtype.forall]

end A

section B

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma B_invSub (ρ : Representation ℂ (K ≃ₐ[k] K) V) (w : HeightOneSpectrum (𝓞 K)) :
    ReaderHAB.invSub ρ (w.asIdeal.inertia (K ≃ₐ[k] K)) = invU ρ w := by
  ext x
  simp only [ReaderHAB.invSub, invU, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_coe, id_eq, sub_eq_zero,
    Representation.mem_invariants, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype, Subtype.forall]

end B

end arith

section arithC

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K]

lemma C_inertia (Q : Ideal (𝓞 K)) :
    ReaderHAC.inertiaSet k K Q = ((Q.inertia (K ≃ₐ[k] K) : Subgroup _) : Set (K ≃ₐ[k] K)) := by
  ext g
  change (∀ x : 𝓞 K, ∃ y : 𝓞 K, (y : K) = g (x : K) ∧ y - x ∈ Q) ↔ ∀ x : 𝓞 K, g • x - x ∈ Q
  constructor
  · intro h x
    obtain ⟨y, hy, hyQ⟩ := h x
    have : y = g • x := RingOfIntegers.ext (by rw [hy, coe_smul])
    rw [← this]; exact hyQ
  · intro h x
    exact ⟨g • x, coe_smul g x, h x⟩

lemma C_frob (σ : K ≃ₐ[k] K) (Q : Ideal (𝓞 K)) (v : HeightOneSpectrum (𝓞 k))
    (hv : Q.comap (algebraMap (𝓞 k) (𝓞 K)) = v.asIdeal)
    (h : ReaderHAC.IsArithFrobAt k K σ Q (ReaderHAC.normP k v)) :
    IsArithFrobAt (𝓞 k) σ Q := by
  intro x
  obtain ⟨y, hy, hyQ⟩ := h x
  have : y = σ • x := RingOfIntegers.ext (by rw [hy, coe_smul])
  rw [this] at hyQ
  change σ • x - x ^ Nat.card (𝓞 k ⧸ Q.comap (algebraMap (𝓞 k) (𝓞 K))) ∈ Q
  rw [hv]
  exact hyQ

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma C_proj [FiniteDimensional k K] (ρ : Representation ℂ (K ≃ₐ[k] K) V)
    (w : HeightOneSpectrum (𝓞 K)) :
    (∀ x, ReaderHAC.invProj k K V ρ w.asIdeal x ∈ inertiaInvariants ρ w) ∧
      ∀ x ∈ inertiaInvariants ρ w, ReaderHAC.invProj k K V ρ w.asIdeal x = x := by
  rw [ReaderHAC.invProj, C_inertia]
  exact avg_proj ρ _

end arithC

/-! ## The frozen L-function -/

section frozen

variable {k : Type} [Field k] [NumberField k]

lemma hasProd_frozen {D : HeightOneSpectrum (𝓞 k) → ℂ → ℂ} {L : ℂ → ℂ}
    (hL : IsLFunction D ∅ L) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (D v s)⁻¹) (L s) := by
  simpa using hL.euler s hs

end frozen

/-! ## Euler factors -/

section factors

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (K ≃ₐ[k] K) V} {D : HeightOneSpectrum (𝓞 k) → ℂ → ℂ}

/-- The frozen denominator satisfies A's local-factor condition (every prime above, every
arithmetic Frobenius, every invariance proof). -/
lemma A_local (hD : ArtinFactorsU ρ D) (𝔭 : HeightOneSpectrum (𝓞 k)) (t : ℂ) :
    ReaderHAA.IsArtinLocalFactor ρ 𝔭 t (D 𝔭 t) := by
  intro P hP hLies F hF h
  have hw : P.LiesOver 𝔭.asIdeal := (A_liesOver_iff P 𝔭.asIdeal).1 hLies
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, hP, ne_bot_of_over 𝔭.ne_bot hw⟩
  obtain ⟨h', hDv⟩ := hD.formula 𝔭 w hw F ((A_frob_iff P 𝔭.asIdeal hw F).1 hF)
  rw [hDv t]
  exact det_congr (A_inv ρ w).symm _ _ _ _

/-- A's local-factor condition determines the value: it is the frozen denominator. -/
lemma A_uniq (hD : ArtinFactorsU ρ D) (𝔭 : HeightOneSpectrum (𝓞 k)) (t c : ℂ)
    (hc : ReaderHAA.IsArtinLocalFactor ρ 𝔭 t c) : c = D 𝔭 t := by
  obtain ⟨w, hw⟩ := hD.exists_prime 𝔭
  obtain ⟨g, hg⟩ := hD.exists_frobenius w
  obtain ⟨h, hDv⟩ := hD.formula 𝔭 w hw g hg
  have hEq := A_inv ρ w
  have h' : ∀ x ∈ ReaderHAA.inertiaInvariants ρ w.asIdeal,
      ρ g x ∈ ReaderHAA.inertiaInvariants ρ w.asIdeal := by
    rw [hEq]; exact h
  rw [hc w.asIdeal w.isPrime ((A_liesOver_iff _ _).2 hw) g ((A_frob_iff _ _ hw g).2 hg) h',
    hDv t]
  exact det_congr hEq _ _ _ _

end factors

section factorsB

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (K ≃ₐ[k] K) V} {D : HeightOneSpectrum (𝓞 k) → ℂ → ℂ}

/-- B's (chosen) Euler factor is the inverse of the frozen denominator. -/
lemma B_factor [FiniteDimensional k K] (hD : ArtinFactorsU ρ D)
    (v : HeightOneSpectrum (𝓞 k)) (t : ℂ) :
    ReaderHAB.artinEuler k K ρ v t = (D v t)⁻¹ := by
  have hP : ∃ P : HeightOneSpectrum (𝓞 K), P.asIdeal.under (𝓞 k) = v.asIdeal := by
    obtain ⟨w, hw⟩ := hD.exists_prime v
    exact ⟨w, hw.over.symm⟩
  have hφ : ∃ φ : K ≃ₐ[k] K, IsArithFrobAt (𝓞 k) φ (Classical.choose hP).asIdeal :=
    hD.exists_frobenius _
  have hw : (Classical.choose hP).asIdeal.LiesOver v.asIdeal := ⟨(Classical.choose_spec hP).symm⟩
  obtain ⟨h, hDv⟩ := hD.formula v _ hw _ (Classical.choose_spec hφ)
  have hEq := B_invSub ρ (Classical.choose hP)
  have h' : ∀ x ∈ ReaderHAB.invSub ρ ((Classical.choose hP).asIdeal.inertia (K ≃ₐ[k] K)),
      ρ (Classical.choose hφ) x ∈
        ReaderHAB.invSub ρ ((Classical.choose hP).asIdeal.inertia (K ≃ₐ[k] K)) := by
    rw [hEq]; exact h
  rw [ReaderHAB.artinEuler, dif_pos hP, dif_pos hφ, ReaderHAB.detOnInv, dif_pos h', hDv t]
  congr 1
  exact det_congr hEq _ _ _ _

end factorsB

section factorsC

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (K ≃ₐ[k] K) V} {D : HeightOneSpectrum (𝓞 k) → ℂ → ℂ}

/-- C's Euler factor (for its chosen prime `Q v` and Frobenius `σ v`) is the frozen denominator. -/
lemma C_factor [FiniteDimensional k K] [FiniteDimensional ℂ V] (hD : HasArtinEulerFactors ρ D)
    (v : HeightOneSpectrum (𝓞 k)) (Q : Ideal (𝓞 K))
    (hQ : Q.IsPrime ∧ Ideal.comap (algebraMap (𝓞 k) (𝓞 K)) Q = v.asIdeal)
    (σ : K ≃ₐ[k] K) (hσ : ReaderHAC.IsArithFrobAt k K σ Q (ReaderHAC.normP k v)) (t : ℂ) :
    ReaderHAC.artinEuler k K V ρ Q σ (ReaderHAC.normP k v) t = D v t := by
  have hw : Q.LiesOver v.asIdeal := ⟨hQ.2.symm⟩
  let w : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ.1, ne_bot_of_over v.ne_bot hw⟩
  obtain ⟨h, hDv⟩ := hD.formula v w hw σ (C_frob σ Q v hQ.2 hσ)
  have hN : ((ReaderHAC.normP k v : ℕ) : ℂ) = ((v.asIdeal.absNorm : ℕ) : ℂ) := by
    rw [ReaderHAC.normP, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨hP1, hP2⟩ := C_proj ρ w
  rw [hDv t, ReaderHAC.artinEuler, hN]
  exact det_proj _ _ _ hP1 hP2 h _

end factorsC

/-! ## Closures -/

/-- Reader A (all universes, via `frozen_univ`). -/
theorem artin_closes_A
    (hfr : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction) :
    type_of% @ReaderHAA.reading_artin := by
  intro k K _ _ _ _ _ _ _ V _ _ _ ρ
  obtain ⟨D, hD, L, hLm, hLp, hreg⟩ := frozen_univ hfr k K V ρ
  refine ⟨⟨L, hLm, fun t ht =>
    ⟨fun 𝔭 => D 𝔭 t, fun 𝔭 => A_local hD 𝔭 t, hLp t ht⟩⟩, ?_⟩
  intro f hf hfE s hs hne
  have heq : ∀ t : ℂ, 1 < t.re → f t = L t := by
    intro t ht
    obtain ⟨c, hc, hprod⟩ := hfE t ht
    have : c = fun 𝔭 => D 𝔭 t := funext fun 𝔭 => A_uniq hD 𝔭 t _ (hc 𝔭)
    subst this
    exact hprod.unique (hLp t ht)
  have hU : IsPreconnected ReaderHAA.rightHalfPlane := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ ReaderHAA.rightHalfPlane := by
    show (0 : ℝ) < (2 : ℂ).re
    norm_num
  exact re_eq_half hreg hs.1 hs.2 (order_eq hU h2 hf hLm heq hs.1) hne

/-- Reader B (all universes, via `frozen_univ`). -/
theorem artin_closes_B
    (hfr : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction) :
    type_of% @ReaderHAB.reading_artin := by
  intro k K _ _ _ _ _ _ _ V _ _ _ ρ F hF s hs hzp
  obtain ⟨D, hD, L, hLm, hLp, hreg⟩ := frozen_univ hfr k K V ρ
  have heq : ∀ t : ℂ, 1 < t.re → F t = L t := by
    intro t ht
    refine (hF.2 t ht).unique ?_
    rw [show (fun v => ReaderHAB.artinEuler k K ρ v t) = fun v => (D v t)⁻¹ from
      funext fun v => B_factor hD v t]
    exact hLp t ht
  have hne : meromorphicOrderAt F s ≠ 0 := by
    rcases hzp with h | h
    · exact h.ne'
    · exact h.ne
  exact re_eq_half hreg hs.1 hs.2
    (order_eq isPreconnected_univ trivial hF.1 hLm heq trivial) hne

/-- Reader B's non-vacuity claim (all universes). -/
theorem artin_exists_closes_B
    (hfr : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction) :
    type_of% @ReaderHAB.reading_artin_exists := by
  intro k K _ _ _ _ _ _ _ V _ _ _ ρ
  obtain ⟨D, hD, L, hLm, hLp, -⟩ := frozen_univ hfr k K V ρ
  refine ⟨L, hLm, fun t ht => ?_⟩
  rw [show (fun v => ReaderHAB.artinEuler k K ρ v t) = fun v => (D v t)⁻¹ from
    funext fun v => B_factor hD v t]
  exact hLp t ht

/-- Reader C. -/
theorem artin_closes_C
    (hfr : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction) :
    type_of% @ReaderHAC.reading_artin := by
  intro k K _ _ _ _ _ _ _ V _ _ _ ρ Q hQ σ hσ L hL s h0 h1 hz
  obtain ⟨D, hD, hDL⟩ := hfr k K V ρ
  obtain ⟨L', hL', hreg⟩ := hDL ∅
  have heq : ∀ t : ℂ, 1 < t.re → L t = L' t := by
    intro t ht
    refine (hL.2 t ht).unique ?_
    rw [show (fun v => (ReaderHAC.artinEuler k K V ρ (Q v) (σ v) (ReaderHAC.normP k v) t)⁻¹) =
      fun v => (D v t)⁻¹ from funext fun v => by rw [C_factor hD v (Q v) (hQ v) (σ v) (hσ v) t]]
    exact hasProd_frozen hL' ht
  exact re_eq_half hreg h0 h1
    (order_eq isPreconnected_univ trivial hL.1 hL'.nf.meromorphicOn heq trivial) hz

end TargetO.HAArtin

#print axioms TargetO.HAArtin.artin_closes_A
#print axioms TargetO.HAArtin.artin_closes_B
#print axioms TargetO.HAArtin.artin_exists_closes_B
#print axioms TargetO.HAArtin.artin_closes_C
