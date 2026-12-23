import Mathlib

/-!
# Decomposition groups along isomorphic local fields and different embeddings are conjugate (run 2026-12-23T0227Z)

Pieces (T1) and (T2) of the O176 ShaFiniteness transport (`runs/2026-12-23T0027Z/README.md`, piece list), Mathlib
only. The frozen statement (`ShaH1.NFCrossedSha ℚ E.galoisRepresentation`) restricts along
`absoluteGaloisGroup.map (algebraMap ℚ F)` with `F = v.Completion` (the infinite place) or `F = v.adicCompletion ℚ`,
both built on Mathlib's arbitrary `IsAlgClosed.lift : ℚ̄ → F̄`; each blind reader restricts along its own
`mapOfAlgebra` for `F' = ℝ` or `ℚ_[p]` and its own embedding `ℚ̄ → F̄'`. This module proves, for ANY base field `K`,
any two fields `L₁ ≃ₐ[K] L₂` and ANY embeddings of algebraic closures (`mapOfAlgebra` towers):

* `exists_conj`: there is `g ∈ G_K` with `r₂ σ₂ = g · r₁ σ₁ · g⁻¹` (every `σ₂` has such a `σ₁`), so the images of
  `G_{L₁}` and `G_{L₂}` in `G_K` are conjugate;
* `locTriv_iff`: a crossed homomorphism `G_K → M` is principal on the image of `G_{L₁}` iff it is principal on the
  image of `G_{L₂}` (with `ConjTriv.principal_conj` of run 0027Z, restated here so the module stands alone).

So the local condition of the frozen statement and of each reading agree place by place, whatever embeddings they
fix; what is left for (T3) is the cocycle data (continuous maps versus locally constant functions) and the point
module.
-/

namespace DecConj
open Field

/-! ## Crossed homomorphisms principal on a subgroup stay principal on its conjugates -/

section conj
variable {G M : Type*} [Group G] [AddCommGroup M] (ρ : G → M →+ M)
  (hmul : ∀ g h m, ρ (g * h) m = ρ g (ρ h m)) (hone : ∀ m, ρ 1 m = m)

include hmul hone in
lemma cocycle_one {f : G → M} (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) : f 1 = 0 := by
  have := hf 1 1
  rw [mul_one, hone] at this
  have h2 : f 1 + f 1 = f 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

include hmul hone in
lemma cocycle_inv {f : G → M} (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) (g : G) :
    ρ g (f g⁻¹) = - f g := by
  have := hf g g⁻¹
  rw [mul_inv_cancel, cocycle_one ρ hmul hone hf] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

include hmul hone in
/-- If `f h = h • Q - Q` on `H`, then `f (g h g⁻¹) = k • Q' - Q'` with `Q' = g • Q - f g`. -/
theorem principal_conj {f : G → M} (hf : ∀ g h, f (g * h) = f g + ρ g (f h))
    (Q : M) (g h : G) (hQ : f h = ρ h Q - Q) :
    f (g * h * g⁻¹) = ρ (g * h * g⁻¹) (ρ g Q - f g) - (ρ g Q - f g) := by
  have e : ∀ m, ρ (g * h * g⁻¹) (ρ g m) = ρ g (ρ h m) := fun m => by
    rw [hmul, hmul, ← hmul g⁻¹ g, inv_mul_cancel, hone]
  have e1 := e Q
  have e2 : ρ g (ρ h (f g⁻¹)) = - ρ (g * h * g⁻¹) (f g) := by
    rw [← e, cocycle_inv ρ hmul hone hf g, map_neg]
  rw [mul_assoc, hf, hf, hQ, map_add, map_sub, e2, ← mul_assoc, map_sub, e1]
  abel
end conj

/-! ## The restriction map, characterized -/

/-- An element of `G_K` as a `K`-automorphism of `K̄` (the group is a `def`, not coerced to functions). -/
def gal {K : Type*} [Field K] (σ : absoluteGaloisGroup K) : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ

lemma gal_mul {K : Type*} [Field K] (a b : absoluteGaloisGroup K) (x : AlgebraicClosure K) :
    gal (a * b) x = gal a (gal b x) := rfl

lemma gal_one {K : Type*} [Field K] (x : AlgebraicClosure K) : gal (1 : absoluteGaloisGroup K) x = x := rfl

section restrict
variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

/-- `ι (r σ x) = σ (ι x)`, `ι : K̄ → L̄` the tower's embedding, `r = mapOfAlgebra`. -/
lemma map_commutes (σ : absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (gal (absoluteGaloisGroup.mapOfAlgebra K L σ) x) =
      gal σ (algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x) :=
  AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalarsHom K σ) (AlgebraicClosure K) x

/-- `r σ` is the only `g` with `ι ∘ g = σ ∘ ι`. -/
lemma map_eq_of_commutes (σ : absoluteGaloisGroup L) (g : absoluteGaloisGroup K)
    (h : ∀ x, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (gal g x) =
      gal σ (algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x)) :
    absoluteGaloisGroup.mapOfAlgebra K L σ = g := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)).injective
  exact (map_commutes L σ x).trans (h x).symm
end restrict

/-! ## Conjugacy of the images -/

section main
variable {K : Type*} [Field K] (L₁ L₂ : Type*) [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L₁)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L₁)]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L₂)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L₂)]
  (e : L₁ ≃ₐ[K] L₂)

/-- The extension `Φ : L̄₁ ≃ L̄₂` of `e`, as a `K`-algebra map. -/
noncomputable def Φ : AlgebraicClosure L₁ ≃ₐ[K] AlgebraicClosure L₂ :=
  AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv (AlgebraicClosure L₁) (AlgebraicClosure L₂) e.toRingEquiv)
    (fun k => by
      rw [IsScalarTower.algebraMap_apply K L₁ (AlgebraicClosure L₁), IsAlgClosure.equivOfEquiv_algebraMap,
        IsScalarTower.algebraMap_apply K L₂ (AlgebraicClosure L₂)]
      simp)

lemma Φ_algebraMap (a : L₁) : Φ L₁ L₂ e (algebraMap L₁ _ a) = algebraMap L₂ _ (e a) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ a

/-- The element `g₀ ∈ G_K` with `ι₂ ∘ g₀ = Φ ∘ ι₁`. -/
noncomputable def g₀ : absoluteGaloisGroup K :=
  ((Φ L₁ L₂ e).toAlgHom).restrictNormal' (AlgebraicClosure K)

lemma g₀_commutes (x : AlgebraicClosure K) :
    algebraMap (AlgebraicClosure K) (AlgebraicClosure L₂) (gal (g₀ L₁ L₂ e) x) =
      Φ L₁ L₂ e (algebraMap (AlgebraicClosure K) (AlgebraicClosure L₁) x) :=
  AlgHom.restrictNormal_commutes (Φ L₁ L₂ e).toAlgHom (AlgebraicClosure K) x

/-- `σ₁ ∈ G_{L₁}` transported by `Φ`: `Φ ∘ σ₁ ∘ Φ⁻¹ ∈ G_{L₂}`. -/
noncomputable def transport (σ₁ : absoluteGaloisGroup L₁) : absoluteGaloisGroup L₂ :=
  AlgEquiv.ofRingEquiv (f := ((Φ L₁ L₂ e).symm.toRingEquiv.trans (gal σ₁).toRingEquiv).trans
      (Φ L₁ L₂ e).toRingEquiv)
    (fun b => by
      have h1 : (Φ L₁ L₂ e).symm (algebraMap L₂ (AlgebraicClosure L₂) b) =
          algebraMap L₁ (AlgebraicClosure L₁) (e.symm b) := by
        apply (Φ L₁ L₂ e).injective
        rw [AlgEquiv.apply_symm_apply, Φ_algebraMap, AlgEquiv.apply_symm_apply]
      simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, h1]
      rw [(gal σ₁).commutes, Φ_algebraMap, AlgEquiv.apply_symm_apply])

lemma transport_apply (σ₁ : absoluteGaloisGroup L₁) (y : AlgebraicClosure L₂) :
    gal (transport L₁ L₂ e σ₁) y = Φ L₁ L₂ e (gal σ₁ ((Φ L₁ L₂ e).symm y)) := rfl

/-- The key identity: `r₂ (Φ σ₁ Φ⁻¹) = g₀ · r₁ σ₁ · g₀⁻¹`. -/
theorem map_transport (σ₁ : absoluteGaloisGroup L₁) :
    absoluteGaloisGroup.mapOfAlgebra K L₂ (transport L₁ L₂ e σ₁) =
      g₀ L₁ L₂ e * absoluteGaloisGroup.mapOfAlgebra K L₁ σ₁ * (g₀ L₁ L₂ e)⁻¹ := by
  apply map_eq_of_commutes
  intro x
  set g := g₀ L₁ L₂ e
  have hx : algebraMap (AlgebraicClosure K) (AlgebraicClosure L₂) x =
      Φ L₁ L₂ e (algebraMap (AlgebraicClosure K) (AlgebraicClosure L₁) (gal g⁻¹ x)) := by
    rw [← g₀_commutes]
    congr 1
    rw [← gal_mul, mul_inv_cancel, gal_one]
  rw [gal_mul, gal_mul, g₀_commutes, map_commutes, transport_apply, hx, AlgEquiv.symm_apply_apply]

/-- Every `σ₂ ∈ G_{L₂}` is a transport. -/
lemma transport_surj (σ₂ : absoluteGaloisGroup L₂) : ∃ σ₁, transport L₁ L₂ e σ₁ = σ₂ := by
  refine ⟨AlgEquiv.ofRingEquiv (f := ((Φ L₁ L₂ e).toRingEquiv.trans (gal σ₂).toRingEquiv).trans
      (Φ L₁ L₂ e).symm.toRingEquiv) (fun a => ?_), ?_⟩
  · simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
    rw [Φ_algebraMap, (gal σ₂).commutes]
    apply (Φ L₁ L₂ e).injective
    rw [AlgEquiv.apply_symm_apply, Φ_algebraMap]
  · apply AlgEquiv.ext
    intro y
    show Φ L₁ L₂ e ((Φ L₁ L₂ e).symm (gal σ₂ (Φ L₁ L₂ e ((Φ L₁ L₂ e).symm y)))) = gal σ₂ y
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

include e in
/-- **(T1 + T2)** The images of `G_{L₂}` and `G_{L₁}` in `G_K` are conjugate, whatever embeddings are fixed. -/
theorem exists_conj : ∃ g : absoluteGaloisGroup K, ∀ σ₂ : absoluteGaloisGroup L₂, ∃ σ₁ : absoluteGaloisGroup L₁,
    absoluteGaloisGroup.mapOfAlgebra K L₂ σ₂ = g * absoluteGaloisGroup.mapOfAlgebra K L₁ σ₁ * g⁻¹ := by
  refine ⟨g₀ L₁ L₂ e, fun σ₂ => ?_⟩
  obtain ⟨σ₁, rfl⟩ := transport_surj L₁ L₂ e σ₂
  exact ⟨σ₁, map_transport L₁ L₂ e σ₁⟩

include e in
/-- A crossed homomorphism principal on the image of `G_{L₁}` is principal on the image of `G_{L₂}`. -/
theorem locTriv_of_equiv {M : Type*} [AddCommGroup M] (ρ : absoluteGaloisGroup K → M →+ M)
    (hmul : ∀ g h m, ρ (g * h) m = ρ g (ρ h m)) (hone : ∀ m, ρ 1 m = m)
    {f : absoluteGaloisGroup K → M} (hf : ∀ g h, f (g * h) = f g + ρ g (f h))
    (h₁ : ∃ Q, ∀ σ₁ : absoluteGaloisGroup L₁, f (absoluteGaloisGroup.mapOfAlgebra K L₁ σ₁) =
      ρ (absoluteGaloisGroup.mapOfAlgebra K L₁ σ₁) Q - Q) :
    ∃ Q, ∀ σ₂ : absoluteGaloisGroup L₂, f (absoluteGaloisGroup.mapOfAlgebra K L₂ σ₂) =
      ρ (absoluteGaloisGroup.mapOfAlgebra K L₂ σ₂) Q - Q := by
  obtain ⟨Q, hQ⟩ := h₁
  obtain ⟨g, hg⟩ := exists_conj L₁ L₂ e
  refine ⟨ρ g Q - f g, fun σ₂ => ?_⟩
  obtain ⟨σ₁, h⟩ := hg σ₂
  rw [h]
  exact principal_conj ρ hmul hone hf Q g _ (hQ σ₁)

include e in
/-- **The local condition does not depend on the field up to isomorphism, nor on the embedding.** -/
theorem locTriv_iff {M : Type*} [AddCommGroup M] (ρ : absoluteGaloisGroup K → M →+ M)
    (hmul : ∀ g h m, ρ (g * h) m = ρ g (ρ h m)) (hone : ∀ m, ρ 1 m = m)
    {f : absoluteGaloisGroup K → M} (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) :
    (∃ Q, ∀ σ₁ : absoluteGaloisGroup L₁, f (absoluteGaloisGroup.mapOfAlgebra K L₁ σ₁) =
      ρ (absoluteGaloisGroup.mapOfAlgebra K L₁ σ₁) Q - Q) ↔
    (∃ Q, ∀ σ₂ : absoluteGaloisGroup L₂, f (absoluteGaloisGroup.mapOfAlgebra K L₂ σ₂) =
      ρ (absoluteGaloisGroup.mapOfAlgebra K L₂ σ₂) Q - Q) :=
  ⟨locTriv_of_equiv L₁ L₂ e ρ hmul hone hf, locTriv_of_equiv L₂ L₁ e.symm ρ hmul hone hf⟩

end main

/-! ## The same for Mathlib's `absoluteGaloisGroup.map` (the frozen statement's restriction) -/

section mapHelper
variable {K : Type*} [Field K] {L₁ : Type*} [Field L₁] (f₁ : K →+* L₁)
  (L₂ : Type*) [Field L₂] [Algebra K L₂]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L₂)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L₂)]

/-- `absoluteGaloisGroup.map f₁` against any `mapOfAlgebra` of a field isomorphic to `L₁` over `K`. -/
theorem locTriv_map_iff (e : L₁ ≃+* L₂) (he : ∀ k, e (f₁ k) = algebraMap K L₂ k)
    {M : Type*} [AddCommGroup M] (ρ : absoluteGaloisGroup K → M →+ M)
    (hmul : ∀ g h m, ρ (g * h) m = ρ g (ρ h m)) (hone : ∀ m, ρ 1 m = m)
    {f : absoluteGaloisGroup K → M} (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) :
    (∃ Q, ∀ σ₁ : absoluteGaloisGroup L₁, f (absoluteGaloisGroup.map f₁ σ₁) =
      ρ (absoluteGaloisGroup.map f₁ σ₁) Q - Q) ↔
    (∃ Q, ∀ σ₂ : absoluteGaloisGroup L₂, f (absoluteGaloisGroup.mapOfAlgebra K L₂ σ₂) =
      ρ (absoluteGaloisGroup.mapOfAlgebra K L₂ σ₂) Q - Q) := by
  letI : Algebra K L₁ := f₁.toAlgebra
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L₁) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L₁).toAlgebra
  exact locTriv_iff L₁ L₂ (AlgEquiv.ofRingEquiv (f := e) he) ρ hmul hone hf
end mapHelper

/-! ## Over `ℚ`: every ring isomorphism is `ℚ`-linear -/

lemma ratCompat {A B : Type*} [Field A] [Field B] (fA : ℚ →+* A) [Algebra ℚ B]
    (e : A ≃+* B) (k : ℚ) : e (fA k) = algebraMap ℚ B k :=
  RingHom.congr_fun (Subsingleton.elim (e.toRingHom.comp fA) (algebraMap ℚ B)) k

end DecConj

#print axioms DecConj.exists_conj
#print axioms DecConj.locTriv_iff
#print axioms DecConj.locTriv_map_iff
