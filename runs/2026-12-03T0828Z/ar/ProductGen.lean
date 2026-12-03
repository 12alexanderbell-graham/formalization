import Mathlib

/-!
# Every module over a finite-dimensional algebra is a quotient of a product of copies of `Λ`

For a finite-dimensional `k`-algebra `Λ` and an index type `ι`, the product `ι → Λ` maps
`Λ`-linearly onto the free module `J →₀ Λ`, where `J` indexes a `k`-basis `B` of `ι → k`:
writing `x i = ∑ l, (b.repr (x i) l) • b l` in a `k`-basis `b` of `Λ`, the coordinate
functions `fun i => b.repr (x i) l : ι → k` are expanded in `B`.
Taking `ι := M`, the index `J` is at least as large as `M`, so `J →₀ Λ` maps onto `M`.
-/

namespace ProductGen

open Module

section

variable {k : Type} [Field k] {Λ : Type} [Ring Λ] [Algebra k Λ] {n : Type}
  {ι : Type} {J : Type}

/-- The `l`-th coordinate function of a family `ι → Λ`, as a `k`-linear map. -/
noncomputable def cl (b : Basis n k Λ) (l : n) : (ι → Λ) →ₗ[k] (ι → k) :=
  LinearMap.pi (fun i => b.coord l ∘ₗ LinearMap.proj i)

lemma cl_apply (b : Basis n k Λ) (l : n) (x : ι → Λ) (i : ι) :
    cl b l x i = b.repr (x i) l := rfl

variable [Fintype n]

/-- The `k`-linear map `(ι → Λ) → (J →₀ Λ)`. -/
noncomputable def PhiK (b : Basis n k Λ) (B : Basis J k (ι → k)) : (ι → Λ) →ₗ[k] (J →₀ Λ) :=
  ∑ l, (Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton k Λ (b l))) ∘ₗ
    B.repr.toLinearMap ∘ₗ cl b l

lemma PhiK_apply (b : Basis n k Λ) (B : Basis J k (ι → k)) (x : ι → Λ) (β : J) :
    PhiK b B x β = ∑ l, B.coord β (cl b l x) • b l := by
  simp [PhiK, Finsupp.finsetSum_apply]

lemma key (b : Basis n k Λ) (B : Basis J k (ι → k)) (φ : Λ →ₗ[k] k) (x : ι → Λ) (β : J) :
    φ (PhiK b B x β) = B.coord β (fun i => φ (x i)) := by
  have h : (fun i => φ (x i)) = ∑ l, φ (b l) • cl b l x := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, cl_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr (x i)]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h, PhiK_apply]
  simp [mul_comm]

/-- The `Λ`-linear map `(ι → Λ) → (J →₀ Λ)`. -/
noncomputable def Phi (b : Basis n k Λ) (B : Basis J k (ι → k)) : (ι → Λ) →ₗ[Λ] (J →₀ Λ) where
  toFun := PhiK b B
  map_add' := (PhiK b B).map_add
  map_smul' μ x := by
    ext β
    apply b.ext_elem
    intro l
    have h1 := key b B (b.coord l) (μ • x) β
    have h2 := key b B (b.coord l ∘ₗ LinearMap.mulLeft k μ) x β
    simp only [Basis.coord_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply] at h1 h2
    simp only [RingHom.id_apply, Finsupp.smul_apply, smul_eq_mul, Pi.smul_apply] at h1 ⊢
    rw [h1, h2]

lemma Phi_apply (b : Basis n k Λ) (B : Basis J k (ι → k)) (x : ι → Λ) :
    Phi b B x = PhiK b B x := rfl

lemma Phi_basis (b : Basis n k Λ) (B : Basis J k (ι → k)) (β : J) :
    Phi b B (fun i => algebraMap k Λ (B β i)) = Finsupp.single β 1 := by
  classical
  ext γ
  rw [Phi_apply, PhiK_apply]
  have hc : ∀ l, cl b l (fun i => algebraMap k Λ (B β i)) = b.repr 1 l • B β := by
    intro l
    funext i
    simp [cl_apply, Algebra.algebraMap_eq_smul_one, mul_comm]
  simp only [hc, map_smul, Basis.coord_apply, Basis.repr_self, smul_eq_mul]
  by_cases h : β = γ
  · subst h
    simp only [Finsupp.single_eq_same, mul_one]
    exact b.sum_repr 1
  · simp [Finsupp.single_eq_of_ne' h]

end

theorem exists_surj_from_pi (k : Type) [Field k] (Λ : Type) [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (M : Type) [AddCommGroup M] [Module Λ M] :
    ∃ (ι : Type) (f : (ι → Λ) →ₗ[Λ] M), Function.Surjective f := by
  classical
  let b := Module.finBasis k Λ
  let B := Basis.ofVectorSpace k (M → k)
  have hli : LinearIndependent k (fun m : M => (Pi.single m (1 : k) : M → k)) :=
    Pi.linearIndependent_single_one M k
  have hcard : Cardinal.mk M ≤ Cardinal.mk (Basis.ofVectorSpaceIndex k (M → k)) :=
    linearIndependent_le_basis B _ hli
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hcard
  have hσ : Function.Surjective (Function.invFun e) := Function.invFun_surjective e.injective
  refine ⟨M, (Finsupp.linearCombination Λ (fun β => Function.invFun e β)) ∘ₗ Phi b B, ?_⟩
  intro m
  obtain ⟨β, rfl⟩ := hσ m
  refine ⟨fun i => algebraMap k Λ (B β i), ?_⟩
  rw [LinearMap.comp_apply, Phi_basis]
  simp

end ProductGen

#print axioms ProductGen.exists_surj_from_pi
