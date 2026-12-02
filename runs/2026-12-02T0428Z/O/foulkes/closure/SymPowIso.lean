import Mathlib

/-! # The symmetric power as the span of `n`-fold products in the symmetric algebra (run 2026-12-02T0428Z)

General fix for the O71 blocker (`validation/EXTERNAL_BLOCKERS.md`): Mathlib's `SymmetricPower` (`Sym[K]^n M`, the
quotient of the tensor power by permutations) has no universal property and no map to `SymmetricAlgebra`, while
outside statements (OpenAI's `FoulkesHowe` challenge) write `Sym^n M` as the span of `n`-fold products of `ι` in
`SymmetricAlgebra K M`. Over a field `K` (every module free) this file builds

* `symLift`: a symmetric multilinear map out of `M^n` descends to `Sym[K] ι M` (`symLift_tprod`);
* `symMap`, `symCongr`: functoriality of `Sym[K] ι` in the module, and its linear equivalences;
* `prodSpan K M n`: the span of `∏ i, ι (v i)` in `SymmetricAlgebra K M`;
* `symEquiv K M n : Sym[K]^n M ≃ₗ[K] prodSpan K M n` with `symEquiv (⨂ₛ v) = ∏ i, ι (v i)` (`symEquiv_tprod`).

Injectivity is the content: through `SymmetricAlgebra.equivMvPolynomial` of a basis `b`, a monomial of degree `n`
is sent back to `⨂ₛ (b ∘ f)` for any `f` listing its variables with multiplicity; two such `f` differ by a
permutation (`exists_perm_of_card_fiber`), so the choice does not matter in `Sym`. -/

open scoped TensorProduct

namespace TargetO.SymPowIso

section Perm

/-- Two maps with fibres of equal size differ by a permutation of the source. -/
theorem exists_perm_of_card_fiber {α β : Type*} [Fintype α] [DecidableEq β] (f g : α → β)
    (h : ∀ k, Fintype.card {i // f i = k} = Fintype.card {i // g i = k}) :
    ∃ σ : Equiv.Perm α, ∀ i, g (σ i) = f i := by
  classical
  let e : ∀ k, {i // f i = k} ≃ {i // g i = k} := fun k => Fintype.equivOfCardEq (h k)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
    fun i => ?_⟩
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply]
  exact (e (f i) ⟨i, rfl⟩).2

theorem sum_single_apply {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (k : β) :
    (∑ i, Finsupp.single (f i) 1 : β →₀ ℕ) k = Fintype.card {i // f i = k} := by
  classical
  rw [Finsupp.finset_sum_apply, Fintype.card_subtype]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_boole]
  simp

theorem exists_perm_of_sum_single {α β : Type*} [Fintype α] [DecidableEq β] (f g : α → β)
    (h : (∑ i, Finsupp.single (f i) 1 : β →₀ ℕ) = ∑ i, Finsupp.single (g i) 1) :
    ∃ σ : Equiv.Perm α, ∀ i, g (σ i) = f i :=
  exists_perm_of_card_fiber f g fun k => by
    rw [← sum_single_apply, ← sum_single_apply, h]

end Perm

variable (K : Type) [Field K]

section Lift

variable {K} {M : Type*} [AddCommGroup M] [Module K M] {ι : Type}

/-- Universal property of `Sym[K] ι M`: a multilinear map invariant under permutations descends. -/
noncomputable def symLift {N : Type*} [AddCommGroup N] [Module K N] (f : MultilinearMap K (fun _ : ι => M) N)
    (h : ∀ (e : Equiv.Perm ι) (v : ι → M), f (fun i => v (e i)) = f v) : Sym[K] ι M →ₗ[K] N where
  toFun := AddCon.lift _ (PiTensorProduct.lift f).toAddMonoidHom (by
    refine AddCon.addConGen_le.2 ?_
    intro x y hxy
    cases hxy with
    | perm e g =>
      rw [AddCon.ker_rel]
      simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.lift.tprod]
      exact (h e g).symm)
  map_add' x y := map_add (AddCon.lift _ (PiTensorProduct.lift f).toAddMonoidHom _) x y
  map_smul' r x := by
    refine AddCon.induction_on x (fun x => ?_)
    exact (PiTensorProduct.lift f).map_smul r x

theorem symLift_tprod {N : Type*} [AddCommGroup N] [Module K N] (f : MultilinearMap K (fun _ : ι => M) N)
    (h : ∀ (e : Equiv.Perm ι) (v : ι → M), f (fun i => v (e i)) = f v) (v : ι → M) :
    symLift f h (SymmetricPower.tprod K v) = f v := by
  exact PiTensorProduct.lift.tprod v

/-- Two linear maps out of `Sym[K] ι M` agreeing on pure symmetric tensors are equal. -/
theorem sym_ext {N : Type*} [AddCommGroup N] [Module K N] {φ ψ : Sym[K] ι M →ₗ[K] N}
    (h : ∀ v : ι → M, φ (SymmetricPower.tprod K v) = ψ (SymmetricPower.tprod K v)) : φ = ψ :=
  LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top K ι M) h

variable {M' : Type*} [AddCommGroup M'] [Module K M']

/-- Functoriality of `Sym[K] ι` in the module: `⨂ₛ v ↦ ⨂ₛ (g ∘ v)`. -/
noncomputable def symMap (g : M →ₗ[K] M') : Sym[K] ι M →ₗ[K] Sym[K] ι M' :=
  symLift ((SymmetricPower.tprod K (ι := ι) (M := M')).compLinearMap (fun _ => g))
    (fun e v => by
      simp only [MultilinearMap.compLinearMap_apply]
      exact SymmetricPower.tprod_equiv e (fun i => g (v i)))

theorem symMap_tprod (g : M →ₗ[K] M') (v : ι → M) :
    symMap g (SymmetricPower.tprod K v) = SymmetricPower.tprod K (fun i => g (v i)) := by
  rw [symMap, symLift_tprod]; rfl

/-- A linear equivalence of modules induces one of their symmetric powers. -/
noncomputable def symCongr (g : M ≃ₗ[K] M') : Sym[K] ι M ≃ₗ[K] Sym[K] ι M' :=
  LinearEquiv.ofLinear (symMap (ι := ι) g.toLinearMap) (symMap g.symm.toLinearMap)
    (sym_ext fun v => by simp [symMap_tprod]) (sym_ext fun v => by simp [symMap_tprod])

theorem symCongr_tprod (g : M ≃ₗ[K] M') (v : ι → M) :
    symCongr g (SymmetricPower.tprod K v) = SymmetricPower.tprod K (fun i => g (v i)) :=
  symMap_tprod g.toLinearMap v

end Lift

variable (M : Type*) [AddCommGroup M] [Module K M] (n : ℕ)

/-- The span of the `n`-fold products `∏ i, ι (v i)` in the symmetric algebra. -/
def prodSpan : Submodule K (SymmetricAlgebra K M) :=
  Submodule.span K (Set.range fun v : Fin n → M => ∏ i, SymmetricAlgebra.ι K M (v i))

/-- The product map `Sym[K]^n M → SymmetricAlgebra K M`, `⨂ₛ v ↦ ∏ i, ι (v i)`. -/
noncomputable def toAlg : Sym[K]^n M →ₗ[K] SymmetricAlgebra K M :=
  symLift ((MultilinearMap.mkPiAlgebra K (Fin n) (SymmetricAlgebra K M)).compLinearMap
      (fun _ => SymmetricAlgebra.ι K M))
    (fun e v => by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
      exact Equiv.prod_comp e (fun i => SymmetricAlgebra.ι K M (v i)))

variable {K M n}

theorem toAlg_tprod (v : Fin n → M) :
    toAlg K M n (SymmetricPower.tprod K v) = ∏ i, SymmetricAlgebra.ι K M (v i) := by
  rw [toAlg, symLift_tprod]
  simp

variable (K M n)

theorem range_toAlg : LinearMap.range (toAlg K M n) = prodSpan K M n := by
  rw [LinearMap.range_eq_map, ← SymmetricPower.span_tprod_eq_top, Submodule.map_span, prodSpan,
    ← Set.range_comp]
  congr 2
  funext v
  exact toAlg_tprod v

section Inverse

variable {κ : Type*} (b : Module.Basis κ K M)

open Classical in
/-- On monomials: a degree-`n` monomial `∏ X (f i)` goes to `⨂ₛ (b ∘ f)`; others to `0`. -/
noncomputable def monoBack (d : κ →₀ ℕ) : Sym[K]^n M :=
  if h : ∃ f : Fin n → κ, (∑ i, Finsupp.single (f i) 1 : κ →₀ ℕ) = d then
    SymmetricPower.tprod K (fun i => b (h.choose i))
  else 0

theorem monoBack_eq (f : Fin n → κ) :
    monoBack K M n b (∑ i, Finsupp.single (f i) 1) = SymmetricPower.tprod K (fun i => b (f i)) := by
  classical
  have h : ∃ g : Fin n → κ, (∑ i, Finsupp.single (g i) 1 : κ →₀ ℕ) = ∑ i, Finsupp.single (f i) 1 := ⟨f, rfl⟩
  rw [monoBack, dif_pos h]
  obtain ⟨σ, hσ⟩ := exists_perm_of_sum_single _ _ h.choose_spec
  rw [← SymmetricPower.tprod_equiv σ (fun i => b (f i))]
  congr 1
  funext i
  rw [hσ i]

/-- The inverse on the polynomial side, defined on the monomial basis. -/
noncomputable def polyBack : MvPolynomial κ K →ₗ[K] Sym[K]^n M :=
  (MvPolynomial.basisMonomials κ K).constr K (monoBack K M n b)

theorem polyBack_toAlg :
    polyBack K M n b ∘ₗ (SymmetricAlgebra.equivMvPolynomial b).toLinearMap ∘ₗ toAlg K M n = LinearMap.id := by
  classical
  apply sym_ext
  intro v
  have hm := congrArg (fun φ => φ v) (Module.Basis.ext_multilinear (fun _ : Fin n => b)
    (f := (polyBack K M n b ∘ₗ (SymmetricAlgebra.equivMvPolynomial b).toLinearMap ∘ₗ toAlg K M n).compMultilinearMap
      (SymmetricPower.tprod K))
    (g := SymmetricPower.tprod K) (fun f => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply, toAlg_tprod,
        AlgEquiv.toLinearMap_apply, map_prod, SymmetricAlgebra.equivMvPolynomial_ι_apply]
      have hX : (∏ i, MvPolynomial.X (R := K) (f i)) =
          MvPolynomial.monomial (∑ i, Finsupp.single (f i) 1) 1 := by
        rw [MvPolynomial.monomial_sum_one]
        rfl
      rw [hX, polyBack, show (MvPolynomial.monomial (∑ i, Finsupp.single (f i) 1) (1 : K)) =
          MvPolynomial.basisMonomials κ K (∑ i, Finsupp.single (f i) 1) by
        simp [MvPolynomial.coe_basisMonomials], Module.Basis.constr_basis]
      exact monoBack_eq K M n b f))
  simpa using hm

end Inverse

theorem toAlg_injective : Function.Injective (toAlg K M n) := by
  let b := Module.Basis.ofVectorSpace K M
  have h := polyBack_toAlg K M n b
  intro x y hxy
  have := congrArg (fun φ => φ x) h
  have hy := congrArg (fun φ => φ y) h
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this hy
  rw [← this, ← hy, hxy]

/-- `Sym[K]^n M ≅` the span of `n`-fold products in `SymmetricAlgebra K M`. -/
noncomputable def symEquiv : Sym[K]^n M ≃ₗ[K] prodSpan K M n :=
  (LinearEquiv.ofInjective (toAlg K M n) (toAlg_injective K M n)).trans
    (LinearEquiv.ofEq _ _ (range_toAlg K M n))

variable {K M n}

theorem symEquiv_tprod (v : Fin n → M) :
    (symEquiv K M n (SymmetricPower.tprod K v) : SymmetricAlgebra K M) = ∏ i, SymmetricAlgebra.ι K M (v i) := by
  rw [symEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  exact toAlg_tprod v

end TargetO.SymPowIso

#print axioms TargetO.SymPowIso.symEquiv
#print axioms TargetO.SymPowIso.symEquiv_tprod
