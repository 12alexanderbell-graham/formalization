import Closure.TateBFunctor
import Closure.TateBConst
import Closure.TateBDeltaPull

/-!
# O176 TateDivisorsSurface, reader B: reader B's pullback is functorial, so its cycle classes are Galois invariant
(run 2026-12-23T2027Z)

Piece (c)(iv) of the closure plan. Mathlib and reader B only (no outside import). At universe 0.

* `rB_compat`, `const_compat`: reader B's constant comparison `constMap` is compatible with `TateBFunctor.theta`
  (through its inverse `TateBConst.rB`, whose transpose is pinned on generators by `TateBConst.rB_canonical`);
* **`pullH_comp`**: `pullH a (gmMap a) m ∘ pullH b (gmMap b) m = pullH (a ≫ b) (gmMap (a ≫ b)) m`
  (`ExtComp.pullExt_comp` with `TateBFunctor.gm_compat`);
* **`gal_cl`**: `gal f Ω ℓ σ (cl L) = cl L` for every `σ`, since `conj σ ≫ fst = fst`
  (`TateBDeltaPull.delta_pull` along `conj σ`);
* `gal_clZ`, `gal_clQ`: the same for reader B's `clZ` and `clQ` (the inclusion half of both reading claims).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct

namespace TateBInv

noncomputable section

section Functor

variable {Y' Y X : Scheme.{0}} (a : Y' ⟶ Y) (b : Y ⟶ X)

/-- Bookkeeping for `rB_compat`: a chain of three generator identities, stated over any category so that the
concrete steps are checked by `exact` (definitional unfolding), not `rw`. -/
lemma chain {C : Type*} [Category* C] {A B B' D E : C} (t : A ⟶ B) (x : B ⟶ B') (y : B' ⟶ D) (z : D ⟶ E)
    (w : B ⟶ E) (s1 : A ⟶ B') (s2 : A ⟶ D) (s3 : A ⟶ E) (h1 : t ≫ x = s1) (h2 : s1 ≫ y = s2)
    (h3 : s2 ≫ z = s3) (h4 : t ≫ w = s3) : t ≫ (x ≫ (y ≫ z)) = t ≫ w := by
  rw [h4, ← h3, ← h2, ← h1]
  simp only [Category.assoc]

/-- `rB` (the inverse of `constMap`) is compatible with `theta`. -/
theorem rB_compat :
    (TateBFunctor.theta a b).hom.app (ReaderTateB.ZZ X) ≫ (ReaderTateB.pull a).map (TateBConst.rB b) ≫
      TateBConst.rB a = TateBConst.rB (a ≫ b) := by
  apply ((ReaderTateB.adj (a ≫ b)).homEquiv _ _).injective
  rw [TateBFunctor.transpose_theta, TateBFunctor.transpose_adjC]
  apply ConstGen.toSheafify_const_hom_ext
  rintro ⟨V⟩
  have e1 := TateBConst.rB_canonical b V
  have e2 : (toSheafify (ReaderTateB.J Y) ((Functor.const _).obj TateBConst.M)).app
        (op ((ReaderTateB.siteMap b).obj V)) ≫
      ((ReaderTateB.push b).map ((ReaderTateB.adj a).homEquiv _ _ (TateBConst.rB a))).hom.app (op V) =
      (toSheafify (ReaderTateB.J Y') ((Functor.const _).obj TateBConst.M)).app
        (op ((ReaderTateB.siteMap a).obj ((ReaderTateB.siteMap b).obj V))) :=
    TateBConst.rB_canonical a ((ReaderTateB.siteMap b).obj V)
  have e3 := TateBConst.rB_canonical (a ≫ b) V
  have e4 := ConstGen.generator_map (ReaderTateB.J Y') TateBConst.M ((TateBFunctor.eps a b).inv.app V).op
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  exact chain _ (((ReaderTateB.adj b).homEquiv _ _ (TateBConst.rB b)).hom.app (op V)) _ _ _ _ _ _ e1 e2 e4 e3

/-- **`constMap` is compatible with `theta`.** -/
theorem const_compat :
    ReaderTateB.constMap (a ≫ b) ≫ (TateBFunctor.theta a b).hom.app (ReaderTateB.ZZ X) =
      ReaderTateB.constMap a ≫ (ReaderTateB.pull a).map (ReaderTateB.constMap b) := by
  have ha := TateBConst.constMap_rB a
  have hb := TateBConst.constMap_rB b
  have hab := TateBConst.constMap_rB (a ≫ b)
  haveI := ReaderTateB.isIso_constMap a
  haveI := ReaderTateB.isIso_constMap b
  have ha' : TateBConst.rB a ≫ ReaderTateB.constMap a = 𝟙 _ := by
    rw [← TateBConst.inv_constMap a, IsIso.inv_hom_id]
  have hb' : TateBConst.rB b ≫ ReaderTateB.constMap b = 𝟙 _ := by
    rw [← TateBConst.inv_constMap b, IsIso.inv_hom_id]
  have hF : (ReaderTateB.pull a).map (TateBConst.rB b) ≫ (ReaderTateB.pull a).map (ReaderTateB.constMap b) = 𝟙 _ := by
    rw [← Functor.map_comp, hb', CategoryTheory.Functor.map_id]
  calc ReaderTateB.constMap (a ≫ b) ≫ (TateBFunctor.theta a b).hom.app (ReaderTateB.ZZ X)
      = ReaderTateB.constMap (a ≫ b) ≫ ((TateBFunctor.theta a b).hom.app (ReaderTateB.ZZ X) ≫
          ((ReaderTateB.pull a).map (TateBConst.rB b) ≫ TateBConst.rB a)) ≫
          (ReaderTateB.constMap a ≫ (ReaderTateB.pull a).map (ReaderTateB.constMap b)) := by
        simp only [Category.assoc]
        rw [reassoc_of% ha', hF]
        exact (congrArg (ReaderTateB.constMap (a ≫ b) ≫ ·) (Category.comp_id _)).symm
    _ = ReaderTateB.constMap a ≫ (ReaderTateB.pull a).map (ReaderTateB.constMap b) := by
        rw [rB_compat, reassoc_of% hab]

/-- **Reader B's pullback is functorial** (𝔾_m coefficients). -/
theorem pullH_comp (m : ℕ) (y : ReaderTateB.Hn X (ReaderTateB.Gm X) m) :
    ReaderTateB.pullH a (ReaderTateB.gmMap a) m (ReaderTateB.pullH b (ReaderTateB.gmMap b) m y) =
      ReaderTateB.pullH (a ≫ b) (ReaderTateB.gmMap (a ≫ b)) m y := by
  rw [TateBPullZB.pullH_eq, TateBPullZB.pullH_eq, TateBPullZB.pullH_eq]
  exact ExtComp.pullExt_comp (ReaderTateB.pull b) (ReaderTateB.pull a) (ReaderTateB.pull (a ≫ b))
    (TateBFunctor.theta a b) (ReaderTateB.constMap b) (ReaderTateB.constMap a) (ReaderTateB.constMap (a ≫ b))
    (ReaderTateB.gmMap b) (ReaderTateB.gmMap a) (ReaderTateB.gmMap (a ≫ b)) (const_compat a b)
    (TateBFunctor.gm_compat a b) y

end Functor

section Cycle

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (Ω : Type) [Field Ω] [Algebra k Ω]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

lemma conj_fst (σ : Ω ≃ₐ[k] Ω) :
    ReaderTateB.conj f Ω σ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) :=
  pullback.lift_fst _ _ _

/-- Pulling back to `X_Ω` lands in the `conj σ`-invariants, for every `σ`. -/
theorem picBar_conj (σ : Ω ≃ₐ[k] Ω) (L : ReaderTateB.Pic X) :
    ReaderTateB.pullH (ReaderTateB.conj f Ω σ) (ReaderTateB.gmMap (ReaderTateB.conj f Ω σ)) 1
      (ReaderTateB.picBar f Ω L) = ReaderTateB.picBar f Ω L := by
  have h := pullH_comp (ReaderTateB.conj f Ω σ) (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) 1 L
  refine h.trans ?_
  unfold ReaderTateB.picBar
  rw [conj_fst f Ω σ]

/-- **Reader B's cycle classes are fixed by every `σ ∈ Gal(Ω/k)`.** -/
theorem gal_cl (σ : Ω ≃ₐ[k] Ω) (L : ReaderTateB.Pic X) :
    ReaderTateB.gal f Ω ℓ σ (ReaderTateB.cl f Ω ℓ hℓ L) = ReaderTateB.cl f Ω ℓ hℓ L := by
  apply Subtype.ext
  funext n
  change ReaderTateB.pullH (ReaderTateB.conj f Ω σ) (ReaderTateB.muMap (ReaderTateB.conj f Ω σ) (ℓ ^ n)) 2
      ((ReaderTateB.picBar f Ω L).comp (ReaderTateB.kummerBar f Ω ℓ hℓ n).extClass (rfl : 1 + 1 = 2)) =
    (ReaderTateB.picBar f Ω L).comp (ReaderTateB.kummerBar f Ω ℓ hℓ n).extClass (rfl : 1 + 1 = 2)
  rw [TateBDeltaPull.delta_pull (ReaderTateB.conj f Ω σ) (ℓ ^ n) (ReaderTateB.kummerBar f Ω ℓ hℓ n)
    (ReaderTateB.kummerBar f Ω ℓ hℓ n) 1, picBar_conj]

/-- The inclusion half of reader B's integral claim. -/
theorem gal_clZ (σ : Ω ≃ₐ[k] Ω) (t : ℤ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X) :
    ReaderTateB.gal f Ω ℓ σ (ReaderTateB.clZ f Ω ℓ hℓ t) = ReaderTateB.clZ f Ω ℓ hℓ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a L =>
    simp only [ReaderTateB.clZ, LinearMap.liftBaseChange_tmul, map_smul]
    exact congrArg (a • ·) (gal_cl f Ω ℓ hℓ σ L)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The inclusion half of reader B's rational claim. -/
theorem gal_clQ (σ : Ω ≃ₐ[k] Ω) (t : ℚ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X) :
    (ReaderTateB.gal f Ω ℓ σ).baseChange ℚ_[ℓ] (ReaderTateB.clQ f Ω ℓ hℓ t) = ReaderTateB.clQ f Ω ℓ hℓ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul q L =>
    simp only [ReaderTateB.clQ, LinearMap.liftBaseChange_tmul, map_smul]
    refine congrArg (q • ·) ?_
    change (ReaderTateB.gal f Ω ℓ σ).baseChange ℚ_[ℓ] ((1 : ℚ_[ℓ]) ⊗ₜ ReaderTateB.cl f Ω ℓ hℓ L) =
      (1 : ℚ_[ℓ]) ⊗ₜ ReaderTateB.cl f Ω ℓ hℓ L
    rw [LinearMap.baseChange_tmul, gal_cl]
  | add x y hx hy => simp only [map_add, hx, hy]

end Cycle

end

end TateBInv
