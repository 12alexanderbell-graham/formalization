import Closure.TateBCoeff

/-!
# O176 TateDivisorsSurface, reader B: OpenAI's `pull` through reader B's pullback (run 2026-12-23T1627Z)

Piece (c)(iii) of the closure plan, first half. At universe 0.

OpenAI's `InverseImage.pull p a i x = mk₀ (p.constant ℤ).inv ∘ x.mapExactFunctor p.star ∘ mk₀ a` uses the abstract
`p.star`. Proved here (Lean facts, standard axioms):
* `pull_eq`: for EVERY `p : InverseImage g`, `p.pull a i x` is computed with reader B's carried pullback `pullB g`
  instead of `p.star`: `mk₀ (kappa p) ∘ x.mapExactFunctor (pullB g) ∘ mk₀ (starIso⁻¹ ≫ a)`, where
  `kappa p = (p.constant ℤ).inv ≫ starIso` is the one remaining datum of `p` (a map `ℤ_Y → pullB g ℤ_Z`);
* `pullZ_proj_eq`: hence, for every `T : Kummer P ℓ`, the `n`-th component of OpenAI's `T.pullZ g x` is
  `mk₀ (kappa (T.invImage g)) ∘ (proj n x).mapExactFunctor (pullB g) ∘ mk₀ (coeffB g T n)`: reader B's `muMap`
  (`TateBCoeff.coeff_eq`) and reader B's pullback functor; only `kappa` is still OpenAI's.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open OAI.ArithmeticGeometry.FunctionField

namespace TateBPullH

noncomputable section

variable {Y Z : Scheme.{0}} {g : Y ⟶ Z}

instance (g : Y ⟶ Z) : (TateBPull.pullB g).Additive := by
  dsimp only [TateBPull.pullB]
  have : (SheafHTransport.congrU Z).inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : (SheafHTransport.congrU Y).functor.Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

instance (g : Y ⟶ Z) : PreservesFiniteLimits (TateBPull.pullB g) := by
  dsimp only [TateBPull.pullB]
  infer_instance

instance (g : Y ⟶ Z) : PreservesFiniteColimits (TateBPull.pullB g) := by
  dsimp only [TateBPull.pullB]
  infer_instance

/-- The one datum of `p : InverseImage g` that `pull` uses besides `star`: OpenAI's constant comparison, carried
to reader B's pullback. -/
def kappa (p : InverseImage g) : (Const Y).obj (small ℤ) ⟶ (TateBPull.pullB g).obj ((Const Z).obj (small ℤ)) :=
  (p.constant (small ℤ)).inv ≫ (TateBPull.starIso p).hom.app _

/-- **OpenAI's `pull` through reader B's pullback functor.** -/
theorem pull_eq (p : InverseImage g) {A : EtSh Z} {B : EtSh Y} (a : p.star.obj A ⟶ B) (i : ℕ) (x : H A i) :
    p.pull a i x =
      (Ext.mk₀ (kappa p)).comp ((x.mapExactFunctor (TateBPull.pullB g)).comp
        (Ext.mk₀ ((TateBPull.starIso p).inv.app A ≫ a)) (add_zero i)) (zero_add i) := by
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp x (TateBPull.starIso p).hom
  have ha : a = (TateBPull.starIso p).hom.app A ≫ ((TateBPull.starIso p).inv.app A ≫ a) :=
    (Iso.hom_inv_id_app_assoc _ _ _).symm
  rw [InverseImage.pull]
  conv_lhs => rw [ha, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero i) (add_zero 0) (by simp), hnat,
    Ext.comp_assoc _ _ _ (zero_add i) (add_zero i) (by simp),
    ← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add i) (by simp), Ext.mk₀_comp_mk₀]
  rfl

variable {P : Picard} {ℓ : ℕ} [Fact ℓ.Prime] (T : Kummer P ℓ)

/-- **OpenAI's `pullZ`, level by level, through reader B's pullback and reader B's `muMap`.** -/
theorem pullZ_proj_eq (g : Y ⟶ Z) (x : T.HZ Z) (n : ℕ) :
    T.proj n (T.pullZ g x) =
      (Ext.mk₀ (kappa (T.invImage g))).comp (((T.proj n x).mapExactFunctor (TateBPull.pullB g)).comp
        (Ext.mk₀ (TateBCoeff.coeffB g T n)) (add_zero 2)) (zero_add 2) := by
  rw [T.pullZ_proj, pull_eq]
  congr 3
  rw [TateBCoeff.coeff_eq g T n, Iso.inv_hom_id_app_assoc]

end

end TateBPullH
