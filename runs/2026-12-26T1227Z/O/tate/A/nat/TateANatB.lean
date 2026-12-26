import Closure.TateAGm
import Closure.TateANat

/-!
# Reader A's cohomology at `X`, natural in the sheaf; the Kummer sequence; reader A's levels as reader B's
(run 2026-12-26T1227Z)

Piece (a5), second half, steps (i) and (ii), of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176
TateDivisorsSurface, blind reader A), at every object `Xo g` of reader A's site (`g : Y ⟶ Spec k`; reader A's
`X_K` is `Xo (pullback.fst f _ ≫ f)`):

* **`hhB_comp`**: `TateAB.hhB` commutes with composition on the right by any `Ext` class `e`, which becomes
  `e.mapExactFunctor (TateAGm.bFun g)`; so `hhB_mk₀` (morphisms of sheaves) and `hhB_extClass` (connecting maps);
* **`kummerIso`**: `bFun g` sends reader A's Kummer sequence `μ_{ℓⁿ} → 𝔾_m → 𝔾_m` to reader B's `kummer Y (ℓ ^ n)`
  (`muIso`, `gmIso`, `gmIso`);
* **`phi`** (`Pic_A ≃+ Pic_B`) and **`psi`** (reader A's level `H²(·, μ_{ℓⁿ})` ≃+ reader B's `H2`), with
  **`psi_tr`** (reader A's transition `push (muMap n)` is reader B's `Sheaf.H.map (trans n)`) and **`psi_kummer`**
  (reader A's Kummer boundary is reader B's Kummer class on the transported `Pic`).
-/

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency false

namespace TateANatB

noncomputable section

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ ReaderTateA.SpecK k)

instance : (TateASlice.sheafEquiv g).functor.Additive := Functor.additive_of_preserves_binary_products _

instance (Z : Scheme.{u}) : (SheafHTransport.congrU Z).inverse.Additive := Functor.additive_of_preserves_binary_products _

instance : PreservesFiniteColimits (TateAGm.bFun g) := by
  have : PreservesFiniteColimits (SmallBig.res (ReaderTateA.Xo g).left ⋙
      (SheafHTransport.congrU (ReaderTateA.Xo g).left).inverse) := comp_preservesFiniteColimits _ _
  have : PreservesFiniteColimits ((TateASlice.sheafEquiv g).functor ⋙ SmallBig.res (ReaderTateA.Xo g).left ⋙
      (SheafHTransport.congrU (ReaderTateA.Xo g).left).inverse) := comp_preservesFiniteColimits _ _
  exact comp_preservesFiniteColimits _ _

/-- The class part of `hhB_comp`: the four exact functors and the change of universe, composed. -/
lemma class_eq {F F' : ReaderTateA.Ab k} {m : ℕ} (e : Ext.{u + 2} F F' m) :
    Ext.chgUniv.{u + 1, u + 2}
      (Ext.mapExactFunctor.{u + 2, u + 2}
        ((SheafHTransport.congrU (ReaderTateA.Xo g).left).inverse ⋙ (SheafHTransport.congrU (ReaderTateA.Xo g).left).functor)
        (Ext.mapExactFunctor.{u + 2, u + 2} (SmallBig.res (ReaderTateA.Xo g).left)
          (Ext.mapExactFunctor.{u + 2, u + 2} (TateASlice.sheafEquiv g).functor
            (Ext.mapExactFunctor.{u + 2, u + 2}
              ((ReaderTateA.J k).overPullback AddCommGrpCat.{u + 1} (ReaderTateA.Xo g)) e)))) =
      Ext.mapExactFunctor.{u + 1, u + 1} (SheafHTransport.congrU (ReaderTateA.Xo g).left).functor
        (Ext.mapExactFunctor.{u + 2, u + 1} (TateAGm.bFun g) e) := by
  have h3 : Ext.mapExactFunctor.{u + 2, u + 1} (TateAGm.bFun g) e =
      Ext.mapExactFunctor.{u + 2, u + 1} (SheafHTransport.congrU (ReaderTateA.Xo g).left).inverse
        (Ext.mapExactFunctor.{u + 2, u + 2} (SmallBig.res (ReaderTateA.Xo g).left)
          (Ext.mapExactFunctor.{u + 2, u + 2} (TateASlice.sheafEquiv g).functor
            (Ext.mapExactFunctor.{u + 2, u + 2}
              ((ReaderTateA.J k).overPullback AddCommGrpCat.{u + 1} (ReaderTateA.Xo g)) e))) :=
    (Ext.comp_mapExactFunctor e _ _).trans ((Ext.comp_mapExactFunctor _ _ _).trans (Ext.comp_mapExactFunctor _ _ _))
  rw [h3]
  exact (ExtNat.mapExactFunctor_chgUniv _ _).trans (Ext.comp_mapExactFunctor _ _ _)

/-- Reader A's cohomology of `Y` as `Sheaf.H` on the big étale site of `Y`, natural. -/
theorem hhBig_comp {F F' : ReaderTateA.Ab k} {n m c : ℕ} (x : ReaderTateA.HH k F n (ReaderTateA.Xo g))
    (e : Ext.{u + 2} F F' m) (h : n + m = c) :
    TateASlice.hhBig g F' c (x.comp e h) =
      (TateASlice.hhBig g F n x).comp (Ext.mapExactFunctor.{u + 2, u + 2} (TateASlice.sheafEquiv g).functor
        (Ext.mapExactFunctor.{u + 2, u + 2}
          ((ReaderTateA.J k).overPullback AddCommGrpCat.{u + 1} (ReaderTateA.Xo g)) e)) h := by
  exact (congrArg (SheafHTransport.hEquiv _ _ (TateASlice.sliceEquiv g) Over.mkIdTerminal _ c)
    (TateANat.extZEquiv_comp (ReaderTateA.J k) (ReaderTateA.Xo g) x e h)).trans (TateANat.hEquiv_comp _ _ _ _ _ _ h)

/-- Reader A's cohomology of `Y` as `Sheaf.H` on the small étale site of `Y`, natural. -/
theorem hhSmall_comp {F F' : ReaderTateA.Ab k} {n m c : ℕ} (x : ReaderTateA.HH k F n (ReaderTateA.Xo g))
    (e : Ext.{u + 2} F F' m) (h : n + m = c) :
    TateASmall.hhSmall g F' c (x.comp e h) =
      (TateASmall.hhSmall g F n x).comp (Ext.mapExactFunctor.{u + 2, u + 2} (SmallBig.res (ReaderTateA.Xo g).left)
        (Ext.mapExactFunctor.{u + 2, u + 2} (TateASlice.sheafEquiv g).functor
          (Ext.mapExactFunctor.{u + 2, u + 2}
            ((ReaderTateA.J k).overPullback AddCommGrpCat.{u + 1} (ReaderTateA.Xo g)) e))) h := by
  exact (congrArg (SmallBig.hSmallBig _ c) (hhBig_comp g x e h)).trans (TateANat.hSmallBig_comp _ _ h)

/-- **`hhB` is natural for every `Ext` class on the right.** -/
theorem hhB_comp {F F' : ReaderTateA.Ab k} {n m c : ℕ} (x : ReaderTateA.HH k F n (ReaderTateA.Xo g))
    (e : Ext.{u + 2} F F' m) (h : n + m = c) :
    TateAB.hhB g F' c (x.comp e h) =
      (TateAB.hhB g F n x).comp (Ext.mapExactFunctor.{u + 2, u + 1} (TateAGm.bFun g) e) h := by
  show (SheafHTransport.hEquivU _ (TateAB.bSheaf g F') c).symm (TateAB.chgUnivAdd.{u + 2, u + 1}
      (ExtTransport.postIso ((SheafHTransport.congrU (ReaderTateA.Xo g).left).counitIso.app
        (TateASmall.smallSheaf g F')).symm c (TateASmall.hhSmall g F' c (x.comp e h)))) = _
  rw [hhSmall_comp]
  change (SheafHTransport.hEquivU _ _ c).symm (Ext.chgUniv.{u + 1, u + 2}
      ((Ext.comp _ _ h).comp (Ext.mk₀ ((SheafHTransport.congrU (ReaderTateA.Xo g).left).counitIso.inv.app _))
        (add_zero c))) = _
  refine (congrArg (fun z => (SheafHTransport.hEquivU _ (TateAB.bSheaf g F') c).symm (Ext.chgUniv.{u + 1, u + 2} z))
    (ExtNat.comp_mk₀_inv_natIso _ (SheafHTransport.congrU (ReaderTateA.Xo g).left).counitIso
      (TateASmall.hhSmall g F n x) _ h)).trans ?_
  rw [ExtNat.chgUniv_comp]
  refine (congrArg (fun q => (SheafHTransport.hEquivU _ (TateAB.bSheaf g F') c).symm (Ext.comp _ q h))
    (class_eq g e)).trans ?_
  exact TateANat.hEquivU_symm_comp _ _ _ _

/-- `hhB` and morphisms of sheaves. -/
theorem hhB_mk₀ {F F' : ReaderTateA.Ab k} {n : ℕ} (x : ReaderTateA.HH k F n (ReaderTateA.Xo g)) (φ : F ⟶ F') :
    TateAB.hhB g F' n (x.comp (Ext.mk₀ φ) (add_zero n)) =
      (TateAB.hhB g F n x).comp (Ext.mk₀ ((TateAGm.bFun g).map φ)) (add_zero n) := by
  rw [hhB_comp, Ext.mapExactFunctor_mk₀]

/-- `hhB` and connecting maps. -/
theorem hhB_extClass {S : ShortComplex (ReaderTateA.Ab k)} (hS : S.ShortExact) {n c : ℕ}
    (x : ReaderTateA.HH k S.X₃ n (ReaderTateA.Xo g)) (h : n + 1 = c) :
    TateAB.hhB g S.X₁ c (x.comp hS.extClass h) =
      (TateAB.hhB g S.X₃ n x).comp ((hS.map_of_exact (TateAGm.bFun g)).extClass : Ext.{u + 1} _ _ 1) h := by
  rw [hhB_comp, Ext.mapExactFunctor_extClass]

/-! ## The Kummer sequence -/

variable (ℓ : ℕ)

lemma muIso_hom_ι (n : ℕ) :
    (TateAGm.muIso g ℓ n).hom ≫ kernel.ι ((ℓ ^ n) • 𝟙 (ReaderTateB.Gm (ReaderTateA.Xo g).left)) =
      (TateAGm.bFun g).map (kernel.ι (ReaderTateA.kum k ℓ n)) ≫ (TateAGm.gmIso g).hom := by
  simp only [TateAGm.muIso, Iso.trans_hom, kernel.mapIso_hom, Category.assoc, kernel.map]
  erw [kernel.lift_ι]
  rw [← Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι]

lemma bFun_kum (n : ℕ) :
    (TateAGm.bFun g).map (ReaderTateA.kum k ℓ n) ≫ (TateAGm.gmIso g).hom =
      (TateAGm.gmIso g).hom ≫ ((ℓ ^ n) • 𝟙 (ReaderTateB.Gm (ReaderTateA.Xo g).left)) := by
  show (TateAGm.bFun g).map ((ℓ ^ n) • 𝟙 (ReaderTateA.Gm k)) ≫ (TateAGm.gmIso g).hom = _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

/-- **`bFun g` sends reader A's Kummer sequence to reader B's.** -/
def kummerIso (n : ℕ) :
    (ReaderTateA.kummerSC k ℓ n).map (TateAGm.bFun g) ≅ ReaderTateB.kummer (ReaderTateA.Xo g).left (ℓ ^ n) :=
  ShortComplex.isoMk (TateAGm.muIso g ℓ n) (TateAGm.gmIso g) (TateAGm.gmIso g)
    (muIso_hom_ι g ℓ n) (bFun_kum g ℓ n).symm

/-- The image of reader A's change of level is reader B's change of level. -/
lemma muIso_trans (n : ℕ) :
    (TateAGm.bFun g).map (ReaderTateA.muMap k ℓ n) ≫ (TateAGm.muIso g ℓ n).hom =
      (TateAGm.muIso g ℓ (n + 1)).hom ≫ ReaderTateB.trans (ReaderTateA.Xo g).left ℓ n := by
  refine (cancel_mono (kernel.ι ((ℓ ^ n) • 𝟙 (ReaderTateB.Gm (ReaderTateA.Xo g).left)))).1 ?_
  rw [Category.assoc, muIso_hom_ι, Category.assoc, ReaderTateB.trans_ι, Preadditive.comp_nsmul, muIso_hom_ι,
    ← Category.assoc, ← Functor.map_comp, ReaderTateA.muMap, kernel.lift_ι, Functor.map_comp, Category.assoc,
    Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul]

/-! ## Reader A's `Pic` and levels as reader B's -/

/-- **Reader A's `Pic` of `Y` is reader B's `Pic Y`.** -/
def phi : ReaderTateA.HH k (ReaderTateA.Gm k) 1 (ReaderTateA.Xo g) ≃+ ReaderTateB.Pic (ReaderTateA.Xo g).left :=
  (TateAB.hhB g (ReaderTateA.Gm k) 1).trans (ExtTransport.postIso (TateAGm.gmIso g) 1)

/-- **Reader A's level `H²(Y, μ_{ℓⁿ})` is reader B's `H2 Y ℓ n`.** -/
def psi (n : ℕ) :
    ReaderTateA.HH k (ReaderTateA.mu k ℓ n) 2 (ReaderTateA.Xo g) ≃+ ReaderTateB.H2 (ReaderTateA.Xo g).left ℓ n :=
  (TateAB.hhB g (ReaderTateA.mu k ℓ n) 2).trans (ExtTransport.postIso (TateAGm.muIso g ℓ n) 2)

/-- **Reader A's transition map is reader B's.** -/
theorem psi_tr (n : ℕ) (x : ReaderTateA.HH k (ReaderTateA.mu k ℓ (n + 1)) 2 (ReaderTateA.Xo g)) :
    psi g ℓ n (ReaderTateA.push (ReaderTateA.muMap k ℓ n) 2 (ReaderTateA.Xo g) x) =
      Sheaf.H.map (ReaderTateB.trans (ReaderTateA.Xo g).left ℓ n) 2 (psi g ℓ (n + 1) x) := by
  simp only [psi, ReaderTateA.push, AddEquiv.trans_apply, ExtTransport.postIso, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Ext.postcomp, Sheaf.H.map_apply, AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply]
  rw [hhB_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, muIso_trans]

variable {ℓ}

/-- **Reader A's Kummer boundary is reader B's Kummer class**, on the transported `Pic`. -/
theorem psi_kummer (hK : ReaderTateA.KummerEpi k ℓ) (n : ℕ)
    (hB : (ReaderTateB.kummer (ReaderTateA.Xo g).left (ℓ ^ n)).ShortExact)
    (x : ReaderTateA.HH k (ReaderTateA.Gm k) 1 (ReaderTateA.Xo g)) :
    psi g ℓ n (ReaderTateA.kummerBoundary g hK n x) = (phi g x).comp hB.extClass rfl := by
  have hA := ReaderTateA.kummerSC_shortExact hK n
  have key : (hA.map_of_exact (TateAGm.bFun g)).extClass.comp (Ext.mk₀ (TateAGm.muIso g ℓ n).hom) (add_zero 1) =
      (Ext.mk₀ (TateAGm.gmIso g).hom).comp hB.extClass (zero_add 1) :=
    (hA.map_of_exact (TateAGm.bFun g)).extClass_naturality hB (kummerIso g ℓ n).hom
  simp only [psi, phi, AddEquiv.trans_apply, ExtTransport.postIso, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    ReaderTateA.kummerBoundary_apply]
  refine (congrArg (fun z => z.comp (Ext.mk₀ (TateAGm.muIso g ℓ n).hom) (add_zero 2))
    (hhB_extClass (S := ReaderTateA.kummerSC k ℓ n) g hA x rfl)).trans ?_
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  refine (congrArg (fun z => (TateAB.hhB g (ReaderTateA.Gm k) 1 x).comp z (rfl : 1 + 1 = 2)) key).trans ?_
  exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

end

end TateANatB

#print axioms TateANatB.hhB_comp
#print axioms TateANatB.kummerIso
#print axioms TateANatB.muIso_trans
#print axioms TateANatB.psi_tr
#print axioms TateANatB.psi_kummer
