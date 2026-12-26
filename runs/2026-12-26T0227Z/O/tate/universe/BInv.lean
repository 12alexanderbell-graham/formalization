import Closure.UnivTateBFunctor
import Closure.UnivTateBConst

/-!
# O176 TateDivisorsSurface, reader B: reader B's pullback is functorial, at EVERY universe (run 2026-12-26T0227Z)

Run 2026-12-23T2027Z's `TateBInv` section `Functor` (universe 0) and run 2026-12-23T1827Z's `TateBPullZB.pullH_eq`,
with `Scheme.{0}` replaced by `Scheme.{u}`; proofs unchanged. Added: the coefficient-general form `pullH_comp_of`, the
`μ_N` compatibility `mu_compat` (from `gm_compat` through `kernel.ι`), and `pullH_comp_mu`. Mathlib and reader B only.

* `rB_compat`, `const_compat`: reader B's `constMap` is compatible with `UnivTateBFunctor.theta`;
* **`pullH_comp_of`**: `pullH a φa m ∘ pullH b φb m = pullH (a ≫ b) φab m` whenever
  `θ.hom.app G ≫ (pull a).map φb ≫ φa = φab` (`ExtComp.pullExt_comp`);
* **`pullH_comp`** (𝔾_m, `gm_compat`) and **`pullH_comp_mu`** (`μ_N`, `mu_compat`).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

universe u

namespace UnivTateBInv

noncomputable section

/-- Reader B's `pullH` in the normal form of `ExtSandwich.pullExt` (run 2026-12-23T1827Z's `TateBPullZB.pullH_eq`,
at every universe). -/
lemma pullH_eq {Y Z : Scheme.{u}} (g : Y ⟶ Z) {G : ReaderTateB.Sh Z} {F : ReaderTateB.Sh Y}
    (φ : (ReaderTateB.pull g).obj G ⟶ F) (m : ℕ) (y : ReaderTateB.Hn Z G m) :
    ReaderTateB.pullH g φ m y = ExtSandwich.pullExt (ReaderTateB.pull g) (ReaderTateB.constMap g) φ y := by
  change ((Ext.mk₀ (ReaderTateB.constMap g)).comp (y.mapExactFunctor (ReaderTateB.pull g)) (zero_add m)).comp
    (Ext.mk₀ φ) (add_zero m) = _
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

section Functor

variable {Y' Y X : Scheme.{u}} (a : Y' ⟶ Y) (b : Y ⟶ X)

/-- Bookkeeping for `rB_compat`: a chain of three generator identities, stated over any category so that the
concrete steps are checked by `exact` (definitional unfolding), not `rw`. -/
lemma chain {C : Type*} [Category* C] {A B B' D E : C} (t : A ⟶ B) (x : B ⟶ B') (y : B' ⟶ D) (z : D ⟶ E)
    (w : B ⟶ E) (s1 : A ⟶ B') (s2 : A ⟶ D) (s3 : A ⟶ E) (h1 : t ≫ x = s1) (h2 : s1 ≫ y = s2)
    (h3 : s2 ≫ z = s3) (h4 : t ≫ w = s3) : t ≫ (x ≫ (y ≫ z)) = t ≫ w := by
  rw [h4, ← h3, ← h2, ← h1]
  simp only [Category.assoc]

/-- `rB` (the inverse of `constMap`) is compatible with `theta`. -/
theorem rB_compat :
    (UnivTateBFunctor.theta a b).hom.app (ReaderTateB.ZZ X) ≫ (ReaderTateB.pull a).map (UnivTateBConst.rB b) ≫
      UnivTateBConst.rB a = UnivTateBConst.rB (a ≫ b) := by
  apply ((ReaderTateB.adj (a ≫ b)).homEquiv _ _).injective
  rw [UnivTateBFunctor.transpose_theta, UnivTateBFunctor.transpose_adjC]
  apply ConstGen.toSheafify_const_hom_ext
  rintro ⟨V⟩
  have e1 := UnivTateBConst.rB_canonical b V
  have e2 : (toSheafify (ReaderTateB.J Y) ((Functor.const _).obj UnivTateBConst.M)).app
        (op ((ReaderTateB.siteMap b).obj V)) ≫
      ((ReaderTateB.push b).map ((ReaderTateB.adj a).homEquiv _ _ (UnivTateBConst.rB a))).hom.app (op V) =
      (toSheafify (ReaderTateB.J Y') ((Functor.const _).obj UnivTateBConst.M)).app
        (op ((ReaderTateB.siteMap a).obj ((ReaderTateB.siteMap b).obj V))) :=
    UnivTateBConst.rB_canonical a ((ReaderTateB.siteMap b).obj V)
  have e3 := UnivTateBConst.rB_canonical (a ≫ b) V
  have e4 := ConstGen.generator_map (ReaderTateB.J Y') UnivTateBConst.M ((UnivTateBFunctor.eps a b).inv.app V).op
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  exact chain _ (((ReaderTateB.adj b).homEquiv _ _ (UnivTateBConst.rB b)).hom.app (op V)) _ _ _ _ _ _ e1 e2 e4 e3

/-- **`constMap` is compatible with `theta`.** -/
theorem const_compat :
    ReaderTateB.constMap (a ≫ b) ≫ (UnivTateBFunctor.theta a b).hom.app (ReaderTateB.ZZ X) =
      ReaderTateB.constMap a ≫ (ReaderTateB.pull a).map (ReaderTateB.constMap b) := by
  have ha := UnivTateBConst.constMap_rB a
  have hb := UnivTateBConst.constMap_rB b
  have hab := UnivTateBConst.constMap_rB (a ≫ b)
  haveI := ReaderTateB.isIso_constMap a
  haveI := ReaderTateB.isIso_constMap b
  have ha' : UnivTateBConst.rB a ≫ ReaderTateB.constMap a = 𝟙 _ := by
    rw [← UnivTateBConst.inv_constMap a, IsIso.inv_hom_id]
  have hb' : UnivTateBConst.rB b ≫ ReaderTateB.constMap b = 𝟙 _ := by
    rw [← UnivTateBConst.inv_constMap b, IsIso.inv_hom_id]
  have hF : (ReaderTateB.pull a).map (UnivTateBConst.rB b) ≫ (ReaderTateB.pull a).map (ReaderTateB.constMap b) =
      𝟙 _ := by
    rw [← Functor.map_comp, hb', CategoryTheory.Functor.map_id]
  calc ReaderTateB.constMap (a ≫ b) ≫ (UnivTateBFunctor.theta a b).hom.app (ReaderTateB.ZZ X)
      = ReaderTateB.constMap (a ≫ b) ≫ ((UnivTateBFunctor.theta a b).hom.app (ReaderTateB.ZZ X) ≫
          ((ReaderTateB.pull a).map (UnivTateBConst.rB b) ≫ UnivTateBConst.rB a)) ≫
          (ReaderTateB.constMap a ≫ (ReaderTateB.pull a).map (ReaderTateB.constMap b)) := by
        simp only [Category.assoc]
        rw [reassoc_of% ha', hF]
        exact (congrArg (ReaderTateB.constMap (a ≫ b) ≫ ·) (Category.comp_id _)).symm
    _ = ReaderTateB.constMap a ≫ (ReaderTateB.pull a).map (ReaderTateB.constMap b) := by
        rw [rB_compat, reassoc_of% hab]

/-- **Reader B's pullback is functorial**, for any coefficient maps compatible with `theta`. -/
theorem pullH_comp_of {G : ReaderTateB.Sh X} {Gb : ReaderTateB.Sh Y} {Ga : ReaderTateB.Sh Y'}
    (φb : (ReaderTateB.pull b).obj G ⟶ Gb) (φa : (ReaderTateB.pull a).obj Gb ⟶ Ga)
    (φab : (ReaderTateB.pull (a ≫ b)).obj G ⟶ Ga)
    (hφ : (UnivTateBFunctor.theta a b).hom.app G ≫ (ReaderTateB.pull a).map φb ≫ φa = φab)
    (m : ℕ) (y : ReaderTateB.Hn X G m) :
    ReaderTateB.pullH a φa m (ReaderTateB.pullH b φb m y) = ReaderTateB.pullH (a ≫ b) φab m y := by
  rw [pullH_eq, pullH_eq, pullH_eq]
  exact ExtComp.pullExt_comp (ReaderTateB.pull b) (ReaderTateB.pull a) (ReaderTateB.pull (a ≫ b))
    (UnivTateBFunctor.theta a b) (ReaderTateB.constMap b) (ReaderTateB.constMap a) (ReaderTateB.constMap (a ≫ b))
    φb φa φab (const_compat a b) hφ y

/-- **Reader B's pullback is functorial** (𝔾_m coefficients). -/
theorem pullH_comp (m : ℕ) (y : ReaderTateB.Hn X (ReaderTateB.Gm X) m) :
    ReaderTateB.pullH a (ReaderTateB.gmMap a) m (ReaderTateB.pullH b (ReaderTateB.gmMap b) m y) =
      ReaderTateB.pullH (a ≫ b) (ReaderTateB.gmMap (a ≫ b)) m y :=
  pullH_comp_of a b _ _ _ (UnivTateBFunctor.gm_compat a b) m y

/-- Bookkeeping for `mu_compat`, over any category: the concrete objects (`mu Y N` is a `def` of a kernel) make `rw`
fail ("motive is not type correct"), so the steps are checked by `exact` on variables. -/
lemma mu_square {C : Type*} [Category* C] {A A' B B' D D' K E : C} (t : A ⟶ B) (pm : B ⟶ D) (ma : D ⟶ K)
    (ι : K ⟶ E) (mab : A ⟶ K) (paι : D ⟶ D') (ga : D' ⟶ E) (pbι : B ⟶ B') (pgb : B' ⟶ D') (pabι : A ⟶ A')
    (θG : A' ⟶ B') (gab : A' ⟶ E) (h1 : ma ≫ ι = paι ≫ ga) (h2 : pm ≫ paι = pbι ≫ pgb)
    (hn : pabι ≫ θG = t ≫ pbι) (hg : θG ≫ pgb ≫ ga = gab) (h3 : mab ≫ ι = pabι ≫ gab) :
    (t ≫ pm ≫ ma) ≫ ι = mab ≫ ι := by
  rw [h3, ← hg, reassoc_of% hn, Category.assoc, Category.assoc, h1, reassoc_of% h2]

/-- **`muMap` is compatible with `theta`** (from `gm_compat`, through `kernel.ι`). -/
theorem mu_compat (N : ℕ) :
    (UnivTateBFunctor.theta a b).hom.app (ReaderTateB.mu X N) ≫ (ReaderTateB.pull a).map (ReaderTateB.muMap b N) ≫
      ReaderTateB.muMap a N = ReaderTateB.muMap (a ≫ b) N := by
  refine (cancel_mono (kernel.ι (N • 𝟙 (ReaderTateB.Gm Y')))).1 ?_
  have h2 := ((ReaderTateB.pull a).map_comp _ _).symm.trans
    ((congrArg (ReaderTateB.pull a).map (ReaderTateB.muMap_ι b N)).trans ((ReaderTateB.pull a).map_comp _ _))
  exact mu_square _ _ _ _ _ _ _ _ _ _ _ _ (ReaderTateB.muMap_ι a N) h2
    ((UnivTateBFunctor.theta a b).hom.naturality (kernel.ι (N • 𝟙 (ReaderTateB.Gm X))))
    (UnivTateBFunctor.gm_compat a b) (ReaderTateB.muMap_ι (a ≫ b) N)

/-- **Reader B's pullback is functorial** (`μ_N` coefficients). -/
theorem pullH_comp_mu (N m : ℕ) (y : ReaderTateB.Hn X (ReaderTateB.mu X N) m) :
    ReaderTateB.pullH a (ReaderTateB.muMap a N) m (ReaderTateB.pullH b (ReaderTateB.muMap b N) m y) =
      ReaderTateB.pullH (a ≫ b) (ReaderTateB.muMap (a ≫ b) N) m y :=
  pullH_comp_of a b _ _ _ (mu_compat a b N) m y

end Functor

end

end UnivTateBInv

#print axioms UnivTateBInv.pullH_comp
#print axioms UnivTateBInv.pullH_comp_mu
