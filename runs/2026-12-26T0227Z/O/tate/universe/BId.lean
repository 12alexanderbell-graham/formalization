import Closure.UnivTateBInv

/-!
# O176 TateDivisorsSurface, reader B: pullback along the identity is the identity, at EVERY universe
(run 2026-12-26T0227Z)

Mathlib and reader B only. With `UnivTateBInv.pullH_comp` this makes reader B's `pullH` along an ISOMORPHISM of
schemes a bijection (piece 1 of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, "Status after run 0027Z").

* `bcId`, `eSid`: base change along `𝟙 X` is the identity, on `X.Etale` and on reader B's site;
* `pushId : push (𝟙 X) ≅ 𝟭`, `iota : pull (𝟙 X) ≅ 𝟭` (`Adjunction.leftAdjointUniq`);
* `gm_id`, `const_id`, `mu_id`: reader B's `gmMap (𝟙 X)`, `constMap (𝟙 X)`, `muMap (𝟙 X) N` are `iota`;
* `pullExt_id` (general, any abelian category): a pullback with coefficient maps along a functor isomorphic to the
  identity, with coefficient maps the isomorphism, is the identity;
* **`pullH_id`**, **`pullH_id_mu`**.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

universe w u

namespace UnivTateBId

noncomputable section

/-! ## General -/

section General

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]

/-- **A pullback along a functor isomorphic to the identity, with the isomorphism as coefficient maps, is the
identity.** -/
theorem pullExt_id (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (θ : F ≅ 𝟭 C)
    {X W : C} (c : X ⟶ F.obj X) (φ : F.obj W ⟶ W) (hc : c ≫ θ.hom.app X = 𝟙 X) (hφ : φ = θ.hom.app W) {n : ℕ}
    (y : Ext.{w} X W n) : ExtSandwich.pullExt F c φ y = y := by
  have h := ExtComp.mapExactFunctor_iso F (𝟭 C) θ y
  rw [Ext.id_mapExactFunctor] at h
  have h' : y.mapExactFunctor F = ExtSandwich.sw (θ.hom.app X) y (θ.inv.app W) := by
    conv_rhs => rw [h]
    rw [ExtSandwich.sw_sw, Iso.hom_inv_id_app, Iso.hom_inv_id_app, ExtSandwich.sw_id]
  simp only [ExtSandwich.pullExt]
  rw [h', ExtSandwich.sw_sw, hφ, hc, Iso.inv_hom_id_app]
  exact ExtSandwich.sw_id y

/-- Bookkeeping for `mu_id`, over any category (`mu Y N` is a `def` of a kernel: `rw` fails on it). -/
lemma mu_square {C : Type*} [Category* C] {A A' K E : C} (m : A ⟶ K) (t : A ⟶ K) (ι : K ⟶ E) (pι : A ⟶ A')
    (g : A' ⟶ E) (tG : A' ⟶ E) (h1 : m ≫ ι = pι ≫ g) (hg : g = tG) (hn : pι ≫ tG = t ≫ ι) :
    m ≫ ι = t ≫ ι := by
  rw [h1, hg, hn]

end General

variable (X : Scheme.{u})

/-- The first projection of a pullback along the identity, as an isomorphism. -/
def fstIso {Y : Scheme.{u}} (f : Y ⟶ X) : pullback f (𝟙 X) ≅ Y where
  hom := pullback.fst f (𝟙 X)
  inv := pullback.lift (𝟙 _) f (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.condition, Category.comp_id, Category.id_comp]
  inv_hom_id := pullback.lift_fst _ _ _

/-- Base change along the identity is the identity on `X.Etale`. -/
def bcId : ReaderTateB.baseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  NatIso.ofComponents (fun A => MorphismProperty.Over.isoMk (fstIso X A.hom)
      ((pullback.condition).trans (Category.comp_id _)))
    (fun {A B} g => by
      apply MorphismProperty.Over.Hom.ext
      change pullback.lift (pullback.fst A.hom (𝟙 X) ≫ g.left) (pullback.snd A.hom (𝟙 X)) _ ≫
        pullback.fst B.hom (𝟙 X) = pullback.fst A.hom (𝟙 X) ≫ g.left
      exact pullback.lift_fst _ _ _)

/-- Base change along the identity is the identity on reader B's site (objectwise `up` of `bcId`). -/
def eSid : ReaderTateB.siteMap (𝟙 X) ≅ 𝟭 (ReaderTateB.Et X) :=
  NatIso.ofComponents (fun V => (ReaderTateB.up X).mapIso ((bcId X).app ((ReaderTateB.down X).obj V)))
    (fun {V W} f => ((ReaderTateB.up X).map_comp _ _).symm.trans
      ((congrArg (ReaderTateB.up X).map ((bcId X).hom.naturality ((ReaderTateB.down X).map f))).trans
        ((ReaderTateB.up X).map_comp _ _)))

/-- Pushforward along the identity is the identity. -/
def pushId : ReaderTateB.push (𝟙 X) ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (eSid X) AddCommGrpCat.{u + 1} (ReaderTateB.J X)

/-- The identity adjunction, with right adjoint `push (𝟙 X)`. -/
def adjId : 𝟭 (ReaderTateB.Sh X) ⊣ ReaderTateB.push (𝟙 X) :=
  Adjunction.id.ofNatIsoRight (pushId X).symm

/-- **Reader B's pullback along the identity is the identity.** -/
def iota : ReaderTateB.pull (𝟙 X) ≅ 𝟭 _ :=
  (ReaderTateB.adj (𝟙 X)).leftAdjointUniq (adjId X)

lemma transpose_iota (W : ReaderTateB.Sh X) :
    (ReaderTateB.adj (𝟙 X)).homEquiv _ _ ((iota X).hom.app W) = (pushId X).inv.app W := by
  rw [iota, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change (adjId X).homEquiv _ _ (𝟙 W) = _
  rw [adjId, Adjunction.homEquiv_ofNatIsoRight_apply]
  exact Category.id_comp _

/-- `pushId⁻¹` on sections: restriction along `eSid`. -/
lemma pushId_inv_app (F : ReaderTateB.Sh X) (V : (ReaderTateB.Et X)ᵒᵖ) :
    ((pushId X).inv.app F).hom.app V = F.obj.map ((eSid X).hom.app V.unop).op := rfl

/-- On units: restricting along `eSid` is pulling back along `𝟙 X`. -/
lemma units_id (V : (ReaderTateB.Et X)ᵒᵖ) (y : (ReaderTateB.unitsPresheaf X).obj V) :
    (ReaderTateB.unitsPresheaf X).map ((eSid X).hom.app V.unop).op y =
      (ReaderTateB.unitsMap (𝟙 X)).app V y := by
  apply ULift.ext
  apply Additive.toMul.injective
  apply Units.ext
  have h : ((ReaderTateB.down X).map ((eSid X).hom.app V.unop)).left =
      pullback.fst ((ReaderTateB.down X).obj V.unop).hom (𝟙 X) := rfl
  have h2 := congrArg (fun m => m.appTop) h
  exact ConcreteCategory.congr_hom h2 _

/-- **`gmMap (𝟙 X)` is `iota`.** -/
theorem gm_id : ReaderTateB.gmMap (𝟙 X) = (iota X).hom.app (ReaderTateB.Gm X) := by
  apply ((ReaderTateB.adj (𝟙 X)).homEquiv _ _).injective
  refine Eq.trans ?_ (transpose_iota X _).symm
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ ((ReaderTateB.push (𝟙 X)).obj (ReaderTateB.Gm X)).property
  ext V y
  have e1 := UnivTateBFunctor.transpose_app (𝟙 X) V y
  have nat := ConcreteCategory.congr_hom
    ((toSheafify (ReaderTateB.J X) (ReaderTateB.unitsPresheaf X)).naturality ((eSid X).hom.app V.unop).op) y
  exact e1.trans ((congrArg _ (units_id X V y)).symm.trans nat)

/-- `rB (𝟙 X)` (the inverse of `constMap (𝟙 X)`) is `iota`. -/
theorem rB_id : UnivTateBConst.rB (𝟙 X) = (iota X).hom.app (ReaderTateB.ZZ X) := by
  apply ((ReaderTateB.adj (𝟙 X)).homEquiv _ _).injective
  refine Eq.trans ?_ (transpose_iota X _).symm
  apply ConstGen.toSheafify_const_hom_ext
  rintro ⟨V⟩
  refine (UnivTateBConst.rB_canonical (𝟙 X) V).trans ?_
  exact (ConstGen.generator_map (ReaderTateB.J X) UnivTateBConst.M ((eSid X).hom.app V).op).symm

/-- **`constMap (𝟙 X)` is `iota⁻¹`**, in the form `pullExt_id` needs. -/
theorem const_id : ReaderTateB.constMap (𝟙 X) ≫ (iota X).hom.app (ReaderTateB.ZZ X) = 𝟙 _ := by
  rw [← rB_id]
  exact UnivTateBConst.constMap_rB (𝟙 X)

/-- **`muMap (𝟙 X) N` is `iota`.** -/
theorem mu_id (N : ℕ) : ReaderTateB.muMap (𝟙 X) N = (iota X).hom.app (ReaderTateB.mu X N) := by
  refine (cancel_mono (kernel.ι (N • 𝟙 (ReaderTateB.Gm X)))).1 ?_
  exact mu_square _ _ _ _ _ _ (ReaderTateB.muMap_ι (𝟙 X) N) (gm_id X)
    ((iota X).hom.naturality (kernel.ι (N • 𝟙 (ReaderTateB.Gm X))))

/-- **Reader B's pullback along the identity is the identity** (𝔾_m coefficients). -/
theorem pullH_id (m : ℕ) (y : ReaderTateB.Hn X (ReaderTateB.Gm X) m) :
    ReaderTateB.pullH (𝟙 X) (ReaderTateB.gmMap (𝟙 X)) m y = y := by
  rw [UnivTateBInv.pullH_eq]
  exact pullExt_id (ReaderTateB.pull (𝟙 X)) (iota X) _ _ (const_id X) (gm_id X) y

/-- **Reader B's pullback along the identity is the identity** (`μ_N` coefficients). -/
theorem pullH_id_mu (N m : ℕ) (y : ReaderTateB.Hn X (ReaderTateB.mu X N) m) :
    ReaderTateB.pullH (𝟙 X) (ReaderTateB.muMap (𝟙 X) N) m y = y := by
  rw [UnivTateBInv.pullH_eq]
  exact pullExt_id (ReaderTateB.pull (𝟙 X)) (iota X) _ _ (const_id X) (mu_id X N) y

end

end UnivTateBId

#print axioms UnivTateBId.pullH_id
#print axioms UnivTateBId.pullH_id_mu
