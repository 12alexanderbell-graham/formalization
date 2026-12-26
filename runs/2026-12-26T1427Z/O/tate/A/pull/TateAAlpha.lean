import Closure.TateAGm

/-!
# The comparison `α : bFun g ⋙ pull h ⟶ bFun g'` for a morphism of reader A's site (run 2026-12-26T1427Z)

Piece (a6) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface, blind reader A), the natural
transformation `TateAPull.hhB_pull` needs. `TateAGm.bFun g` is the pushforward along the composite site functor
`Φ g : Et Y ⥤ Site k`, `V ↦ (V.left, V.left → Y → Spec k)`. For `γ : Xo g' ⟶ Xo g` (`h := γ.left : Y' ⟶ Y`,
`h ≫ g = g'`) the projections `V ×_Y Y' ⟶ V` form a natural transformation **`q : siteMap h ⋙ Φ g' ⟶ Φ g`**; Mathlib's
`sheafPushforwardContinuousNatTrans` turns it into **`beta : bFun g ⟶ bFun g' ⋙ push h`** (on sections the
restriction of `F` along `V ×_Y Y' ⟶ V`), and the counit of reader B's `pull h ⊣ push h` gives
**`alpha : bFun g ⋙ pull h ⟶ bFun g'`**, with **`alpha_app`**: its adjoint is `beta`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency false

namespace TateAAlpha

noncomputable section

variable {k : Type u} [Field k] {Y Y' : Scheme.{u}} {g : Y ⟶ ReaderTateA.SpecK k} {g' : Y' ⟶ ReaderTateA.SpecK k}

variable (g) in
/-- The site functor whose pushforward is `TateAGm.bFun g`. -/
abbrev Φ : ReaderTateB.Et (ReaderTateA.Xo g).left ⥤ ReaderTateA.Site k :=
  ReaderTateB.down (ReaderTateA.Xo g).left ⋙ Scheme.Etale.forget (ReaderTateA.Xo g).left ⋙
    (TateASlice.sliceEquiv g).inverse ⋙ Over.forget (ReaderTateA.Xo g)

variable (γ : ReaderTateA.Xo g' ⟶ ReaderTateA.Xo g)

/-- The projection `V ×_Y Y' ⟶ V`, as a morphism of reader A's site. -/
def qApp (V : ReaderTateB.Et (ReaderTateA.Xo g).left) :
    (ReaderTateB.siteMap γ.left ⋙ Φ g').obj V ⟶ (Φ g).obj V :=
  Over.homMk (pullback.fst ((ReaderTateB.down _).obj V).hom γ.left) (by
    have hγ : γ.left ≫ g = g' := Over.w γ
    change pullback.fst ((ReaderTateB.down _).obj V).hom γ.left ≫ ((ReaderTateB.down _).obj V).hom ≫ g =
      pullback.snd ((ReaderTateB.down _).obj V).hom γ.left ≫ g'
    rw [pullback.condition_assoc, hγ])

/-- **The projections `V ×_Y Y' ⟶ V`, natural in `V`.** -/
def q : ReaderTateB.siteMap γ.left ⋙ Φ g' ⟶ Φ g where
  app V := qApp γ V
  naturality V W f := by
    ext
    simp only [Functor.comp_map, Over.comp_left, qApp, Over.homMk_left, ReaderTateB.siteMap]
    change ((ReaderTateB.baseChange γ.left).map ((ReaderTateB.down _).map f)).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ ((ReaderTateB.down _).map f).left
    simp


variable (g) in
instance isContinuous_Φ : (Φ g).IsContinuous (ReaderTateB.J (ReaderTateA.Xo g).left) (ReaderTateA.J k) := by
  have := Functor.isContinuous_comp (TateASlice.sliceEquiv g).inverse (Over.forget (ReaderTateA.Xo g))
    (TateASlice.JX g) ((ReaderTateA.J k).over (ReaderTateA.Xo g)) (ReaderTateA.J k)
  have := Functor.isContinuous_comp (Scheme.Etale.forget (ReaderTateA.Xo g).left)
    ((TateASlice.sliceEquiv g).inverse ⋙ Over.forget (ReaderTateA.Xo g))
    (ReaderTateA.Xo g).left.smallEtaleTopology (TateASlice.JX g) (ReaderTateA.J k)
  exact Functor.isContinuous_comp (ReaderTateB.down (ReaderTateA.Xo g).left)
    (Scheme.Etale.forget (ReaderTateA.Xo g).left ⋙ (TateASlice.sliceEquiv g).inverse ⋙ Over.forget (ReaderTateA.Xo g))
    (ReaderTateB.J (ReaderTateA.Xo g).left) (ReaderTateA.Xo g).left.smallEtaleTopology (ReaderTateA.J k)

instance : (ReaderTateB.siteMap γ.left ⋙ Φ g').IsContinuous (ReaderTateB.J (ReaderTateA.Xo g).left)
    (ReaderTateA.J k) :=
  Functor.isContinuous_comp _ _ _ (ReaderTateB.J (ReaderTateA.Xo g').left) _

/-- **`beta : bFun g ⟶ bFun g' ⋙ push h`**: on sections, the restriction of `F` along `V ×_Y Y' ⟶ V`. -/
def beta : TateAGm.bFun g ⟶ TateAGm.bFun g' ⋙ ReaderTateB.push γ.left :=
  Functor.sheafPushforwardContinuousNatTrans (q γ) AddCommGrpCat.{u + 1} (ReaderTateB.J _) (ReaderTateA.J k)

/-- **`alpha : bFun g ⋙ pull h ⟶ bFun g'`**, the adjoint of `beta` along reader B's `pull h ⊣ push h`. -/
def alpha : TateAGm.bFun g ⋙ ReaderTateB.pull γ.left ⟶ TateAGm.bFun g' :=
  Functor.whiskerRight (beta γ) (ReaderTateB.pull γ.left) ≫
    Functor.whiskerLeft (TateAGm.bFun g') (ReaderTateB.adj γ.left).counit

lemma alpha_app (F : ReaderTateA.Ab k) :
    (alpha γ).app F = ((ReaderTateB.adj γ.left).homEquiv _ _).symm ((beta γ).app F) :=
  ((ReaderTateB.adj γ.left).homEquiv_counit _ _ _).symm

lemma homEquiv_alpha (F : ReaderTateA.Ab k) :
    (ReaderTateB.adj γ.left).homEquiv _ _ ((alpha γ).app F) = (beta γ).app F := by
  rw [alpha_app, Equiv.apply_symm_apply]

end

end TateAAlpha

#print axioms TateAAlpha.alpha_app
#print axioms TateAAlpha.homEquiv_alpha
