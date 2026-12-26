import Closure.TateAAlpha

/-!
# Reader B's sheafified units under `gmIso⁻¹` are reader A's, on sections (run 2026-12-26T1427Z)

Piece (a6) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface, blind reader A), first step
toward `TateAPullB.GmEq`: `TateAGm.gmIso` is built from four of Mathlib's pushforward/sheafification compatibilities,
whose sections were not visible. **`toSheafify_gmIso_inv`**: `toSheafify (units_Y) ≫ gmIso⁻¹ =
whiskerLeft (Φ g).op (toSheafify GmPre)`, i.e. on sections `gmIso⁻¹` sends the class of a unit `s ∈ Γ(V, 𝒪_V)ˣ` to
the class of `s` in reader A's sheafified units at `Φ g V = (V, V → Y → Spec k)`. With it, `GmEq` (the comparison
`alpha γ` at `𝔾_m` is reader B's `gmMap`) becomes a statement about presheaves of units (sheafification adjunction).
Tool: **`compat_inv`** (one step: `toSheafify ≫ (TateAGm.compat G J K P).inv = whiskerLeft G.op (toSheafify P)`,
Mathlib's `toSheafify_pullbackSheafificationCompatibility`).
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency false

namespace TateAGmSec

noncomputable section

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ ReaderTateA.SpecK k)

/-- One step: the inverse of `TateAGm.compat` after `toSheafify` is `whiskerLeft` of `toSheafify`. -/
lemma compat_inv {C D : Type*} [Category C] [Category D] (G : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [G.IsContinuous J K] [G.IsCocontinuous J K]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [HasWeakSheafify K AddCommGrpCat.{u + 1}]
    [∀ F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}, G.op.HasPointwiseRightKanExtension F] (P : Dᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    toSheafify J (G.op ⋙ P) ≫ (TateAGm.compat G J K P).inv.hom = Functor.whiskerLeft G.op (toSheafify K P) :=
  G.toSheafify_pullbackSheafificationCompatibility AddCommGrpCat.{u + 1} J K P

/-- **The units of reader B's site, sheafified, go to reader A's sheafified units under `gmIso⁻¹`.** -/
lemma toSheafify_gmIso_inv :
    toSheafify (ReaderTateB.J (ReaderTateA.Xo g).left) (ReaderTateB.unitsPresheaf (ReaderTateA.Xo g).left) ≫
        (TateAGm.gmIso g).inv.hom =
      Functor.whiskerLeft (TateAAlpha.Φ g).op (toSheafify (ReaderTateA.J k) (ReaderTateA.GmPre k)) := by
  let Q1 := (Over.forget (ReaderTateA.Xo g)).op ⋙ ReaderTateA.GmPre k
  let Q2 := (TateASlice.sliceEquiv g).inverse.op ⋙ Q1
  let Q3 := (Scheme.Etale.forget (ReaderTateA.Xo g).left).op ⋙ Q2
  have e1 : toSheafify _ Q1 ≫ (TateAGm.step1 g).inv.hom =
      Functor.whiskerLeft (Over.forget (ReaderTateA.Xo g)).op (toSheafify (ReaderTateA.J k) (ReaderTateA.GmPre k)) :=
    compat_inv _ _ _ _
  have e2 : toSheafify _ Q2 ≫ (TateAGm.step2 g Q1).inv.hom =
      Functor.whiskerLeft (TateASlice.sliceEquiv g).inverse.op (toSheafify _ Q1) :=
    compat_inv _ _ _ _
  have e3 : toSheafify _ Q3 ≫ (TateAGm.step3 g Q2).inv.hom =
      Functor.whiskerLeft (Scheme.Etale.forget (ReaderTateA.Xo g).left).op (toSheafify _ Q2) :=
    compat_inv _ _ _ _
  have e4 : toSheafify _ ((ReaderTateB.down (ReaderTateA.Xo g).left).op ⋙ Q3) ≫ (TateAGm.step4 g Q3).inv.hom =
      Functor.whiskerLeft (ReaderTateB.down (ReaderTateA.Xo g).left).op (toSheafify _ Q3) :=
    compat_inv _ _ _ _
  simp only [TateAGm.gmIso, Iso.trans_inv, Functor.mapIso_inv, TateAGm.preIso, Iso.refl_inv,
    ObjectProperty.FullSubcategory.comp_hom]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  simp only [Category.assoc]
  erw [reassoc_of% e4]
  erw [← Functor.whiskerLeft_comp_assoc (ReaderTateB.down (ReaderTateA.Xo g).left).op (toSheafify _ Q3)
    (TateAGm.step3 g Q2).inv.hom, e3]
  erw [← Functor.whiskerLeft_comp_assoc (ReaderTateB.down (ReaderTateA.Xo g).left).op
    (Functor.whiskerLeft (Scheme.Etale.forget (ReaderTateA.Xo g).left).op (toSheafify _ Q2))
    (Functor.whiskerLeft (Scheme.Etale.forget (ReaderTateA.Xo g).left).op (TateAGm.step2 g Q1).inv.hom),
    ← Functor.whiskerLeft_comp (Scheme.Etale.forget (ReaderTateA.Xo g).left).op (toSheafify _ Q2)
    (TateAGm.step2 g Q1).inv.hom, e2]
  erw [← Functor.whiskerLeft_comp (ReaderTateB.down (ReaderTateA.Xo g).left).op,
    ← Functor.whiskerLeft_comp (Scheme.Etale.forget (ReaderTateA.Xo g).left).op,
    ← Functor.whiskerLeft_comp (TateASlice.sliceEquiv g).inverse.op (toSheafify _ Q1) (TateAGm.step1 g).inv.hom, e1]
  rfl

end

end TateAGmSec

#print axioms TateAGmSec.compat_inv
#print axioms TateAGmSec.toSheafify_gmIso_inv
