
section Neron
variable (D : CurveData.{u}) (A : AbelianVariety D.K)

/-- The generic point `Spec K → C`. -/
noncomputable def genMor : Spec (CommRingCat.of D.K) ⟶ D.C :=
  D.C.fromSpecStalk (genericPoint D.C)

noncomputable instance pullbackGrpObj {S C' : Scheme.{u}} (g : S ⟶ C') (X : Over C') [GrpObj X] :
    GrpObj ((Over.pullback g).obj X) := Functor.grpObjObj

/-- Néron model of `A` over `C`. -/
structure NeronModel where
  X : Over D.C
  [grp : GrpObj X]
  smooth : Smooth X.hom
  separated : IsSeparated X.hom
  lft : LocallyOfFiniteType X.hom
  qc : QuasiCompact X.hom
  genIso : (Over.pullback (genMor D)).obj X ≅ A.X
  [genIso_hom : IsMonHom genIso.hom]
  neron : ∀ (Y : Over D.C) [Smooth Y.hom] (φ : (Over.pullback (genMor D)).obj Y ⟶ A.X),
    ∃! ψ : Y ⟶ X, (Over.pullback (genMor D)).map ψ ≫ genIso.hom = φ

attribute [instance] NeronModel.grp NeronModel.genIso_hom

end Neron
