import Mathlib

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

universe u

namespace ReaderFFBSDB

structure AbelianVariety (K : Type u) [Field K] where
  X : Over (Spec (CommRingCat.of K))
  [grp : GrpObj X]
  proper : IsProper X.hom
  geomInt : GeometricallyIntegral X.hom

attribute [instance] AbelianVariety.grp

section Points
variable {K : Type u} [Field K]

noncomputable abbrev specOver (K : Type u) [Field K] (L : Type u) [CommRing L] [Algebra K L] :
    Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

theorem AbelianVariety.isComm (A : AbelianVariety K) : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.geomInt
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

instance (A : AbelianVariety K) : IsCommMonObj A.X := A.isComm

/-- `A(L)` as an additive commutative group. -/
abbrev AP (A : AbelianVariety K) (L : Type u) [CommRing L] [Algebra K L] : Type u :=
  Additive (specOver K L ⟶ A.X)

variable {L L' : Type u} [CommRing L] [CommRing L'] [Algebra K L] [Algebra K L']

noncomputable def specMap (σ : L →ₐ[K] L') : specOver K L' ⟶ specOver K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    simp only [Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext x
    simp)

noncomputable def ptMap (A : AbelianVariety K) (σ : L →ₐ[K] L') : AP A L →+ AP A L' where
  toFun P := Additive.ofMul (specMap σ ≫ P.toMul)
  map_zero' := by
    show Additive.ofMul (specMap σ ≫ (1 : specOver K L ⟶ A.X)) = 0
    rw [MonObj.comp_one]; rfl
  map_add' P Q := by
    show Additive.ofMul (specMap σ ≫ (P.toMul * Q.toMul)) = _
    rw [MonObj.comp_mul]; rfl

end Points
end ReaderFFBSDB
