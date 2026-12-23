import Mathlib

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

universe u

namespace ReaderFFBSDB


structure CurveData where
  k : Type u
  [field : Field k]
  [finite : Finite k]
  C : Scheme.{u}
  [integral : IsIntegral C]
  str : C ⟶ Spec (CommRingCat.of k)
  smooth1 : SmoothOfRelativeDimension 1 str
  proper : IsProper str
  geomInt : GeometricallyIntegral str
  dvr : ∀ x : C, IsClosed ({x} : Set C) → IsDiscreteValuationRing (C.presheaf.stalk x)

attribute [instance] CurveData.field CurveData.finite CurveData.integral

namespace CurveData
variable (D : CurveData.{u})

abbrev K : Type u := ↥D.C.functionField

abbrev Place : Type u := {x : D.C // IsClosed ({x} : Set D.C)}

instance (x : D.Place) : IsDiscreteValuationRing (D.C.presheaf.stalk x.1) := D.dvr x.1 x.2

abbrev R (x : D.Place) : Type u := ↥(D.C.presheaf.stalk x.1)

noncomputable def hv (x : D.Place) : IsDedekindDomain.HeightOneSpectrum (D.R x) :=
  IsDiscreteValuationRing.maximalIdeal (D.R x)

abbrev Kv (x : D.Place) : Type u := (D.hv x).adicCompletion D.K

noncomputable abbrev qv (x : D.Place) : ℕ := Nat.card (IsLocalRing.ResidueField (D.R x))

noncomputable abbrev q : ℕ := Nat.card D.k

end CurveData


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
