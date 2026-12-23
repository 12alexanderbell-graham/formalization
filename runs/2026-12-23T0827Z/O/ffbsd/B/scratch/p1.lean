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
end ReaderFFBSDB
