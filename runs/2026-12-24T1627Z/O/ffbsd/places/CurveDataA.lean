import Readings.FFBSDA
import Readings.FFBSDB
import Closure.FFCurvePlaces
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Extension

/-!
# Reader A's places and completions on the function field of an OpenAI `Base` are reader B's (row O176)

Run 2026-12-24T1627Z, first piece of (vi) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`):
every OpenAI `Base` `B` is reader B's `CurveData` (**`curveData`**, with `(curveData B).K = B.K` by `rfl`, its
geometric integrality from OpenAI's `GeometricallyIntegral.of_smooth_connected`), and at a closed point `x`
reader A's place is `vval x` (**`placeA`**, every place is one: `FFCurveFin.placeEquiv`) and reader A's completion
`Place.Kv` is reader B's `Kv x` (**`complA`**, Mathlib's `adicCompletion.equiv`), compatibly with `B.K`
(**`complA_toKv`**). So on the field `B.K`, reader A's local fields are reader B's at every place; what remains for
reader A's claims on an arbitrary `K` is the transport along `modelK : B.K ≃+* K`.
-/

namespace FFBSDCurveA

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD FFCurveFin
open scoped WithZero

/-- **Every OpenAI `Base` is reader B's `CurveData`.** -/
noncomputable def curveData (B : Base) : ReaderFFBSDB.CurveData.{0} where
  k := B.k
  C := B.X
  integral := inferInstanceAs (IsIntegral B.X)
  str := B.π
  smooth1 := B.smoothDim
  proper := inferInstance
  geomInt := GeometricallyIntegral.of_smooth_connected B.π
  dvr x hx := (inferInstance : IsDiscreteValuationRing (⟨x, hx⟩ : B.V).O)

theorem curveData_K (B : Base) : (curveData B).K = B.K := rfl

/-- Reader B's places of `curveData B` are OpenAI's closed points. -/
def placesB (B : Base) : (curveData B).Place ≃ B.V where
  toFun x := ⟨x.1, x.2⟩
  invFun v := ⟨v.x, v.closed⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The valuation of a closed point is reader B's valuation there. -/
theorem vval_eq (B : Base) (x : (curveData B).Place) :
    vval B (placesB B x) = ((curveData B).hv x).valuation (curveData B).K := rfl

/-- **Reader A's place at a closed point `x`.** -/
noncomputable def placeA (B : Base) (x : (curveData B).Place) : ReaderFFBSDA.Place B.K :=
  placeEquiv B (placesB B x)

/-- Every reader-A place of `B.K` is `placeA` of exactly one reader-B place. -/
noncomputable def placeAEquiv (B : Base) : (curveData B).Place ≃ ReaderFFBSDA.Place B.K :=
  (placesB B).trans (placeEquiv B)

theorem placeAEquiv_apply (B : Base) (x : (curveData B).Place) : placeAEquiv B x = placeA B x := rfl

/-- **Reader A's completion at `placeA x` is reader B's `Kv x`.** -/
noncomputable def complA (B : Base) (x : (curveData B).Place) :
    (placeA B x).Kv ≃+* (curveData B).Kv x :=
  (IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv (curveData B).K ((curveData B).hv x)).symm

/-- `complA` is compatible with the maps from `B.K`. -/
theorem complA_toKv (B : Base) (x : (curveData B).Place) (a : B.K) :
    complA B x ((placeA B x).toKv a) = algebraMap (curveData B).K ((curveData B).Kv x) a := rfl

end FFBSDCurveA
