import Closure.FFCurveNormGen
import Closure.FFCurveSmoothIC
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Base

/-!
# The normalization of an OpenAI base curve in a finite separable extension of its function field is finite (general tool)

Run 2026-12-24T1227Z, piece (ii) of `../CURVE_ROUTE.md` for any OpenAI `Base` (ℙ¹ over a finite field is one, as
OpenAI's `Line.B` builds it over `ZMod p`): `isFinite_base`. Every nonempty affine open of `B.X` has noetherian
(`IsLocallyNoetherian`) and integrally closed (`FFCurveFin.affine_ic_of_smooth`, `B.π` smooth) sections, so
`FFCurveFin.isFinite_genMap` applies.
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD

theorem isFinite_base (B : Base) {K : Type} [Field K] (φ : B.X.functionField ⟶ CommRingCat.of K)
    [Algebra B.X.functionField K] (hφ : algebraMap B.X.functionField K = φ.hom)
    [FiniteDimensional B.X.functionField K] [Algebra.IsSeparable B.X.functionField K] :
    IsFinite (genMap φ).fromNormalization := by
  have : QuasiCompact (genMap φ) := inferInstance
  have : QuasiSeparated (genMap φ) := inferInstance
  refine isFinite_genMap φ (fun U hU hne => ?_) hφ
  have : Nonempty U := hne.to_subtype
  exact ⟨IsLocallyNoetherian.component_noetherian ⟨U, hU⟩, affine_ic_of_smooth B.π U hU⟩

end FFCurveFin
