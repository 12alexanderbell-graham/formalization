import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Line

/-!
# ℙ¹ over any finite field as an OpenAI `Base` (general tool)

Run 2026-12-24T1227Z, for the curve model of `../CURVE_ROUTE.md`: OpenAI's `Line.B p` is ℙ¹ over `ZMod p`; `baseP1 k`
is the same over any finite field `k` (the proofs of OpenAI's `Line.dim_one` and `Line.geom` do not use `ZMod p`).
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD

variable (k : Type) [Field k] [Finite k]

theorem p1_dim_one : SmoothOfRelativeDimension 1 (ProjectiveLine.π (Sp k)) :=
  Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
    ⟨inferInstance, fun _ => ProjectiveLine.rdim_π _⟩

theorem p1_geom : GeometricallyConnected (ProjectiveLine.π (Sp k)) := by
  have : GeometricallyIrreducible (ProjectiveLine.π (Sp k)) := by
    unfold ProjectiveLine.π; infer_instance
  constructor
  intro K _ y Z f g h
  have : IrreducibleSpace Z := this.geometrically_irreducibleSpace y f g h
  exact (inferInstance : ConnectedSpace Z)

/-- **ℙ¹ over a finite field `k`, as OpenAI's `Base`.** -/
noncomputable abbrev baseP1 : Base where
  k := k
  p := ringChar k
  char := ringChar.charP k
  X := ProjectiveLine (Sp k)
  π := ProjectiveLine.π (Sp k)
  smoothDim := p1_dim_one k
  geomConn := p1_geom k

end FFCurveFin
