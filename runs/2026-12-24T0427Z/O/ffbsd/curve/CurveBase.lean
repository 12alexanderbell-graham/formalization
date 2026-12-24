import Readings.FFBSDB
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Completion
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension

/-!
# The curve link, part (a): reader B's `CurveData` is an OpenAI `Base`

Run 2026-12-24T0427Z, O176 FunctionFieldBSD, piece P4-i of `runs/2026-12-24T0227Z/O/ffbsd/ROUTE.md`.

Reader B pins a global function field by a curve that is smooth of relative dimension 1, PROPER and geometrically
integral over a finite field; OpenAI's `Base` asks for PROJECTIVE (a closed immersion into a trivial projective space
over `k`) and geometrically connected. Proper and projective agree for curves; the Lean route is OpenAI's own
`GoodCurve.quasiProjective` (smooth separated connected curve over a field is quasi-projective) plus: an immersion over
`k` whose composite to `k` is proper is a closed immersion.

* `isProjective_of_isProper_of_isQuasiProjective` (general tool, any morphism to any scheme): proper and
  quasi-projective (OpenAI's strong senses) gives projective.
* `geometricallyConnected_of_geometricallyIntegral` (general tool, Mathlib only).
* `base D : Base` with `base_K : (base D).K = D.K` (`rfl`), and `places D : (base D).V ≃ D.Place`, the identity on points.
-/

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace FFBSDCurve

open OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Proper and quasi-projective (strong senses) gives projective. -/
theorem isProjective_of_isProper_of_isQuasiProjective {X S : Scheme.{0}} (f : X ⟶ S) [IsProper f]
    [IsQuasiProjective f] : IsProjective f := by
  obtain ⟨ι, hι, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  refine ⟨ι, hι, g, ?_⟩
  have hfst : prod.lift f g ≫ prod.fst = f := prod.lift_fst f g
  have : IsProper (prod.lift f g ≫ (prod.fst : S ⨯ PSpace ι ⟶ S)) := by rw [hfst]; infer_instance
  have : IsProper (prod.lift f g) := IsProper.of_comp _ (prod.fst : S ⨯ PSpace ι ⟶ S)
  exact IsClosedImmersion.of_isPreimmersion _ (prod.lift f g).isClosedMap.isClosed_range

/-- Geometrically integral gives geometrically connected. -/
theorem geometricallyConnected_of_geometricallyIntegral {X Y : Scheme.{0}} (f : X ⟶ Y)
    [h : GeometricallyIntegral f] : GeometricallyConnected f := by
  have hg : geometrically IsIntegral f := by
    rw [← GeometricallyIntegral.eq_geometrically]; exact h
  rw [GeometricallyConnected.eq_geometrically]
  intro K _ y Z fst snd sq
  have : IsIntegral Z := hg y fst snd sq
  infer_instance

variable (D : ReaderFFBSDB.CurveData.{0})

instance : ConnectedSpace D.C := inferInstance

instance : IsProper D.str := D.proper

instance : SmoothOfRelativeDimension 1 D.str := D.smooth1

instance : GeometricallyIntegral D.str := D.geomInt

theorem str_isProjective : IsProjective D.str := by
  have : IsQuasiProjective D.str := OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.quasiProjective D.str
  exact isProjective_of_isProper_of_isQuasiProjective D.str

/-- **Reader B's curve as OpenAI's `Base`.** -/
def base : Base where
  k := D.k
  p := ringChar D.k
  char := ringChar.charP D.k
  X := D.C
  π := D.str
  projective := str_isProjective D
  smoothDim := D.smooth1
  geomConn := geometricallyConnected_of_geometricallyIntegral D.str

theorem base_K : (base D).K = D.K := rfl

theorem base_k : (base D).k = D.k := rfl

/-- Places: OpenAI's closed points are reader B's closed points. -/
def places : (base D).V ≃ D.Place where
  toFun v := ⟨v.x, v.closed⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- OpenAI's local ring at a place is reader B's `R x`. -/
theorem base_O (v : (base D).V) : v.O = D.R (places D v) := rfl

end FFBSDCurve
