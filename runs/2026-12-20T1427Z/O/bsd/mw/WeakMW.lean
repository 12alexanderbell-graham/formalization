import Mathlib
import Readings.BSDC
/-!
# O176, BSD: reader C's Mordell–Weil conjunct reduced to WEAK Mordell–Weil (run 2026-12-20T1427Z)

Run 2026-12-20T1227Z's named bridge `MordellWeilQuot` (`ClosureC.lean`) is Mordell's theorem for `E(ℚ)/E(ℚ)_tors`
on reader C's short models. Mathlib at OpenAI's pin (d13f23b) already has the height half of the proof
(Stoll, 2026): the naive height `Point.naiveHeight` with the approximate parallelogram law
(`WeierstrassCurve.Affine.approx_parallelogram_law`), the Northcott property for it over ℚ, and the descent theorem
`AddCommGroup.fg_of_descent'`. So `MordellWeilQuot` follows from weak Mordell–Weil alone: `2·E(ℚ)` has finite index
in `E(ℚ)` (`WeakMWC`). Weak Mordell–Weil itself (the Kummer map into a finite group of square classes of the cubic
algebra) is in neither Mathlib at the pin nor, as far as searched, OpenAI's build.
-/
namespace BSDClosureMW
open WeierstrassCurve

/-- Weak Mordell–Weil for reader C's models: `2·C(ℚ)` has finite index in `C(ℚ)`. -/
def WeakMWC : Prop :=
  ∀ (a b : ℤ) [(ReaderBSDC.wmodel a b).IsElliptic],
    (nsmulAddMonoidHom (α := ReaderBSDC.CQ (ReaderBSDC.wmodel a b)) 2).range.FiniteIndex

/-- Mordell–Weil from weak Mordell–Weil, for any elliptic curve over ℚ (Mathlib's descent theorem and heights). -/
theorem fg_of_weakMW (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (h2 : (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.FiniteIndex) : AddGroup.FG W.toAffine.Point := by
  obtain ⟨C, hC⟩ := Affine.approx_parallelogram_law (W := W.toAffine)
  exact AddCommGroup.fg_of_descent' (h := Affine.Point.naiveHeight) h2 (fun P => Height.logHeight_nonneg _) hC

/-- **`MordellWeilQuot` (run 1227Z's named bridge) from `WeakMWC`.** Same statement as `BSDClosure.MordellWeilQuot`. -/
theorem mordellWeilQuot_of_weakMW (hW : WeakMWC) :
    ∀ (a b : ℤ) [(ReaderBSDC.wmodel a b).IsElliptic],
      Module.Finite ℤ (ReaderBSDC.CQ (ReaderBSDC.wmodel a b) ⧸
        Submodule.torsion ℤ (ReaderBSDC.CQ (ReaderBSDC.wmodel a b))) := by
  intro a b _
  have hfg : AddGroup.FG (ReaderBSDC.CQ (ReaderBSDC.wmodel a b)) := fg_of_weakMW _ (hW a b)
  have : Module.Finite ℤ (ReaderBSDC.CQ (ReaderBSDC.wmodel a b)) := Module.Finite.iff_addGroup_fg.mpr hfg
  infer_instance

end BSDClosureMW
