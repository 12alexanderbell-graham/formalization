import Readings.TateB
import Closure.UnivConstLift
universe u
open CategoryTheory AlgebraicGeometry
/-- Non-vacuity at reader B's own site (run 2026-12-25T1227Z): `extEquivLift` applies to reader B's sheaves at
universe 0 (`ReaderTateB.Sh Y₀`, `ReaderTateB.Hn` is `Ext` of `ReaderTateB.ZZ`) and lands in sheaves on reader B's site
of the lift `schemeLift.obj Y₀ : Scheme.{u}`, values in `AddCommGrpCat.{u+1}`: reader B's `Sh` at universe `u`. -/
noncomputable def testB (Y₀ : Scheme.{0}) (N : ℕ) (n : ℕ) :=
  UnivEtaleSheaf.extEquivLift.{u, 0} Y₀ (ReaderTateB.ZZ Y₀) (ReaderTateB.mu Y₀ N) n
set_option pp.universes true in
#check @testB
/-- The target category is reader B's `Sh` at universe `u`, by `rfl`. -/
example (Y₀ : Scheme.{0}) (F : ReaderTateB.Sh Y₀) :
    ((UnivEtaleSheaf.liftSh.{u, 0} Y₀).obj F : ReaderTateB.Sh (FFUniv.schemeLift.{u, 0}.obj Y₀)) =
      (UnivEtaleSheaf.liftSh.{u, 0} Y₀).obj F := rfl
example (Y₀ : Scheme.{0}) (N n : ℕ) (x : ReaderTateB.Hn Y₀ (ReaderTateB.mu Y₀ N) n) : True :=
  let _y := testB.{u} Y₀ N n x
  trivial
#print axioms testB
/-- Reader B's `ZZ` is `UnivConstLift.ZZ`, by `rfl` (so `UnivConstLift.liftZZ` is about reader B's own sheaf). -/
example (X : Scheme.{u}) : ReaderTateB.ZZ X = UnivConstLift.ZZ X := rfl
#print axioms UnivConstLift.liftZZ
