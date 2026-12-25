import Readings.TateB
import Closure.UnivSubUlift
universe u
open CategoryTheory AlgebraicGeometry
/-- Non-vacuity at reader B's own site (run 2026-12-25T1027Z): `extEquivUl` applies to reader B's sheaves at
universe 0 (`ReaderTateB.Sh Y`, values in `AddCommGrpCat.{1}`), lifting them to `AddCommGrpCat.{u+1}`. -/
noncomputable def testB (Y : Scheme.{0}) (F G : ReaderTateB.Sh Y) (n : ℕ) :=
  UnivSubUlift.extEquivUl.{u + 1, 1} (ReaderTateB.J Y) F G n
set_option pp.universes true in
#check @testB
example (Y : Scheme.{0}) (F G : ReaderTateB.Sh Y) (n : ℕ) (x : ReaderTateB.Hn Y F n) : True :=
  let _y := testB.{u} Y F G n
  trivial
#print axioms testB
