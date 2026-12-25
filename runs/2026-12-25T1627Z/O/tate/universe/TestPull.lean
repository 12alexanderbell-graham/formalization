import Readings.TateB
import Closure.UnivPullLift

/-! Run 2026-12-25T1627Z (not a module; output `TestPull_out.txt`): reader B's own `siteMap`, topology, `push`, `pull`
and adjunction are the inputs of `UnivPullLift.pullLiftIso`, which then applies to reader B's `pull g` and
`pull (schemeLift.map g)`: `liftSh Z₀ ⋙ pull (L.map g) ≅ pull g ⋙ liftSh Y₀` for every morphism `g : Y₀ ⟶ Z₀` of
schemes in universe `v`, in particular in reader B's universe 0. -/

universe w v

open CategoryTheory AlgebraicGeometry FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

example (Y : Scheme.{v}) : ReaderTateB.J Y = SheafHTransport.JU Y := rfl
example {Y Z : Scheme.{v}} (g : Y ⟶ Z) : ReaderTateB.siteMap g = UnivBaseLift.siteMapU g := rfl
example {Y Z : Scheme.{v}} (g : Y ⟶ Z) : ReaderTateB.push g = UnivPullLift.pushS (ReaderTateB.siteMap g) := rfl

/-- **Reader B's pullback commutes with the universe lift**, every universe. -/
noncomputable def pullLiftB {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀) :
    UnivEtaleSheaf.liftSh.{w, v} Z₀ ⋙ ReaderTateB.pull (schemeLift.{w, v}.map g) ≅
      ReaderTateB.pull g ⋙ UnivEtaleSheaf.liftSh.{w, v} Y₀ :=
  UnivPullLift.pullLiftIso.{w, v} (ReaderTateB.siteMap g) (ReaderTateB.siteMap (schemeLift.{w, v}.map g))
    (UnivBaseLift.siteLift.{w, v} g) (ReaderTateB.adj g) (ReaderTateB.adj (schemeLift.{w, v}.map g))

/-- At reader B's universe 0, lifted to universe `w`. -/
noncomputable def pullLiftB0 {Y₀ Z₀ : Scheme.{0}} (g : Y₀ ⟶ Z₀) :
    UnivEtaleSheaf.liftSh.{w, 0} Z₀ ⋙ ReaderTateB.pull (schemeLift.{w, 0}.map g) ≅
      ReaderTateB.pull g ⋙ UnivEtaleSheaf.liftSh.{w, 0} Y₀ :=
  pullLiftB.{w, 0} g

#print axioms pullLiftB
#print axioms pullLiftB0
