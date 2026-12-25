import Readings.TateB
import Closure.UnivKummerLift

/-! Run 2026-12-25T1427Z (not a module; output `TestGm_out.txt`): the objects of `UnivGmLift` and `UnivKummerLift` are
reader B's own, by `rfl`, and the transports apply to reader B's universe-0 sheaves, landing in reader B's sheaves of
the lift `schemeLift.obj Y₀ : Scheme.{u}`. -/

universe u

open CategoryTheory AlgebraicGeometry

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

example (X : Scheme.{u}) : ReaderTateB.unitsPresheaf X = UnivGmLift.unitsPresheaf X := rfl
example (X : Scheme.{u}) : ReaderTateB.Gm X = UnivGmLift.Gm X := rfl
example (X : Scheme.{u}) (N : ℕ) : ReaderTateB.mu X N = UnivGmLift.mu X N := rfl
example (X : Scheme.{u}) (N : ℕ) : ReaderTateB.kummer X N = UnivKummerLift.kummer X N := rfl

/-- Reader B's `𝔾_m` of `Y₀ : Scheme.{0}` goes to reader B's `𝔾_m` of the lift. -/
noncomputable def gmB (Y₀ : Scheme.{0}) :
    (UnivEtaleSheaf.liftSh.{u, 0} Y₀).obj (ReaderTateB.Gm Y₀) ≅ ReaderTateB.Gm (FFUniv.schemeLift.{u, 0}.obj Y₀) :=
  UnivGmLift.liftGm.{u, 0} Y₀

/-- Reader B's `μ_N`. -/
noncomputable def muB (Y₀ : Scheme.{0}) (N : ℕ) :
    (UnivEtaleSheaf.liftSh.{u, 0} Y₀).obj (ReaderTateB.mu Y₀ N) ≅
      ReaderTateB.mu (FFUniv.schemeLift.{u, 0}.obj Y₀) N :=
  UnivGmLift.liftMu.{u, 0} Y₀ N

/-- The Kummer boundary at reader B's own short exact sequences. -/
theorem deltaB (Y₀ : Scheme.{0}) (N : ℕ) (hS : (ReaderTateB.kummer Y₀ N).ShortExact)
    (hS' : (ReaderTateB.kummer (FFUniv.schemeLift.{u, 0}.obj Y₀) N).ShortExact)
    (x : ReaderTateB.Hn Y₀ (ReaderTateB.Gm Y₀) 1) :
    (Abelian.Ext.mk₀ (UnivConstLift.liftZZ.{u, 0} Y₀).inv).comp
        ((UnivEtaleSheaf.extEquivLift.{u, 0} Y₀ _ _ 2 (x.comp hS.extClass rfl)).comp
          (Abelian.Ext.mk₀ (UnivGmLift.liftMu.{u, 0} Y₀ N).hom) (add_zero 2)) (zero_add 2) =
      ((Abelian.Ext.mk₀ (UnivConstLift.liftZZ.{u, 0} Y₀).inv).comp
        ((UnivEtaleSheaf.extEquivLift.{u, 0} Y₀ _ _ 1 x).comp (Abelian.Ext.mk₀ (UnivGmLift.liftGm.{u, 0} Y₀).hom)
          (add_zero 1)) (zero_add 1)).comp hS'.extClass rfl :=
  UnivKummerLift.liftDelta.{u, 0} Y₀ N hS hS' x

#print axioms gmB
#print axioms muB
#print axioms deltaB
