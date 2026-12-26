import Closure.UnivTlEquiv
import Closure.UnivTateBIsoH
import Closure.UnivXbarLift

universe u
open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv Abelian

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

section V
variable (Y₀ : Scheme.{0}) {Y : Scheme.{u}} (e : Y ≅ schemeLift.{u, 0}.obj Y₀) (ℓ : ℕ) [Fact ℓ.Prime]
def t2var : ReaderTateB.Tl Y₀ ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl Y ℓ :=
  (UnivTlLift.tlEquiv.{u, 0} Y₀ ℓ).trans (UnivTateBIsoH.tlIso e ℓ)
end V

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done t2var"

variable {k₀ : Type} [Field k₀] {k : Type u} [Field k] (c : k₀ ≃+* k)
  {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (eX : schemeLift.{u, 0}.obj X₀ ≅ X)
  (h : schemeLift.{u, 0}.map f₀ = eX.hom ≫ f ≫ (specLiftIso.{u, 0} c).hom)
  (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
  (ℓ : ℕ) [Fact ℓ.Prime]

def psiI : ReaderTateB.Tl (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ :=
  t2var (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) (UnivXbarLift.xbarIso c f₀ f eX h K) ℓ

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done psiI"

set_option debug.skipKernelTC true in
def psiS : ReaderTateB.Tl (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ :=
  (UnivTlLift.tlEquiv.{u, 0} (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ).trans
    (UnivTateBIsoH.tlIso (UnivXbarLift.xbarIso c f₀ f eX h K) ℓ)

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done psiS"
