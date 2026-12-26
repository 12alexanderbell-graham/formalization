import Closure.UnivTlEquiv
import Closure.UnivTateBIsoH

universe u
open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv Abelian

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

variable (Y₀ : Scheme.{0}) {Y : Scheme.{u}} (e : Y ≅ schemeLift.{u, 0}.obj Y₀) (ℓ : ℕ) [Fact ℓ.Prime]

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs false
#check (UnivTlLift.tlEquiv.{u, 0} Y₀ ℓ)
#check (UnivTateBIsoH.tlIso e ℓ)
