import OAI.NumberTheory.Vojta.Main
import Closure.Lang

/-!
# Lang's geometric conjecture, every blind reading, from OpenAI's library (O167, family 383; run 2026-12-16T2027Z)

`Closure.Lang.closure_A/B/C` derive each reader's pinned claim from a `Setup`; the library proves one,
`OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup` (`OAI/NumberTheory/Vojta/Main.lean:20` at d8a83e95f).
Built and axiom-checked on CI only (the library's closure is too large for the session's container).
-/

namespace Closure.LangFinal
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta

theorem final_A : type_of% @Readings.LangPinned.pinned_A :=
  Closure.Lang.closure_A geometric_and_arithmetic_setup

theorem final_B : type_of% @Readings.LangPinned.pinned_B :=
  Closure.Lang.closure_B geometric_and_arithmetic_setup

theorem final_C : type_of% @Readings.LangPinned.pinned_C :=
  Closure.Lang.closure_C geometric_and_arithmetic_setup

/-- The log canonical bundle behind every `GeneralType` is genuine (not an `epsilon` junk value), from the library. -/
theorem generalType_genuine_final {k : Type} [Field k] [CharZero k] {X : AlgebraicGeometry.Scheme.{0}}
    (π : X ⟶ sp k) (D : Set X) (hg : GeneralType π D) :
    ∃ (V : AlgebraicGeometry.Scheme.{0}) (f : V ⟶ X), Resolution π D f ∧
      IsLogCanonicalBundle (f ≫ π) (vanishing (f ⁻¹' D)) (logK π D f) ∧
      IsLine (logK π D f) ∧ Big (f ≫ π) (logK π D f) :=
  Closure.Lang.generalType_genuine geometric_and_arithmetic_setup π D hg

end Closure.LangFinal
