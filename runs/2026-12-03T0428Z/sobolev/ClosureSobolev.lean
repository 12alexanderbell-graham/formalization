import Closure.LTSobolev1D
import Closure.LiebThirring

/-!
# Discharging `LTClosure.H1EssBounded`

The one-dimensional Sobolev embedding `LTSobolev1D.ae_bounded_of_weakDeriv` (`H¹(ℝ) ⊂ L^∞`, stated
in the frozen `H1`'s own test-function form) proves the named bridge `LTClosure.H1EssBounded`;
every closure theorem whose only missing hypothesis was that bridge becomes unconditional.
-/

open MeasureTheory

namespace LTClosureSobolev

theorem h1EssBounded : LTClosure.H1EssBounded := fun u =>
  LTSobolev1D.ae_bounded_of_weakDeriv u.val_memLp u.grad_memLp u.weak_derivative

theorem closure_B_equals_one_bound_state_uncond :
    type_of% @ReaderB.reading_equals_one_bound_state :=
  LTClosure.closure_B_equals_one_bound_state_of h1EssBounded

theorem closure_B_abstract_uncond : type_of% @ReaderB.reading_abstract :=
  LTClosure.closure_B_abstract_of h1EssBounded

theorem closure_C_form_well_defined_uncond : type_of% @ReaderC.reading_form_well_defined :=
  LTClosure.closure_C_form_well_defined_of h1EssBounded

/-- Audit: the frozen weak-eigenfunction form never meets Bochner junk (now unconditional). -/
theorem audit_form_integrable_uncond {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W) (a b : OAI.SharpLiebThirring.H1) :
    Integrable (fun x => (W x : ℂ) * star (a.val x) * b.val x) volume :=
  LTClosure.audit_form_integrable h1EssBounded hγ hW a b

end LTClosureSobolev

#print axioms LTClosureSobolev.h1EssBounded
#print axioms LTClosureSobolev.closure_B_equals_one_bound_state_uncond
#print axioms LTClosureSobolev.closure_B_abstract_uncond
#print axioms LTClosureSobolev.closure_C_form_well_defined_uncond
#print axioms LTClosureSobolev.audit_form_integrable_uncond
