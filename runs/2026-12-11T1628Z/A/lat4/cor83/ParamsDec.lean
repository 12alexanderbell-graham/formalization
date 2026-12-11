import Cor83.Defs
import PaperDefs.Common.Programs
import QL.Close.Short.FP
import QL.Close.Short.ToPoly
import QL.Data.Basic.Loop
import QL.Data.Basic.List
import QL.Data.Index.List
import QL.Data.Index.Strings
import QL.Data.Number.Nat
import QL.Data.Number.Int
import QL.Data.Number.Rat
import QL.Num.Bits.Basic

/-! # Writer D (run 2026-12-11T1628Z): reading a self-delimited prefix in polynomial time -/

namespace Cor83

namespace ParamsDec

open ReaderLat4A QL

/-- One step of the reader of a self-delimited prefix: state = (bits read, reversed; what is left; finished). -/
def step (x : List Bool × List Bool × Bool) : List Bool × List Bool × Bool :=
  bif x.2.2 then x else
  bif x.2.1.headD false then (x.2.1.tail.headD false :: x.1, x.2.1.drop 2, false)
  else (x.1, x.2.1.drop 2, true)

theorem selfDelim_cons (b : Bool) (l : List Bool) : selfDelim (b :: l) = true :: b :: selfDelim l := by
  simp [selfDelim]

theorem step_run (l rest acc : List Bool) :
    step^[l.length + 1] (acc, selfDelim l ++ rest, false) = (l.reverse ++ acc, rest, true) := by
  induction l generalizing acc with
  | nil => simp [selfDelim, step]
  | cons b l ih =>
    rw [Function.iterate_succ_apply, selfDelim_cons]
    have : step (acc, true :: b :: selfDelim l ++ rest, false) = (b :: acc, selfDelim l ++ rest, false) := by
      simp [step]
    simp only [List.cons_append] at this ⊢
    rw [this, List.length_cons, ih]
    simp

theorem step_done (a r : List Bool) : step (a, r, true) = (a, r, true) := rfl

/-- The reader, run for as many steps as the string is long. -/
def rd (s : List Bool) : List Bool × List Bool × Bool := step^[s.length] ([], s, false)

theorem rd_selfDelim (l rest : List Bool) : rd (selfDelim l ++ rest) = (l.reverse, rest, true) := by
  have hlen : (selfDelim l ++ rest).length = ((selfDelim l ++ rest).length - (l.length + 1)) + (l.length + 1) := by
    simp [selfDelim]
    omega
  unfold rd
  rw [hlen, Function.iterate_add_apply, step_run, List.append_nil]
  exact Function.iterate_fixed (step_done _ _) _

section
variable {Γ : Ctx}

theorem poly_step : Poly (Γ.ext (fun _ => List Bool × List Bool × Bool) fun _ _ => True) fun p => step p.2.1 := by
  unfold step
  poly

theorem poly_rd {s : Γ.ι → List Bool} (hs : Poly Γ s) : Poly Γ fun i => rd (s i) := by
  refine Poly.iterate_add (f := fun _ => step) hs.un_length ((QL.Poly.const ([] : List Bool)).mk (hs.mk (QL.Poly.const (false : Bool))))
    poly_step (PBd.const 4) fun _ x => ?_
  obtain ⟨a, r, d⟩ := x
  cases d
  · cases h : r.headD false
    · simp only [step, h, Bool.cond_false, leafCount_pair]
      have := leafCount_le_of_sublist (List.drop_sublist 2 r)
      have := leafCount_bool_le true
      omega
    · simp only [step, h, Bool.cond_false, Bool.cond_true, leafCount_pair, leafCount_cons]
      have := leafCount_le_of_sublist (List.drop_sublist 2 r)
      have := leafCount_bool_le (r.tail.headD false)
      omega
  · simp [step]

end

end ParamsDec

end Cor83
