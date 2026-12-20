import Mathlib
import Closure.BSDClosureB
import OAI.NumberTheory.BSD.RADCOM
/-!
# O176, BSD: readers' claims closed outright from OpenAI's proved library theorem `RADCOM.main`
(run 2026-12-20T1227Z)

`OAI.NumberTheory.BSD.RADCOM.main : OAI.NumberTheory.BSD.MainStatement` is the library theorem from which OpenAI's
`WeierstrassCurve.Affine.Rat.weakBSD` (the frozen BSD statement) is derived; its axioms are checked by the O-bsd
replay (the walk from `weakBSD` passes through it). Each theorem below is a reader's claim exactly, with no
hypothesis.
-/
namespace BSDClosure

/-- Reader A, `reading_bsd_minimal_model` (every integral model). -/
theorem closure_A_minimal_model_main : type_of% @ReaderBSDA.reading_bsd_minimal_model :=
  closure_A_minimal_model OAI.NumberTheory.BSD.RADCOM.main

/-- Reader A, `reading_bsd_rank` (short model). -/
theorem closure_A_rank_main : type_of% @ReaderBSDA.reading_bsd_rank :=
  closure_A_rank OAI.NumberTheory.BSD.RADCOM.main

/-- Reader B, `reading_bsd_rank`. -/
theorem closure_B_rank_main : type_of% @ReaderBSDB.reading_bsd_rank :=
  closure_B_rank OAI.NumberTheory.BSD.RADCOM.main

end BSDClosure
