import Mathlib
/-! O31 reader C (run 2026-12-17T0427Z): its `reading_sepquot_thm11_ii` states CH as `Cardinal.continuum = Cardinal.aleph 1`
with no universe, so `#fun_keys` reports UNIVSPLIT (CH at its own universe `u_1`). Harmless: CH says the same at every
universe. Local check at the OpenAI pin (Mathlib d13f23b): standard axioms. -/

universe u
theorem ch_univ : (Cardinal.continuum.{u} = Cardinal.aleph.{u} 1) ↔ (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) := by
  rw [← Cardinal.lift_inj.{0, u}]
  simp [Cardinal.lift_continuum, Cardinal.lift_aleph]
#print axioms ch_univ
