import Mathlib
import Closure.FinPdBridge
import Closure.FinCor

/-!
# O58 reader C' (corrected reading), Corollary 1.2, closed from OpenAI's frozen statement (run 2026-12-19T2027Z)

Reader C's `reading_O58_cor2` measures projective dimension by FREE resolutions (`pdFree`); the fresh referee
(`runs/2026-12-19T2027Z/O/finitistic/referee/REFEREE.md`) judged it a defect that claims more than the source
("findim Λᵐᵒᵖ = 0" would force finite-pd modules to be free, not projective) and the corrected reading C'
(`Closure.FinCPrime`: C's text with projective resolutions, nothing else changed) faithful. C' is closed here from
the frozen `OAI.LittleFinitistic.extreme_left_right_asymmetry` through `TargetO.FinPdBridge` (`pdProj` ↔ Mathlib's
Ext-based projective dimension) and the dimension lemmas of `Closure.FinCor` (run 2026-11-27T1628Z).
-/

open CategoryTheory

noncomputable section

namespace TargetO.FinCPrimeCor

open OAI.LittleFinitistic ReaderCPrime TargetO.FinPdBridge TargetO.FinitisticCor

variable {R : Type} [Ring R]

theorem findim_top (h : littleFinitisticDimension R = ⊤) : ReaderCPrime.findim R = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  obtain ⟨N, hfin, hpd, hn⟩ := little_top h m
  have hle : pdProj R N ≤ m := by
    rw [hm]
    unfold ReaderCPrime.findim
    exact le_sSup ⟨N, inferInstance, inferInstance, hfin, (pdProj_lt_top_iff N).2 hpd, rfl⟩
  exact hn ((pdProj_le_iff N m).1 hle)

theorem Findim_top (h : bigFinitisticDimension R = ⊤) : ReaderCPrime.Findim R = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  obtain ⟨N, hpd, hn⟩ := big_top h m
  have hle : pdProj R N ≤ m := by
    rw [hm]
    unfold ReaderCPrime.Findim
    exact le_sSup ⟨N, inferInstance, inferInstance, (pdProj_lt_top_iff N).2 hpd, rfl⟩
  exact hn ((pdProj_le_iff N m).1 hle)

theorem findim_zero (h : littleFinitisticDimension R = 0) : ReaderCPrime.findim R = 0 := by
  unfold ReaderCPrime.findim
  refine le_antisymm (sSup_le ?_) zero_le
  rintro x ⟨N, _, _, hfin, hlt, rfl⟩
  have h0 := little_zero_le h (ModuleCat.of R N) hfin ((pdProj_lt_top_iff N).1 hlt)
  exact_mod_cast (pdProj_le_iff N 0).2 h0

theorem Findim_zero (h : bigFinitisticDimension R = 0) : ReaderCPrime.Findim R = 0 := by
  unfold ReaderCPrime.Findim
  refine le_antisymm (sSup_le ?_) zero_le
  rintro x ⟨N, _, _, hlt, rfl⟩
  have h0 := big_zero_le h (ModuleCat.of R N) ((pdProj_lt_top_iff N).1 hlt)
  exact_mod_cast (pdProj_le_iff N 0).2 h0

/-- **Reader C' (corrected reading) of Corollary 1.2, closed from the frozen statement.** -/
theorem closure_CPrime_cor (frozen : type_of% @extreme_left_right_asymmetry) :
    type_of% @ReaderCPrime.reading_O58_cor2 := by
  obtain ⟨L, _, _, hfd, h1, h2, h3, h4, _⟩ := frozen
  exact ⟨L, inferInstance, inferInstance, hfd, findim_top h1, Findim_top h2, findim_zero h3,
    Findim_zero h4⟩

theorem reading_CPrime_cor_closed : type_of% @ReaderCPrime.reading_O58_cor2 :=
  closure_CPrime_cor extreme_left_right_asymmetry

end TargetO.FinCPrimeCor

#print axioms TargetO.FinCPrimeCor.closure_CPrime_cor
