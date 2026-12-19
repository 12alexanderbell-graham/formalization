import Mathlib
import Closure.FinFreeRes
import Closure.FinThm

/-!
# O58 reader C, Theorem 1.1 (free-resolution projective dimension), closed from OpenAI's frozen statement
(run 2026-12-19T2027Z)

Reader C's `reading_O58_thm1` uses `pdFree` (free resolutions). The referee (`referee/REFEREE.md`) judged it weaker
than the source (pdFree ≥ pd). It follows from the frozen `OAI.LittleFinitistic.Main.exists_counterexample`:
`pdFree ≥ pdProj` and `pdFree < ⊤ ↔ pd < ∞` (`Closure.FinFreeRes`: free resolutions from projective ones by the
Eilenberg swindle), the frozen modules made complex vector spaces through `algebraMap ℂ A`, and the unboundedness
lemma of `Closure.FinThm` (run 2026-11-27T1628Z).
-/

open CategoryTheory

noncomputable section

namespace TargetO.FinCThm

open OAI.LittleFinitistic TargetO.FinPdBridge TargetO.FinFreeRes TargetO.Finitistic

theorem ge_of {A : Type} [Ring A] (N : Type) [AddCommGroup N] [Module A N] (j : ℕ)
    (hj : ¬ HasProjectiveDimensionLT (ModuleCat.of A N) j) : ((j : ℕ) : ℕ∞) ≤ ReaderC.pdFree A N := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hk] at hlt
  have hkj : k < j := by exact_mod_cast hlt
  have h1 : ReaderCPrime.pdProj A N ≤ k := (pdProj_le_pdFree N).trans hk.ge
  haveI := (pdProj_le_iff N k).1 h1
  exact hj (hasProjectiveDimensionLT_of_ge _ (k + 1) j (by omega))

/-- **Reader C's Theorem 1.1, closed from the frozen statement.** -/
theorem closure_C_thm (frozen : type_of% @Main.exists_counterexample) : type_of% @ReaderC.reading_O58_thm1 := by
  obtain ⟨A, _, _, hfd, _, hN⟩ := frozen
  refine ⟨A, inferInstance, inferInstance, hfd, fun m hm => ?_, ?_⟩
  · obtain ⟨N, hfin, hge, hlt⟩ := hN m (by omega)
    letI mC : Module ℂ N := Module.compHom N (algebraMap ℂ A)
    haveI tC : IsScalarTower ℂ A N := ⟨fun c a n => by
      show (c • a) • n = (algebraMap ℂ A c) • (a • n)
      rw [Algebra.smul_def, mul_smul]⟩
    have hpd : ∃ k : ℕ, HasProjectiveDimensionLE (ModuleCat.of A N) k := finite_pd N hlt
    have hnot : ¬ HasProjectiveDimensionLT (ModuleCat.of A N) (2 * m - 2) := not_lt_of_ge N _ hge
    refine ⟨N, inferInstance, inferInstance, mC, tC, Module.Finite.trans A N, ?_, (pdFree_lt_top_iff _).2 hpd⟩
    have h2 := ge_of N (2 * m - 2) hnot
    have e : ((2 * m - 2 : ℕ) : ℕ∞) + 2 = 2 * (m : ℕ∞) := by
      have : 2 * m - 2 + 2 = 2 * m := by omega
      exact_mod_cast this
    rw [← e]
    exact add_le_add h2 le_rfl
  · by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
    obtain ⟨N, hfin, hpd, hnot⟩ := unbounded hN n
    have hle : ReaderC.pdFree A N ≤ n := by
      rw [hn]
      unfold ReaderC.findim
      exact le_sSup ⟨N, inferInstance, inferInstance, hfin, (pdFree_lt_top_iff N).2 hpd, rfl⟩
    exact hnot ((pdProj_le_iff N n).1 ((pdProj_le_pdFree N).trans hle))

theorem reading_C_thm_closed : type_of% @ReaderC.reading_O58_thm1 :=
  closure_C_thm Main.exists_counterexample

end TargetO.FinCThm

#print axioms TargetO.FinCThm.closure_C_thm
