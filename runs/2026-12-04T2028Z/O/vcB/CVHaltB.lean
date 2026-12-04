import Closure.VCBConvHaltDefs

/-!
# O155 reader B, `reading_vc_gap` converter: the potential decreases (the step lemmas)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

theorem rd_some (q : VQ) : ∃ k, spec.rd q = some k := by
  cases q <;> simp [spec]

theorem popS_nil (q : VQ) (S : Fin 15 → List Bool) (k : Fin 15) (hr : spec.rd q = some k) (hk : S k = []) :
    popS spec q S = (none, S) := by
  simp only [popS, hr, hk, List.head?_nil, List.tail_nil]
  congr 1; funext j; by_cases hj : j = k
  · subst hj; simp [hk]
  · simp [Function.update_of_ne hj]

theorem popS_cons (q : VQ) (S : Fin 15 → List Bool) (k : Fin 15) (hr : spec.rd q = some k) (b : Bool)
    (l : List Bool) (hk : S k = b :: l) : popS spec q S = (some b, Function.update S k l) := by
  simp [popS, hr, hk]

set_option maxHeartbeats 8000000 in
/-- `TT` never increases. -/
theorem TT_le (q : VQ) (S : Fin 15 → List Bool) (q' : VQ) (S' : Fin 15 → List Bool)
    (h : step spec (.run q S) = some (.run q' S')) : TT S' ≤ TT S := by
  rcases hδ : spec.δ q (popS spec q S).1 with _ | ⟨q2, pu⟩
  · simp [step, hδ] at h
  · simp only [step, hδ, Option.some.injEq, Cfg.run.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, hr⟩ := rd_some q
    rcases hk : S k with _ | ⟨b, l⟩
    · rw [popS_nil q S k hr hk] at hδ ⊢
      cases q <;> simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        simp [spec] at hδ <;> (try split at hδ) <;> (try split at hδ) <;> (try split at hδ) <;>
        (try obtain ⟨rfl, rfl⟩ := hδ) <;>
        simp [TT, ln, P, P2, P0] <;> omega
    · rw [popS_cons q S k hr b l hk] at hδ ⊢
      cases q <;> simp only [spec, Option.some.injEq] at hr <;> subst hr <;> (try cases b) <;>
        (try (rename_i j; fin_cases j)) <;>
        (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hk) <;> (try norm_num at hk) <;>
        simp [spec] at hδ <;> (try split at hδ) <;> (try split at hδ) <;> (try split at hδ) <;>
        (try obtain ⟨rfl, rfl⟩ := hδ) <;>
        simp [TT, ln, P, P2, P0, Function.update_apply, hk] <;> omega

/-- `Ψ` is monotone in `t`. -/
theorem Ψ_mono (q : VQ) (S : Fin 15 → List Bool) {t t' : ℕ} (h : t ≤ t') : Ψ t q S ≤ Ψ t' q S := by
  have h1 : RW S t ≤ RW S t' := by unfold RW; gcongr
  have h2 : CW S t ≤ CW S t' := by unfold CW; gcongr
  have h3 : IW S t ≤ IW S t' := by unfold IW; gcongr
  cases q <;> simp only [Ψ, H] <;> omega

end VCBConv
