import Closure.VCBConvHaltB

/-!
# O155 reader B, `reading_vc_gap` converter: every step decreases `Ψ t` (for `t ≥ TT S`)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

set_option maxHeartbeats 20000000 in
theorem decΨ (q : VQ) (S : Fin 15 → List Bool) (q' : VQ) (S' : Fin 15 → List Bool) (t : ℕ)
    (hI : InvQ q S) (ht : TT S ≤ t) (h : step spec (.run q S) = some (.run q' S')) :
    Ψ t q' S' < Ψ t q S := by
  rcases hδ : spec.δ q (popS spec q S).1 with _ | ⟨q2, pu⟩
  · simp [step, hδ] at h
  · simp only [step, hδ, Option.some.injEq, Cfg.run.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, hr⟩ := rd_some q
    rcases hk : S k with _ | ⟨b, l⟩
    · rw [popS_nil q S k hr hk] at hδ ⊢
      rcases q with _|_|_|_|_|⟨cm, em⟩|⟨cd, ed⟩|⟨cc, ec, oc⟩|ee|er0|er|_|_|_|_|_|_|_|_|_|_|_|_|_|_|
          ⟨f1, p1, q1, d1⟩|⟨fi, pos, eq, fd, e⟩|fd|fd|fd|fd|_|_|j|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try cases cm) <;> (try cases er) <;> (try cases fi) <;> (try cases pos) <;> (try cases e) <;>
        (try fin_cases j) <;>
        (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hk) <;> (try norm_num at hk) <;>
        simp [spec, nxt, nextDr] at hδ <;>
        (try obtain ⟨rfl, rfl⟩ := hδ) <;>
        (try simp only [InvQ, Z, ln] at hI) <;> (try have hB := hI.1) <;>
        (try simp [TT, ln] at ht) <;>
        simp [Ψ, H, RW, CW, EW, SW, IW, TT, Sg, ln, P, P2, P0, hk, hI] <;>
        first | omega | nlinarith | nlinarith [Nat.zero_le ((t + 1) * (t + 1) * ((S 0).length + (S 1).length +
          (S 2).length + (S 6).length + (S 7).length + (S 11).length + (S 12).length))]
    · rw [popS_cons q S k hr b l hk] at hδ ⊢
      rcases q with _|_|_|_|_|⟨cm, em⟩|⟨cd, ed⟩|⟨cc, ec, oc⟩|ee|er0|er|_|_|_|_|_|_|_|_|_|_|_|_|_|_|
          ⟨f1, p1, q1, d1⟩|⟨fi, pos, eq, fd, e⟩|fd|fd|fd|fd|_|_|j|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try cases cm) <;> (try cases er) <;> (try cases fi) <;> (try cases pos) <;> (try cases e) <;>
        (try fin_cases j) <;>
        (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hk) <;> (try norm_num at hk) <;> cases b <;>
        simp [spec, nxt, nextDr] at hδ <;>
        (try obtain ⟨rfl, rfl⟩ := hδ) <;>
        (try simp only [InvQ, Z, ln] at hI) <;> (try have hB := hI.1) <;>
        (try simp [TT, ln, hk] at ht) <;>
        simp [Ψ, H, RW, CW, EW, SW, IW, TT, Sg, ln, P, P2, P0, hk, hI, Function.update_apply] <;>
        first | omega | nlinarith

end VCBConv
