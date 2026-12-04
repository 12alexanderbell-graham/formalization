import Closure.VCBConvHaltB

/-!
# O155 reader B, `reading_vc_gap` converter: the invariants are preserved by every step
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

set_option maxHeartbeats 20000000 in
theorem inv_step (c c' : Cfg (Fin 15) VQ) (hc : Inv c) (hs : step spec c = some c') : Inv c' := by
  rcases c with ⟨q, S⟩ | S
  · rcases hδ : spec.δ q (popS spec q S).1 with _ | ⟨q2, pu⟩
    · simp only [step, hδ, Option.some.injEq] at hs; subst hs; trivial
    · simp only [step, hδ, Option.some.injEq] at hs; subst hs
      obtain ⟨k, hr⟩ := rd_some q
      change InvQ q S at hc
      change InvQ q2 _
      rcases hk : S k with _ | ⟨b, l⟩
      · rw [popS_nil q S k hr hk] at hδ ⊢
        rcases q with _|_|_|_|_|⟨cm, em⟩|⟨cd, ed⟩|⟨cc, ec, oc⟩|ee|er0|er|_|_|_|_|_|_|_|_|_|_|_|_|_|_|
            ⟨f1, p1, q1, d1⟩|⟨fi, pos, eq, fd, e⟩|fd|fd|fd|fd|_|_|j|_ <;>
          simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
          (try cases cm) <;> (try cases er) <;> (try cases fi) <;> (try cases pos) <;> (try cases e) <;>
          (try fin_cases j) <;>
          simp [spec, nxt, nextDr] at hδ <;> (try split at hδ) <;>
          (try obtain ⟨rfl, rfl⟩ := hδ) <;>
          (try simp only [InvQ, Z, ln] at hc) <;> (try simp only [InvQ, Z, ln]) <;>
          (try simp_all [P, P2, P0, Function.update_apply]) <;> (try omega)
      · rw [popS_cons q S k hr b l hk] at hδ ⊢
        rcases q with _|_|_|_|_|⟨cm, em⟩|⟨cd, ed⟩|⟨cc, ec, oc⟩|ee|er0|er|_|_|_|_|_|_|_|_|_|_|_|_|_|_|
            ⟨f1, p1, q1, d1⟩|⟨fi, pos, eq, fd, e⟩|fd|fd|fd|fd|_|_|j|_ <;>
          simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
          (try cases cm) <;> (try cases er) <;> (try cases fi) <;> (try cases pos) <;> (try cases e) <;>
          (try fin_cases j) <;> cases b <;>
          (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hk) <;> (try norm_num at hk) <;>
          simp [spec, nxt, nextDr] at hδ <;> (try split at hδ) <;>
          (try obtain ⟨rfl, rfl⟩ := hδ) <;>
          (try simp only [InvQ, Z, ln] at hc) <;> (try simp only [InvQ, Z, ln]) <;>
          (try simp_all [P, P2, P0, Function.update_apply]) <;> (try omega)
  · simp [step] at hs

/-! ## The drain leaves only the output -/

def InvDQ (q : VQ) (S : Fin 15 → List Bool) : Prop :=
  match q with
  | .dr j => ∀ k : Fin 15, k.val < j.val → S k = []
  | .fl => ∀ k : Fin 15, k.val < 13 → S k = []
  | _ => True

def InvD : Cfg (Fin 15) VQ → Prop
  | .run q S => InvDQ q S
  | .done S => ∀ k : Fin 15, k ≠ 14 → S k = []

set_option maxHeartbeats 20000000 in
theorem invD_step (c c' : Cfg (Fin 15) VQ) (hc : InvD c) (hs : step spec c = some c') : InvD c' := by
  rcases c with ⟨q, S⟩ | S
  · change InvDQ q S at hc
    obtain ⟨k, hr⟩ := rd_some q
    rcases hk : S k with _ | ⟨b, l⟩
    · have hp := popS_nil q S k hr hk
      simp only [step, hp] at hs
      rcases q with _|_|_|_|_|⟨cm, em⟩|⟨cd, ed⟩|⟨cc, ec, oc⟩|ee|er0|er|_|_|_|_|_|_|_|_|_|_|_|_|_|_|
          ⟨f1, p1, q1, d1⟩|⟨fi, pos, eq, fd, e⟩|fd|fd|fd|fd|_|_|j|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try cases cm) <;> (try cases er) <;> (try cases fi) <;> (try cases pos) <;> (try cases e) <;>
        (try fin_cases j) <;>
        (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hk) <;> (try norm_num at hk) <;>
        simp [spec, nxt, nextDr] at hs <;> (try subst hs) <;> simp [InvD, InvDQ] at hc ⊢ <;>
        (try (intro k hkk; fin_cases k <;> simp_all [P, P0])) <;> (try simp_all [P, P0])
    · have hp := popS_cons q S k hr b l hk
      simp only [step, hp] at hs
      rcases q with _|_|_|_|_|⟨cm, em⟩|⟨cd, ed⟩|⟨cc, ec, oc⟩|ee|er0|er|_|_|_|_|_|_|_|_|_|_|_|_|_|_|
          ⟨f1, p1, q1, d1⟩|⟨fi, pos, eq, fd, e⟩|fd|fd|fd|fd|_|_|j|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try cases cm) <;> (try cases er) <;> (try cases fi) <;> (try cases pos) <;> (try cases e) <;>
        (try fin_cases j) <;>
        (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hk) <;> (try norm_num at hk) <;> cases b <;>
        simp [spec, nxt, nextDr] at hs <;> (try subst hs) <;> simp [InvD, InvDQ] at hc ⊢ <;>
        (try (intro k hkk; fin_cases k <;> simp_all [P, P0, Function.update_apply])) <;>
        (try simp_all [P, P0, Function.update_apply])
  · simp [step] at hs

end VCBConv
