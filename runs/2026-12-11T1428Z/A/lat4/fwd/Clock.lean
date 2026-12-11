import Fwd4.ClockE

/-! Writer W1 (run 2026-12-11T1428Z): a clock for `Machine4.NTM`.

The clocked machine `clocked M E` (`E := D + A + 1`, alphabet `Γ ⊕ Unit`, tapes: `M`'s `K` tapes, a clock
tape, `E` digit tapes) first writes a ruler of `|x| + 1` marks on every digit tape (reading the input),
rewinds, and runs an `E`-digit odometer in base `|x| + 2` that writes `(|x| + 2)^E - 1` marks on the clock
tape (`ClockA`–`ClockD`); then it simulates `M` step for step, moving the clock head one cell left per step
of `M` (one extra compute step after each coin or oracle answer), rejecting when the clock is used up
(`ClockD`, `ClockE`). -/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

theorem le_two_pow_aux : ∀ a : ℕ, a + 1 ≤ 2 ^ a := by
  intro a
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

theorem clock_len (A D n : ℕ) : A * (n + 1) ^ D ≤ Wf (n + 1) (D + A + 1) := by
  have hW := Wf_succ (n + 1) (D + A + 1)
  have h1 : (n + 1) ^ D ≤ (n + 1 + 1) ^ D := Nat.pow_le_pow_left (by omega) D
  have h2 : 2 ^ (A + 1) ≤ (n + 1 + 1) ^ (A + 1) := Nat.pow_le_pow_left (by omega) _
  have h3 := le_two_pow_aux (A + 1)
  have h4 : 0 < (n + 1) ^ D := pow_pos (by omega) D
  have e : (n + 1 + 1) ^ (D + A + 1) = (n + 1 + 1) ^ D * (n + 1 + 1) ^ (A + 1) := by
    rw [← pow_add]; ring_nf
  have h5 : (n + 1) ^ D * (A + 2) ≤ (n + 1 + 1) ^ D * (n + 1 + 1) ^ (A + 1) :=
    Nat.mul_le_mul h1 (by omega)
  rw [e] at hW
  nlinarith

theorem clock_time (E n : ℕ) (S : ℕ) (hS : S ≤ 2 * n + 5 + (n + 1 + 3) ^ (E + 1)) :
    S + (2 * Wf (n + 1) E + 3) ≤ 5 * 4 ^ (E + 1) * (n + 1) ^ (E + 1) := by
  have hW := Wf_succ (n + 1) E
  have h1 : (n + 1 + 1) ^ E ≤ (n + 1 + 3) ^ E := Nat.pow_le_pow_left (by omega) E
  have h2 : (n + 1 + 3) ^ E ≤ (n + 1 + 3) ^ (E + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : n + 1 + 3 ≤ (n + 1 + 3) ^ (E + 1) := Nat.le_self_pow (by omega) _
  have h4 : (n + 1 + 3) ^ (E + 1) ≤ (4 * (n + 1)) ^ (E + 1) := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at h4
  have : 5 * 4 ^ (E + 1) * (n + 1) ^ (E + 1) = 5 * (4 ^ (E + 1) * (n + 1) ^ (E + 1)) := by ring
  rw [this]
  omega

theorem ntm_clock {Γ : Type} [Fintype Γ] (M : NTM Γ) (A D : ℕ) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : NTM Γ') (b e : ℕ), ∀ x : List Bool,
      M'.haltsWithin x (b * (x.length + 1) ^ e) M'.initCfg ∧
      (M.haltsWithin x (A * (x.length + 1) ^ D) M.initCfg →
        ∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb O x out) := by
  refine ⟨G' Γ, inferInstance, clocked M (D + A + 1), 5 * 4 ^ (D + A + 1 + 1), D + A + 1 + 1, ?_⟩
  intro x
  obtain ⟨c₀, S, hS, hR, hG⟩ := phase1 (M := M) (E := D + A + 1) x (by omega)
  have hrel := rel_init hG
  have ht := clock_time (D + A + 1) x.length S hS
  refine ⟨?_, ?_⟩
  · have hw := hw2 x _ c₀ (5 * 4 ^ (D + A + 1 + 1) * (x.length + 1) ^ (D + A + 1 + 1) - S)
      ⟨Or.inl ⟨_, hrel.1⟩, hrel.clock⟩ (by omega)
    have := reach_hw _ x S _ _ hR _ hw
    rwa [Nat.sub_add_cancel (by omega)] at this
  · intro hM O out
    have hT := clock_len A D x.length
    unfold NTM.outProb
    rw [iSup_eventually (fun N => M.haltProb O x out N M.initCfg)
      (fun N N' h => hp_mono M O x out _ h) (A * (x.length + 1) ^ D)
      (M.haltProb O x out (A * (x.length + 1) ^ D) M.initCfg) (fun N hN => by
        have := hp_stable M O x out _ _ hM (N - A * (x.length + 1) ^ D)
        rwa [Nat.add_sub_cancel' hN] at this)]
    apply iSup_eventually _ (fun N N' h => hp_mono _ O x out _ h) (S + (2 * (A * (x.length + 1) ^ D) + 1))
    intro N hN
    have h1 := reach_hp _ O x out S _ _ hR (N - S)
    rw [Nat.sub_add_cancel (by omega)] at h1
    rw [h1]
    exact sim_hp x O out _ _ _ _ hrel hT hM _ (by omega)

end Fwd4

#print axioms Fwd4.ntm_clock
