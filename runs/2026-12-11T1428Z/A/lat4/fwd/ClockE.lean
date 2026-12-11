import Fwd4.ClockD

/-! Writer W1, part E: phase 2 (simulation and halting). -/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

section Phase2b

variable {Γ : Type} {M : NTM Γ} {E : ℕ} (x : List Bool)

theorem decS_map (o : Option Γ) : decS (o.map Sum.inl) = o := by cases o <;> rfl

theorem pend_step_eq (c' : (clocked M E).Cfg) (q : M.Q) (hq : c'.q = .pend q) (k : ℕ)
    (hk : ClockOK c' (k + 1)) :
    (clocked M E).stepCompute x c' =
      (⟨.sim q, Move.stay.apply c'.inHead,
        fun i => wr (c'.work i) (c'.workHead i) (act M E (fun i => rd (c'.work i) (c'.workHead i))
          (rdN M E (fun i => rd (c'.work i) (c'.workHead i)) M.K, .left)
          (dly M E (fun i => rd (c'.work i) (c'.workHead i)) fun _ => .stay) i).1,
        fun i => (act M E (fun i => rd (c'.work i) (c'.workHead i))
          (rdN M E (fun i => rd (c'.work i) (c'.workHead i)) M.K, .left)
          (dly M E (fun i => rd (c'.work i) (c'.workHead i)) fun _ => .stay) i).2.apply (c'.workHead i),
        writeT c'.qry c'.qryHead (readT c'.qry c'.qryHead), Move.stay.apply c'.qryHead⟩ :
          (clocked M E).Cfg) := by
  apply step_eq
  have hc := clk_read c' (k + 1) hk
  simp only [Nat.add_one_ne_zero, if_false] at hc
  rw [hq]
  simp only [delta', hc, markS]

theorem step_q_rej (c' : (clocked M E).Cfg) (hk : ClockOK c' 0)
    (h : (∃ q, c'.q = .sim q) ∨ (∃ q, c'.q = .pend q)) :
    ((clocked M E).stepCompute x c').q = .rej := by
  have hc := clk_read c' 0 hk
  simp only [if_true] at hc
  rcases h with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [step_eq x c' .rej .stay (act M E (fun i => rd (c'.work i) (c'.workHead i))
      (rdN M E (fun i => rd (c'.work i) (c'.workHead i)) M.K, .stay)
      (dly M E (fun i => rd (c'.work i) (c'.workHead i)) fun _ => .stay)) (readT c'.qry c'.qryHead) .stay
      (by rw [hq]; simp only [delta', hc])]
  · rw [step_eq x c' .rej .stay (act M E (fun i => rd (c'.work i) (c'.workHead i))
      (rdN M E (fun i => rd (c'.work i) (c'.workHead i)) M.K, .stay)
      (dly M E (fun i => rd (c'.work i) (c'.workHead i)) fun _ => .stay)) (readT c'.qry c'.qryHead) .stay
      (by rw [hq]; simp only [delta', hc])]

theorem Rel.clock {c : M.Cfg} {c' : (clocked M E).Cfg} {k : ℕ} (h : Rel c c' k) : ClockOK c' k :=
  h.2.2.2.2.2

theorem rel_compute (c : M.Cfg) (c' : (clocked M E).Cfg) (k : ℕ) (h : Rel c c' (k + 1)) :
    Rel (M.stepCompute x c) ((clocked M E).stepCompute x c') k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hm : mreads M E (fun i => rd (c'.work i) (c'.workHead i)) = fun i => rd (c.work i) (c.workHead i) := by
    funext i
    have hi := h3 ⟨i.val, by omega⟩ i.isLt
    simp only [mreads]
    rw [hi.2, congrFun hi.1, decS_map]
  have hTT : M.delta c.q (x[c'.inHead]?) (mreads M E (fun i => rd (c'.work i) (c'.workHead i)))
      (readT c'.qry c'.qryHead) =
      M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead) := by
    rw [hm, h2, h4, h5]
  rw [sim_step_eq x c' c.q h1 k h6]
  refine ⟨?_, ?_, ?_, ?_, ?_, clk_after c' k h6 _ _ _ _ _ (by simp [Wsim])⟩
  · rw [hTT]; rfl
  · rw [hTT, h2]; rfl
  · intro i hi
    have hi' := h3 i hi
    constructor
    · funext j
      show rd (wr (c'.work i) (c'.workHead i) _) j = _
      rw [rd_wr', hTT]
      simp only [Wsim, dif_pos hi]
      rw [hi'.2]
      show _ = Option.map Sum.inl (rd (wr (c.work ⟨i.val, hi⟩) (c.workHead ⟨i.val, hi⟩) _) j)
      rw [rd_wr']
      split_ifs
      · rfl
      · rw [congrFun hi'.1]
    · show (Wsim _ _ i).2.apply (c'.workHead i) = _
      rw [hTT]; simp only [Wsim, dif_pos hi]; rw [hi'.2]; rfl
  · show readT (writeT c'.qry c'.qryHead _) = readT (writeT c.qry c.qryHead _)
    rw [hTT]; funext j; rw [readT_writeT', readT_writeT', h4, h5]
  · show Move.apply _ c'.qryHead = Move.apply _ c.qryHead
    rw [hTT, h5]

theorem rel_pend (c : M.Cfg) (c' : (clocked M E).Cfg) (k : ℕ) (h : Rel c c' (k + 1)) (q₁ : M.Q) :
    Rel { c with q := q₁ } ((clocked M E).stepCompute x { c' with q := .pend q₁ }) k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [pend_step_eq x { c' with q := .pend q₁ } q₁ rfl k h6]
  refine ⟨rfl, h2, ?_, ?_, h5, clk_after { c' with q := .pend q₁ } k h6 _ _ _ _ _ (by simp [act])⟩
  · intro i hi
    have hi' := h3 i hi
    constructor
    · show rd (wr (c'.work i) (c'.workHead i) _) = _
      simp only [act, hi, if_true]
      rw [rd_wr_self]; exact hi'.1
    · show Move.apply _ (c'.workHead i) = _
      simp only [act, hi, if_true]; exact hi'.2
  · show readT (writeT c'.qry c'.qryHead (readT c'.qry c'.qryHead)) = _
    rw [← h4]; funext j; rw [readT_writeT']; split_ifs with hj
    · subst hj; rfl
    · rfl

theorem kind_rel {c : M.Cfg} {c' : (clocked M E).Cfg} {k : ℕ} (h : Rel c c' k) :
    (clocked M E).kind c'.q = M.kind c.q := by
  show kind' M E c'.q = _; rw [h.1]; rfl

theorem sim_hp (O : StatelessOracle) (out : Bool) : ∀ N (c : M.Cfg) (c' : (clocked M E).Cfg) (k : ℕ),
    Rel c c' k → N ≤ k → M.haltsWithin x N c → ∀ N', 2 * N + 1 ≤ N' →
    (clocked M E).haltProb O x out N' c' = M.haltProb O x out N c := by
  intro N
  induction N with
  | zero =>
    intro c c' k h _ hw N' _
    have kc := kind_rel h
    rw [hp_halted _ O x out c' (by rw [kc]; exact hw), kc]; rfl
  | succ N ih =>
    intro c c' k h hk hw N' hN
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨N'', rfl⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
    have kc := kind_rel h
    have hq := h.1
    simp only [NTM.haltsWithin] at hw
    simp only [NTM.haltProb, kc]
    -- the pending step after a coin or an answer
    have pend : ∀ q₁ : M.Q, M.haltsWithin x N { c with q := q₁ } →
        (clocked M E).haltProb O x out N'' { c' with q := .pend q₁ } = M.haltProb O x out N { c with q := q₁ } := by
      intro q₁ hw1
      obtain ⟨N3, rfl⟩ : ∃ n, N'' = n + 1 := ⟨N'' - 1, by omega⟩
      have kp : (clocked M E).kind (St.pend (E := E) q₁) = .compute := rfl
      simp only [NTM.haltProb, kp]
      exact ih _ _ k (rel_pend x c c' k h q₁) (by omega) hw1 N3 (by omega)
    cases hkc : M.kind c.q <;> rw [hkc] at hw <;> simp only []
    · exact ih _ _ k (rel_compute x c c' k h) (by omega) hw N'' (by omega)
    · have e : ∀ b, (clocked M E).onFlip c'.q b = .pend (M.onFlip c.q b) := by
        intro b; show onFlip' M E c'.q b = _; rw [hq]; rfl
      rw [e false, e true, pend _ (hw false), pend _ (hw true)]
    · have e : ∀ b, (clocked M E).onAnswer c'.q b = .pend (M.onAnswer c.q b) := by
        intro b; show onAnswer' M E c'.q b = _; rw [hq]; rfl
      have ht : tapeContent c'.qry = tapeContent c.qry := tapeContent_congr' _ _ h.2.2.2.1
      rw [e false, e true, pend _ (hw false), pend _ (hw true), ht]

/-- Phase-2 shape, for halting. -/
def H2 (c' : (clocked M E).Cfg) (k : ℕ) : Prop :=
  ((∃ q, c'.q = .sim q) ∨ (∃ q, c'.q = .pend q) ∨ c'.q = .rej) ∧ ClockOK c' k

theorem hw_rej (c' : (clocked M E).Cfg) (h : c'.q = .rej) : ∀ N, (clocked M E).haltsWithin x N c' := by
  have kc : (clocked M E).kind c'.q = .reject := by show kind' M E c'.q = _; rw [h]; rfl
  intro N; cases N with
  | zero => exact Or.inr kc
  | succ N => simp only [NTM.haltsWithin, kc]

theorem hw2_step (k : ℕ) (ih : ∀ k', k' + 1 = k → ∀ (c' : (clocked M E).Cfg) N, H2 c' k' →
    2 * k' + 3 ≤ N → (clocked M E).haltsWithin x N c') :
    ∀ (c' : (clocked M E).Cfg) N, H2 c' k → 2 * k + 3 ≤ N → (clocked M E).haltsWithin x N c' := by
  have pend : ∀ (q : M.Q) (c' : (clocked M E).Cfg) N, c'.q = .pend q → ClockOK c' k → 2 * k + 2 ≤ N →
      (clocked M E).haltsWithin x N c' := by
    intro q c' N hq hk hN
    obtain ⟨N', rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have kc : (clocked M E).kind c'.q = .compute := by show kind' M E c'.q = _; rw [hq]; rfl
    simp only [NTM.haltsWithin, kc]
    cases k with
    | zero => exact hw_rej x _ (step_q_rej x c' hk (Or.inr ⟨q, hq⟩)) N'
    | succ k' =>
      apply ih k' rfl _ N' _ (by omega)
      rw [pend_step_eq x c' q hq k' hk]
      exact ⟨Or.inl ⟨q, rfl⟩, clk_after c' k' hk _ _ _ _ _ (by simp [act])⟩
  intro c' N h hN
  obtain ⟨hs, hk⟩ := h
  rcases hs with ⟨q, hq⟩ | ⟨q, hq⟩ | hq
  · obtain ⟨N', rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have kc : (clocked M E).kind c'.q = M.kind q := by show kind' M E c'.q = _; rw [hq]; rfl
    simp only [NTM.haltsWithin, kc]
    cases hkq : M.kind q <;> simp only []
    · cases k with
      | zero => exact hw_rej x _ (step_q_rej x c' hk (Or.inl ⟨q, hq⟩)) N'
      | succ k' =>
        apply ih k' rfl _ N' _ (by omega)
        rw [sim_step_eq x c' q hq k' hk]
        exact ⟨Or.inl ⟨_, rfl⟩, clk_after c' k' hk _ _ _ _ _ (by simp [Wsim])⟩
    · intro b
      exact pend (M.onFlip q b) _ N' (by show onFlip' M E c'.q b = _; rw [hq]; rfl) hk (by omega)
    · intro b
      exact pend (M.onAnswer q b) _ N' (by show onAnswer' M E c'.q b = _; rw [hq]; rfl) hk (by omega)
  · exact pend q c' N hq hk (by omega)
  · exact hw_rej x c' hq N

theorem hw2 : ∀ k (c' : (clocked M E).Cfg) N, H2 c' k → 2 * k + 3 ≤ N → (clocked M E).haltsWithin x N c' := by
  intro k
  induction k with
  | zero => exact hw2_step x 0 (fun k' hk' => absurd hk' (by omega))
  | succ k ih => exact hw2_step x (k + 1) (fun k' hk' => by
      obtain rfl : k' = k := by omega
      exact ih)

end Phase2b

end Fwd4
