import Fwd4.ClockC

/-! Writer W1, part D: phase 1 as a whole; phase 2 (lockstep simulation with the clock). -/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

section Phase2

variable {Γ : Type} {M : NTM Γ} {E : ℕ} (x : List Bool)

theorem tapeN_init (e : ℕ) : tapeN M E (clocked M E).initCfg e = [] := by
  unfold tapeN; split <;> rfl

theorem headN_init (e : ℕ) : headN M E (clocked M E).initCfg e = 0 := by
  unfold headN; split <;> rfl

theorem rd_nil_pat : rd ([] : List (Option (G' Γ))) = pat 0 := by
  funext p; simp only [rd, List.getElem?_nil, Option.getD_none, pat]
  split_ifs with h' <;> first | rfl | omega

theorem g1_init : G1 M E (clocked M E).initCfg .init 0 (pat 0) 0 (fun _ => pat 0) (fun _ => 0) := by
  refine ⟨rfl, rfl, fun i _ => ⟨?_, rfl⟩, rfl, rfl, ?_, headN_init _, fun j _ => ⟨?_, headN_init _⟩⟩
  · funext p; simp [rd, NTM.initCfg, clocked]
  · rw [tapeN_init]; exact rd_nil_pat
  · rw [tapeN_init]; exact rd_nil_pat

theorem phase1 (hE : 0 < E) : ∃ c₀ S, S ≤ 2 * x.length + 5 + (x.length + 1 + 3) ^ (E + 1) ∧
    Reach (clocked M E) x S (clocked M E).initCfg c₀ ∧
    G1 M E c₀ (.sim M.start) 0 (pat (Wf (x.length + 1) E)) (Wf (x.length + 1) E)
      (fun _ => pat (x.length + 1)) (fun _ => 1) := by
  have h0 := g1_init (M := M) (E := E)
  have h1 := t_init x _ h0
  obtain ⟨c2, r2, h2⟩ := scan_loop x x.length 0 _ (by omega) h1
  have h3 := t_scanEnd x c2 h2
  obtain ⟨c4, r4, h4⟩ := rew_loop x (x.length + 1) hE x.length _ (by omega) h3
  obtain ⟨c5, s5, hs5, r5, h5⟩ := odo x (x.length + 1) E le_rfl 0 (fun _ => 1) c4 (fun _ _ => rfl) h4
  have h6 := t_fin x c5 _ _ _ h5
  simp only [Nat.zero_add] at h6
  refine ⟨_, 1 + (x.length + (1 + ((x.length + 1) + (s5 + 1)))), by omega, ?_, h6⟩
  refine reach_trans _ x _ _ _ _ _ ⟨h0.kind_of rfl, rfl⟩ ?_
  refine reach_trans _ x _ _ _ _ _ r2 ?_
  refine reach_trans _ x _ _ _ _ _ ⟨h2.kind_of rfl, rfl⟩ ?_
  refine reach_trans _ x _ _ _ _ _ r4 ?_
  exact reach_trans _ x _ _ _ _ _ r5 ⟨h5.kind_inc, rfl⟩

/-- The clock has `k` marks left. -/
def ClockOK (c' : (clocked M E).Cfg) (k : ℕ) : Prop :=
  headN M E c' M.K = k ∧ ∀ j, j ≤ k → rd (tapeN M E c' M.K) j = if j = 0 then none else markS

/-- Phase-2 simulation relation. -/
def Rel (c : M.Cfg) (c' : (clocked M E).Cfg) (k : ℕ) : Prop :=
  c'.q = .sim c.q ∧ c'.inHead = c.inHead ∧
  (∀ i : Fin (M.K + 1 + E), ∀ h : i.val < M.K,
    rd (c'.work i) = (fun j => (rd (c.work ⟨i.val, h⟩) j).map Sum.inl) ∧
    c'.workHead i = c.workHead ⟨i.val, h⟩) ∧
  readT c'.qry = readT c.qry ∧ c'.qryHead = c.qryHead ∧ ClockOK c' k

theorem rel_init {c₀ : (clocked M E).Cfg} {m : ℕ} {dg dh}
    (h : G1 M E c₀ (.sim M.start) 0 (pat m) m dg dh) : Rel M.initCfg c₀ m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ := h
  refine ⟨a1, a2, fun i hi => ⟨?_, (a3 i hi).2⟩, a4, a5, a7, ?_⟩
  · rw [(a3 i hi).1]; funext j; simp [rd, NTM.initCfg]
  · intro j _; rw [a6]; unfold pat; split_ifs <;> first | rfl | omega

theorem step_eq (c' : (clocked M E).Cfg) (st' : St M.Q E) (mi : Move)
    (W : Fin (M.K + 1 + E) → Option (G' Γ) × Move) (y' : Sym) (mq : Move)
    (hd : delta' M E c'.q (x[c'.inHead]?) (fun i => rd (c'.work i) (c'.workHead i))
      (readT c'.qry c'.qryHead) = (st', mi, W, y', mq)) :
    (clocked M E).stepCompute x c' =
      { q := st', inHead := mi.apply c'.inHead,
        work := fun i => wr (c'.work i) (c'.workHead i) (W i).1,
        workHead := fun i => (W i).2.apply (c'.workHead i),
        qry := writeT c'.qry c'.qryHead y', qryHead := mq.apply c'.qryHead } := by
  unfold NTM.stepCompute
  simp only [clocked]
  rw [hd]

theorem clk_read (c' : (clocked M E).Cfg) (k : ℕ) (h : ClockOK c' k) :
    rdN M E (fun i => rd (c'.work i) (c'.workHead i)) M.K = if k = 0 then none else markS := by
  rw [rdN_eq M E c' _ (by omega), h.1, h.2 k le_rfl]

theorem tapeN_mk (c' : (clocked M E).Cfg) (st' : St M.Q E) (mi : Move)
    (W : Fin (M.K + 1 + E) → Option (G' Γ) × Move) (y' : Sym) (mq : Move) (e : ℕ) :
    tapeN M E (⟨st', mi.apply c'.inHead, fun i => wr (c'.work i) (c'.workHead i) (W i).1,
        fun i => (W i).2.apply (c'.workHead i), writeT c'.qry c'.qryHead y', mq.apply c'.qryHead⟩ :
          (clocked M E).Cfg) e =
      if h : e < M.K + 1 + E then wr (tapeN M E c' e) (headN M E c' e) (W ⟨e, h⟩).1 else [] := by
  unfold tapeN headN; split <;> rfl

theorem headN_mk (c' : (clocked M E).Cfg) (st' : St M.Q E) (mi : Move)
    (W : Fin (M.K + 1 + E) → Option (G' Γ) × Move) (y' : Sym) (mq : Move) (e : ℕ) :
    headN M E (⟨st', mi.apply c'.inHead, fun i => wr (c'.work i) (c'.workHead i) (W i).1,
        fun i => (W i).2.apply (c'.workHead i), writeT c'.qry c'.qryHead y', mq.apply c'.qryHead⟩ :
          (clocked M E).Cfg) e =
      if h : e < M.K + 1 + E then (W ⟨e, h⟩).2.apply (headN M E c' e) else 0 := by
  unfold headN; split <;> rfl

/-- The clock after a step that rewrites the clock cell and moves left. -/
theorem clk_after (c' : (clocked M E).Cfg) (k : ℕ) (h : ClockOK c' (k + 1)) (st' : St M.Q E) (mi : Move)
    (W : Fin (M.K + 1 + E) → Option (G' Γ) × Move) (y' : Sym) (mq : Move)
    (hW : W ⟨M.K, by omega⟩ = (rdN M E (fun i => rd (c'.work i) (c'.workHead i)) M.K, .left)) :
    ClockOK (M := M) (E := E)
      { q := st', inHead := mi.apply c'.inHead,
        work := fun i => wr (c'.work i) (c'.workHead i) (W i).1,
        workHead := fun i => (W i).2.apply (c'.workHead i),
        qry := writeT c'.qry c'.qryHead y', qryHead := mq.apply c'.qryHead } k := by
  have hK : M.K < M.K + 1 + E := by omega
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [headN_mk, dif_pos hK, hW, h1]; rfl
  · intro j hj; rw [tapeN_mk, dif_pos hK, hW, rdN_eq M E c' _ hK, rd_wr_self]; exact h2 j (by omega)

/-- Tape actions of a `sim` step. -/
def Wsim (w : Fin M.K → Option Γ × Move) (r : Fin (M.K + 1 + E) → Option (G' Γ)) :
    Fin (M.K + 1 + E) → Option (G' Γ) × Move :=
  fun i => if h : i.val < M.K then ((w ⟨i.val, h⟩).1.map Sum.inl, (w ⟨i.val, h⟩).2)
    else if i.val = M.K then (rdN M E r M.K, .left) else (r i, .stay)

/-- The `sim` step with a mark under the clock. -/
theorem sim_step_eq (c' : (clocked M E).Cfg) (q : M.Q) (hq : c'.q = .sim q) (k : ℕ)
    (hk : ClockOK c' (k + 1)) :
    (clocked M E).stepCompute x c' =
      (⟨.sim (M.delta q (x[c'.inHead]?) (mreads M E (fun i => rd (c'.work i) (c'.workHead i)))
          (readT c'.qry c'.qryHead)).1,
        (M.delta q (x[c'.inHead]?) (mreads M E (fun i => rd (c'.work i) (c'.workHead i)))
          (readT c'.qry c'.qryHead)).2.1.apply c'.inHead,
        fun i => wr (c'.work i) (c'.workHead i) (Wsim (M.delta q (x[c'.inHead]?)
          (mreads M E (fun i => rd (c'.work i) (c'.workHead i)))
          (readT c'.qry c'.qryHead)).2.2.1 (fun i => rd (c'.work i) (c'.workHead i)) i).1,
        fun i => (Wsim (M.delta q (x[c'.inHead]?)
          (mreads M E (fun i => rd (c'.work i) (c'.workHead i)))
          (readT c'.qry c'.qryHead)).2.2.1 (fun i => rd (c'.work i) (c'.workHead i)) i).2.apply (c'.workHead i),
        writeT c'.qry c'.qryHead (M.delta q (x[c'.inHead]?) (mreads M E (fun i => rd (c'.work i) (c'.workHead i)))
          (readT c'.qry c'.qryHead)).2.2.2.1,
        (M.delta q (x[c'.inHead]?) (mreads M E (fun i => rd (c'.work i) (c'.workHead i)))
          (readT c'.qry c'.qryHead)).2.2.2.2.apply c'.qryHead⟩ : (clocked M E).Cfg) := by
  apply step_eq
  have hc := clk_read c' (k + 1) hk
  simp only [Nat.add_one_ne_zero, if_false] at hc
  rw [hq]
  simp only [delta', hc, markS]
  unfold Wsim; rw [hc]; rfl

end Phase2

end Fwd4
