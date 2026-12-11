import Machine4.NtmBtmB

/-!
# Writer N, part C: the representation `RepV` of an `NTM` configuration, the initial phase as a run, and the
simulation of a compute step (one step), a flip and a halting state.
-/

noncomputable section

namespace Machine4

namespace NB

open ReaderLat4A (Move Kind readT writeT)

variable {Γ : Type} (M : NTM Γ)

/-- A configuration of `toB M` (seen as a view) represents the configuration `c` of `M` on input `x`. -/
def RepV (x : List Bool) (c : M.Cfg) (V : View (G Γ) (toB M).K (toB M).Q) : Prop :=
  V.st = .sim c.q ∧
  (∀ i : Fin M.K, V.tp (wi i) = fun j => (rd (c.work i) j).map Sum.inl) ∧
  (∀ i : Fin M.K, V.wh (wi i) = c.workHead i) ∧
  (∀ j, decI (V.tp (iI M.K) j) = x[j]?) ∧
  V.wh (iI M.K) = c.inHead ∧
  (∀ j, dq (V.tp (iQ M.K) j) = (readT c.qry j, decide (j = 0), false)) ∧
  V.wh (iQ M.K) = c.qryHead ∧
  V.qt = (fun _ => .blank) ∧ V.qp = 0

variable {M}

theorem upd_blank (z : ℤ) :
    Function.update (fun _ : ℤ => ReaderLat4B.Sym.blank) z ReaderLat4B.Sym.blank = fun _ => .blank := by
  funext y; simp [Function.update]

/-! ## The initial phase -/

theorem init_run (w : List BS) (hw : ReaderLat4B.Sym.blank ∉ w) :
    ∃ d, DRun (toB M) w (6 * w.length + 2) (toB M).initCfg d ∧ RepV M (bEnc w) M.initCfg (view d) := by
  have h0 : InitX M .cp (0 : ℕ) (bEnc (w.take 0)) (3 * 0) (view (toB M).initCfg) := by
    refine ⟨rfl, rfl, fun i _ => ⟨?_, rfl⟩, fun j => ?_, rfl, rfl, rfl⟩
    · exact rd_nil
    · simp [view, BTM.initCfg, rd, bEnc, decI]
  obtain ⟨c1, hr1, hI1⟩ := cp_loop w hw w.length 0 _ (by simp) h0
  obtain ⟨c2, h2, hI2⟩ := istep_keep (st' := .rc) (m := .stay) (mi := .left) w hI1 (by
    simp only [bdelta]; rw [inputTape_ge w _ le_rfl, if_pos rfl])
  have e2 : ((w.length : ℕ) : ℤ) + ReaderLat4B.Mv.left.val = ((w.length : ℕ) : ℤ) - 1 := by
    simp [ReaderLat4B.Mv.val]; ring
  rw [e2, show Move.stay.apply (3 * w.length) = 3 * w.length from rfl] at hI2
  obtain ⟨c3, hr3, hI3⟩ := rc_loop w hw w.length c2 le_rfl hI2
  obtain ⟨hst, hip, hoth, htp, hwh, hqt, hqp⟩ := hI3
  have hδ : (toB M).δ (view c3).st (ReaderLat4B.inputTape w (view c3).ip)
      (fun i => (view c3).tp i ((view c3).wh i)) ((view c3).qt (view c3).qp) =
      .step (.sim M.start) (act1 (fun i => (view c3).tp i ((view c3).wh i)) (iQ M.K) (eq3 (none, true, false)) .stay)
        .blank .stay .stay := by
    rw [toB_δ, hst, hip, inputTape_neg]; simp only [bdelta, if_pos]
  obtain ⟨c4, h4, hv4⟩ := step_act1 w rfl hδ
  refine ⟨c4, ?_, ?_⟩
  · rw [show 6 * w.length + 2 = 3 * w.length + (1 + (3 * w.length + 1)) by ring]
    exact hr1.trans w ((DRun.one w h2).trans w (hr3.trans w (DRun.one w h4)))
  · rw [hv4]
    have hQ0 : (view c3).wh (iQ M.K) = 0 := (hoth _ (iI_ne_iQ M.K).symm).2
    refine ⟨rfl, fun i => ?_, fun i => ?_, fun j => ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
    · simp only
      rw [Function.update_of_ne (wi_ne_iQ i), (hoth _ (wi_ne_iI i)).1]
      funext j; simp [NTM.initCfg, rd]
    · simp only
      rw [Function.update_of_ne (wi_ne_iQ i), (hoth _ (wi_ne_iI i)).2]; rfl
    · simp only
      rw [Function.update_of_ne (iI_ne_iQ M.K), htp]
    · simp only
      rw [Function.update_of_ne (iI_ne_iQ M.K), hwh]; rfl
    · simp only [Function.update_self]
      rw [hQ0, (hoth _ (iI_ne_iQ M.K).symm).1]
      by_cases hj : j = 0
      · subst hj; simp [NTM.initCfg, readT, dq_eq3]
      · simp [hj, NTM.initCfg, readT, dq]
    · simp only [Function.update_self]; rw [hQ0]; rfl
    · simp only; rw [hqt, hqp, upd_blank]
    · simp only; rw [hqp]; rfl

/-! ## Compute steps, flips, halting -/

theorem stepCompute_eq (x : List Bool) (c : M.Cfg) :
    M.stepCompute x c =
      { q := (M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead)).1,
        inHead := (M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i))
          (readT c.qry c.qryHead)).2.1.apply c.inHead,
        work := fun i => wr (c.work i) (c.workHead i) ((M.delta c.q (x[c.inHead]?)
          (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead)).2.2.1 i).1,
        workHead := fun i => ((M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i))
          (readT c.qry c.qryHead)).2.2.1 i).2.apply (c.workHead i),
        qry := writeT c.qry c.qryHead (M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i))
          (readT c.qry c.qryHead)).2.2.2.1,
        qryHead := (M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i))
          (readT c.qry c.qryHead)).2.2.2.2.apply c.qryHead } := rfl

theorem readT_writeT (t : List (Option Bool)) (i : ℕ) (s : Option Bool) (j : ℕ) :
    readT (writeT t i s) j = if j = i then s else readT t j :=
  rd_wr t i s j

theorem simW_wi (r : Fin (M.K + 2) → Option (G Γ))
    (d : M.Q × Move × (Fin M.K → Option Γ × Move) × Option Bool × Move) (i : Fin M.K) :
    simW M r d (wi i) = (((d.2.2.1 i).1).map Sum.inl, (d.2.2.1 i).2) := by
  simp [simW, wi]

theorem simW_iI (r : Fin (M.K + 2) → Option (G Γ))
    (d : M.Q × Move × (Fin M.K → Option Γ × Move) × Option Bool × Move) :
    simW M r d (iI M.K) = (r (iI M.K), d.2.1) := by
  simp [simW, iI]

theorem simW_iQ (r : Fin (M.K + 2) → Option (G Γ))
    (d : M.Q × Move × (Fin M.K → Option Γ × Move) × Option Bool × Move) :
    simW M r d (iQ M.K) = (eq3 (d.2.2.2.1, (dq (r (iQ M.K))).2.1, false), d.2.2.2.2) := by
  simp [simW, iQ]

variable (w : List BS) (x : List Bool)

theorem sim_compute {c : M.Cfg} {c' : (toB M).Cfg} (hR : RepV M x c (view c')) (hk : M.kind c.q = .compute) :
    ∃ c1, (toB M).next w c' = .det c1 ∧ RepV M x (M.stepCompute x c) (view c1) := by
  obtain ⟨hst, htw, hhw, htI, hhI, htQ, hhQ, hqt, hqp⟩ := hR
  set V := view c' with hV
  set r : Fin (M.K + 2) → Option (G Γ) := fun i => V.tp i (V.wh i) with hr
  have hres : dres M c.q r =
      M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead) := by
    unfold dres
    congr 1
    · simp only [hr]; rw [htI, hhI]
    · funext i; simp only [hr]; rw [htw, hhw, decW_map]
    · simp only [hr]; rw [htQ, hhQ]
  have hδ : (toB M).δ V.st (ReaderLat4B.inputTape w V.ip) (fun i => V.tp i (V.wh i)) (V.qt V.qp) =
      .step (.sim (dres M c.q r).1) (simW M r (dres M c.q r)) .blank .stay .stay := by
    rw [toB_δ, hst]; simp only [bdelta, simDelta, hk]; rfl
  obtain ⟨c1, h1, hv1⟩ := next_step w hV.symm hδ
  refine ⟨c1, h1, ?_⟩
  rw [hv1, stepCompute_eq, ← hres]
  set d := dres M c.q r
  refine ⟨rfl, fun i => ?_, fun i => ?_, fun j => ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  · simp only
    funext j
    rw [simW_wi, htw, hhw, rd_wr]
    split_ifs <;> rfl
  · simp only; rw [simW_wi, hhw]
  · simp only
    rw [simW_iI]
    split_ifs with hj
    · simp only [hr]; rw [← hj, htI]
    · exact htI j
  · simp only; rw [simW_iI, hhI]
  · simp only
    rw [simW_iQ, readT_writeT, hhQ]
    by_cases hj : j = c.qryHead
    · rw [if_pos hj, if_pos hj, dq_eq3]; simp only [hr]; rw [htQ, hhQ, hj]
    · rw [if_neg hj, if_neg hj]; exact htQ j
  · simp only; rw [simW_iQ, hhQ]
  · simp only; rw [hqt, upd_blank]
  · simp only; rw [hqp]; rfl

theorem sim_flip {c : M.Cfg} {c' : (toB M).Cfg} (hR : RepV M x c (view c')) (hk : M.kind c.q = .flip) :
    (toB M).next w c' = .coin (fun b => { c' with st := .sim (M.onFlip c.q b) }) ∧
      ∀ b, RepV M x { c with q := M.onFlip c.q b } (view { c' with st := .sim (M.onFlip c.q b) }) := by
  obtain ⟨hst, htw, hhw, htI, hhI, htQ, hhQ, hqt, hqp⟩ := hR
  refine ⟨next_flip w ?_, fun b => ⟨rfl, htw, hhw, htI, hhI, htQ, hhQ, hqt, hqp⟩⟩
  have : c'.st = .sim c.q := hst
  rw [toB_δ, this]; simp only [bdelta, simDelta, hk]

theorem sim_halt {c : M.Cfg} {c' : (toB M).Cfg} (hR : RepV M x c (view c')) :
    (M.kind c.q = .accept → (toB M).next w c' = .halted true) ∧
    (M.kind c.q = .reject → (toB M).next w c' = .halted false) := by
  have : c'.st = .sim c.q := hR.1
  constructor <;> intro hk <;> refine next_halt w ?_ <;> rw [toB_δ, this] <;> simp only [bdelta, simDelta, hk]

end NB

end Machine4
