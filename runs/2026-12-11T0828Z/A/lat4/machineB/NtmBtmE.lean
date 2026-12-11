import Machine4.NtmBtmD

/-!
# Writer N, part E: the scan (three bits of the query copy ↦ one symbol on reader B's query tape), the return
to the head mark, and the whole query macro (`sim_query`).
-/

noncomputable section

namespace Machine4

namespace NB

open ReaderLat4A (Move Kind readT writeT tapeContent)

variable {Γ : Type} {M : NTM Γ} (w : List BS) (x : List Bool)

theorem scan_ask {c : M.Cfg} {c' : (toB M).Cfg} {st : St M.Q} {pos : ℕ} {mk : ℕ → Bool} {u : List BS} (q : M.Q)
    (hu : ReaderLat4B.Sym.blank ∉ u) (hI : MX M x c st pos mk u (view c'))
    (hδ : bdelta M st (ReaderLat4B.inputTape w (view c').ip) (fun i => (view c').tp i ((view c').wh i))
      (tapeOf u (u.length : ℤ)) = .ask (fun b => .gl q (some b))) :
    ∃ k, (toB M).next w c' = .ask u k ∧ ∀ b, MX M x c (.gl q (some b)) pos mk [] (view (k b)) := by
  obtain ⟨hst, htw, hhw, htI, hhI, htQ, hhQ, hqt, hqp⟩ := hI
  have h' : (toB M).δ c'.st (ReaderLat4B.inputTape w c'.ip) (fun i => rd (c'.work i) (c'.wh i)) (c'.qt c'.qp) =
      .ask (fun b => .gl q (some b)) := by
    have e1 : c'.st = st := hst
    have e2 : c'.qt = tapeOf u := hqt
    have e3 : c'.qp = u.length := hqp
    rw [toB_δ, e1, e2, e3]; exact hδ
  refine ⟨fun b => { c' with st := .gl q (some b), qt := fun _ => .blank, qp := 0 }, ?_,
    fun b => ⟨rfl, htw, hhw, htI, hhI, htQ, hhQ, tapeOf_nil.symm, rfl⟩⟩
  rw [next_ask w h']
  have e2 : c'.qt = tapeOf u := hqt
  rw [e2, wordFrom_tapeOf u hu]

theorem readT_some {c : M.Cfg} {c' : (toB M).Cfg} {st : St M.Q} {pos : ℕ} {mk : ℕ → Bool} {u : List BS}
    (hI : MX M x c st pos mk u (view c')) {a : Bool} (ha : readT c.qry pos = some a) :
    (dq ((view c').tp (iQ M.K) ((view c').wh (iQ M.K)))).1 = some a := by
  rw [hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.1, ha]

theorem readT_none {c : M.Cfg} {c' : (toB M).Cfg} {st : St M.Q} {pos : ℕ} {mk : ℕ → Bool} {u : List BS}
    (hI : MX M x c st pos mk u (view c')) (ha : readT c.qry pos = none) :
    (dq ((view c').tp (iQ M.K) ((view c').wh (iQ M.K)))).1 = none := by
  rw [hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.1, ha]

theorem scan_run {c : M.Cfg} (q : M.Q) (mk : ℕ → Bool) :
    ∀ (R : List Bool) (j : ℕ) (u : List BS) (c' : (toB M).Cfg), ReaderLat4B.Sym.blank ∉ u →
      (∀ i (h : i < R.length), readT c.qry (j + i) = some R[i]) → readT c.qry (j + R.length) = none →
      MX M x c (.s0 q) j mk u (view c') →
      ∃ d k, DRun (toB M) w R.length c' d ∧ (toB M).next w d = .ask (u ++ decB R) k ∧
        ∀ b, MX M x c (.gl q (some b)) (j + R.length) mk [] (view (k b))
  | [], j, u, c', hu, _, hn, hI => by
    obtain ⟨k, hk, hk'⟩ := scan_ask w x q hu hI (by
      simp only [bdelta, scanD]; rw [readT_none x hI (by simpa using hn)])
    exact ⟨c', k, rfl, by simpa [decB] using hk, by simpa using hk'⟩
  | [a], j, u, c', hu, hs, hn, hI => by
    obtain ⟨c1, h1, hI1⟩ := mstep_keep (st' := .s1 q a) (m := .right) w x hI (by
      simp only [bdelta, scanD]; rw [readT_some x hI (by simpa using hs 0 (by simp))])
    obtain ⟨k, hk, hk'⟩ := scan_ask w x q hu hI1 (by
      simp only [bdelta, scanD]; rw [readT_none x hI1 (by simpa [Move.apply] using hn)])
    exact ⟨c1, k, DRun.one w h1, by simpa [decB] using hk, by simpa [Move.apply] using hk'⟩
  | [a, b], j, u, c', hu, hs, hn, hI => by
    obtain ⟨c1, h1, hI1⟩ := mstep_keep (st' := .s1 q a) (m := .right) w x hI (by
      simp only [bdelta, scanD]; rw [readT_some x hI (by simpa using hs 0 (by simp))])
    obtain ⟨c2, h2, hI2⟩ := mstep_keep (st' := .s2 q a b) (m := .right) w x hI1 (by
      simp only [bdelta, scanD]; rw [readT_some x hI1 (by simpa [Move.apply] using hs 1 (by simp))])
    obtain ⟨k, hk, hk'⟩ := scan_ask w x q hu hI2 (by
      simp only [bdelta]; rw [readT_none x hI2 (by simpa [Move.apply, add_assoc] using hn)])
    refine ⟨c2, k, (DRun.one w h1).trans w (DRun.one w h2), by simpa [decB] using hk, ?_⟩
    simpa [Move.apply, add_assoc] using hk'
  | a :: b :: e :: R, j, u, c', hu, hs, hn, hI => by
    have hs0 : readT c.qry j = some a := hs 0 (by simp)
    have hs1 : readT c.qry (j + 1) = some b := hs 1 (by simp)
    have hs2 : readT c.qry (j + 1 + 1) = some e := hs 2 (by simp)
    obtain ⟨c1, h1, hI1⟩ := mstep_keep (st' := .s1 q a) (m := .right) w x hI (by
      simp only [bdelta, scanD]; rw [readT_some x hI hs0])
    obtain ⟨c2, h2, hI2⟩ := mstep_keep (st' := .s2 q a b) (m := .right) w x hI1 (by
      simp only [bdelta, scanD]; rw [readT_some x hI1 hs1])
    obtain ⟨c3, h3, hI3⟩ := mstep (st' := .s0 q) (m := .right) (mk' := mk) (b := dec3 a b e)
      (mq := .right) (u' := u ++ [dec3 a b e]) w x hI2 (by
        simp only [bdelta]
        rw [readT_some x hI2 hs2])
      (by rw [hI2.2.2.2.2.2.1, hI2.2.2.2.2.2.2.1]) (fun _ _ => rfl) (update_tapeOf_push u _)
      (by simp [ReaderLat4B.Mv.val])
    have hu' : ReaderLat4B.Sym.blank ∉ u ++ [dec3 a b e] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hu, (dec3_ne a b e).symm⟩
    obtain ⟨d, k, hd, hk, hk'⟩ := scan_run q mk R (j + 3) (u ++ [dec3 a b e]) c3 hu'
      (fun i hi => by
        have := hs (i + 3) (by simp; omega)
        simpa [add_assoc, add_comm 3 i] using this)
      (by
        have : j + (a :: b :: e :: R).length = j + 3 + R.length := by simp; ring
        rw [← this]; exact hn)
      (by simpa [Move.apply, add_assoc] using hI3)
    refine ⟨d, k, ?_, ?_, ?_⟩
    · rw [show (a :: b :: e :: R).length = 1 + (1 + (1 + R.length)) by simp; ring]
      exact (DRun.one w h1).trans w ((DRun.one w h2).trans w ((DRun.one w h3).trans w hd))
    · rw [hk]; simp [decB]
    · intro b'
      have : j + (a :: b :: e :: R).length = j + 3 + R.length := by simp; ring
      rw [this]; exact hk' b'

theorem gr_run {c : M.Cfg} (q : M.Q) (b : Bool) :
    ∀ (n pos : ℕ) (c' : (toB M).Cfg), pos + n = c.qryHead →
      MX M x c (.gr q b) pos (fun j => decide (j = c.qryHead)) [] (view c') →
      ∃ d, DRun (toB M) w (n + 1) c' d ∧ MX M x c (.sim (M.onAnswer q b)) c.qryHead (fun _ => false) [] (view d) := by
  intro n
  induction n with
  | zero =>
    intro pos c' hp hI
    simp only [add_zero] at hp
    subst hp
    obtain ⟨c1, h1, hI1⟩ := mstep (st' := .sim (M.onAnswer q b)) (m := .stay) (mk' := fun _ => false)
      (s := eq3 (readT c.qry c.qryHead, decide (c.qryHead = 0), false))
      (b := .blank) (mq := .stay) (u' := []) w x hI
      (by simp only [bdelta]; rw [dq_at x hI]; simp)
      (by rw [dq_eq3]) (fun j hj => by simp [hj]) (update_tapeOf_blank [])
      (by simp [ReaderLat4B.Mv.val])
    exact ⟨c1, DRun.one w h1, hI1⟩
  | succ n ih =>
    intro pos c' hp hI
    obtain ⟨c1, h1, hI1⟩ := mstep_keep (st' := .gr q b) (m := .right) w x hI (by
      simp only [bdelta]; rw [dq_at x hI]; simp; omega)
    obtain ⟨d, hd, hId⟩ := ih (pos + 1) c1 (by omega) (by simpa [Move.apply] using hI1)
    refine ⟨d, ?_, hId⟩
    rw [show n + 1 + 1 = 1 + (n + 1) by ring]
    exact (DRun.one w h1).trans w hd

/-- The query macro. -/
theorem sim_query {c : M.Cfg} {c' : (toB M).Cfg} (hR : RepV M x c (view c')) (hk : M.kind c.q = .query) :
    ∃ ca k, DRun (toB M) w (c.qryHead + (tapeContent c.qry).length + 2) c' ca ∧
      (toB M).next w ca = .ask (decB (tapeContent c.qry)) k ∧
      ∀ b, ∃ cb, DRun (toB M) w ((tapeContent c.qry).length + c.qryHead + 2) (k b) cb ∧
        RepV M x { c with q := M.onAnswer c.q b } (view cb) := by
  have hI0 := MX_of_RepV x hR
  obtain ⟨c1, h1, hI1⟩ := mstep (st' := .gl c.q none) (m := .stay)
    (mk' := fun j => decide (j = c.qryHead)) (b := .blank) (mq := .stay) (u' := []) w x hI0
    (by simp only [bdelta, simDelta, hk]; rfl)
    (by rw [dq_eq3, dq_at x hI0]; simp) (fun j hj => by simp [hj]) (update_tapeOf_blank [])
    (by simp [ReaderLat4B.Mv.val])
  obtain ⟨c2, h2, hI2⟩ := gl_run w x c.q none _ c.qryHead c1 (by simpa [Move.apply] using hI1)
  obtain ⟨tr1, tr2⟩ := tapeContent_read c.qry
  obtain ⟨ca, k, ha, hask, hk'⟩ := scan_run w x c.q _ (tapeContent c.qry) 0 [] c2 (by simp)
    (fun i h => by simpa using tr1 i h) (by simpa using tr2) hI2
  refine ⟨ca, k, ?_, by simpa using hask, fun b => ?_⟩
  · rw [show c.qryHead + (tapeContent c.qry).length + 2 = 1 + ((c.qryHead + 1) + (tapeContent c.qry).length) by
      ring]
    exact (DRun.one w h1).trans w (h2.trans w ha)
  · obtain ⟨c3, h3, hI3⟩ := gl_run w x c.q (some b) _ _ (k b) (hk' b)
    obtain ⟨cb, h4, hI4⟩ := gr_run w x c.q b c.qryHead 0 c3 (by simp) hI3
    refine ⟨cb, ?_, RepV_of_MX x hI4⟩
    rw [show (tapeContent c.qry).length + c.qryHead + 2 = (0 + (tapeContent c.qry).length + 1) +
      (c.qryHead + 1) by ring]
    exact h3.trans w h4

end NB

end Machine4
