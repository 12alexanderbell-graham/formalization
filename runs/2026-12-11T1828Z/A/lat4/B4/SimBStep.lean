import B4.SimBTape

/-! # W2, part 3: simulated steps of reader B's machine and the main loop (run 2026-12-11T1828Z)

`Rep`: the stacks and the head cells represent a configuration of reader B's machine on the word `w`, the input stack
holds the coins still unread, the output stack is empty. `sim_loop`: from a represented configuration that halts
within `N` steps on every branch, the stack machine reaches the clean-up phase within `13 N + |L 2| + |R 2| + 1` steps
(an `ask` pops the query tape's two stacks empty: their length is paid for by the pushes of earlier steps) with the
string of `detRunB`'s accept bit on the output stack. -/

namespace B4.SB

open ReaderLat4B StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable (M : OracleTM)

def Rep (w : List Sym) (r : List Bool) (c : ReaderLat4B.Cfg M.Q) (S : Stk → List Bool) (s : Fin 3 → Sym) :
    Prop :=
  TRB (inputTape w) c.ip (S (.L 0)) (S (.R 0)) ∧ s 0 = inputTape w c.ip ∧
  TRB c.work c.wp (S (.L 1)) (S (.R 1)) ∧ s 1 = c.work c.wp ∧
  TRB c.qt c.qp (S (.L 2)) (S (.R 2)) ∧ s 2 = c.qt c.qp ∧
  S .inp = r ∧ S .out = []

/-- The configuration after a `step` action (as in `ReaderLat4B.next`). -/
def stepCfg {Q : Type} (c : ReaderLat4B.Cfg Q) (q' : Q) (a b : Sym) (mi mw mq : Mv) : ReaderLat4B.Cfg Q :=
  { st := q', ip := c.ip + mi.val, work := Function.update c.work c.wp a, wp := c.wp + mw.val,
    qt := Function.update c.qt c.qp b, qp := c.qp + mq.val }

theorem nxt0 {Q : Type} (q : Q) s m : nxt 0 q s m = .mv 1 q s m .b0 := rfl
theorem nxt1 {Q : Type} (q : Q) s m : nxt 1 q s m = .mv 2 q s m .b0 := rfl
theorem nxt2 {Q : Type} (q : Q) s m : nxt 2 q s m = .run q s := rfl

theorem step_runs (w : List Sym) (r : List Bool) (c : ReaderLat4B.Cfg M.Q) (S : Stk → List Bool)
    (s : Fin 3 → Sym) (hR : Rep M w r c S s) (q' : M.Q) (a b : Sym) (mi mw mq : Mv)
    (hd : M.δ c.st (s 0) (s 1) (s 2) = .step q' a b mi mw mq) :
    ∃ t ≤ 10, ∃ S' s', Runs (spec M) (.run (.run c.st s) S) (.run (.run q' s') S') t ∧
      Rep M w r (stepCfg c q' a b mi mw mq) S' s' ∧
      (S' (.L 2)).length + (S' (.R 2)).length ≤ (S (.L 2)).length + (S (.R 2)).length + 3 := by
  obtain ⟨hT0, hs0, hT1, hs1, hT2, hs2, hin, hout⟩ := hR
  have h0 : Runs (spec M) (.run (.run c.st s) S) (.run (.mv 0 q' ![s 0, a, b] ![mi, mw, mq] .b0) S) 1 :=
    run_nopop0 M (k := .inp) (by simp [rd', hd]) (by simp [δ', hd])
  obtain ⟨t1, ht1, S1, v0, h1, hT0', hv0, -, hS1⟩ :=
    mv_runs M 0 q' ![s 0, a, b] ![mi, mw, mq] S (inputTape w) c.ip hT0
  obtain ⟨t2, ht2, S2, v1, h2, hT1', hv1, -, hS2⟩ :=
    mv_runs M 1 q' (Function.update ![s 0, a, b] 0 v0) ![mi, mw, mq] S1 c.work c.wp
      (by rw [hS1 _ (by decide) (by decide), hS1 _ (by decide) (by decide)]; exact hT1)
  obtain ⟨t3, ht3, S3, v2, h3, hT2', hv2, hsz, hS3⟩ :=
    mv_runs M 2 q' (Function.update (Function.update ![s 0, a, b] 0 v0) 1 v1) ![mi, mw, mq] S2
      c.qt c.qp
      (by rw [hS2 _ (by decide) (by decide), hS2 _ (by decide) (by decide),
        hS1 _ (by decide) (by decide), hS1 _ (by decide) (by decide)]; exact hT2)
  rw [nxt0] at h1
  rw [nxt1] at h2
  rw [nxt2] at h3
  refine ⟨1 + t1 + t2 + t3, by omega, S3,
    Function.update (Function.update (Function.update ![s 0, a, b] 0 v0) 1 v1) 2 v2,
    ((h0.trans h1).trans h2).trans h3, ?_, ?_⟩
  · have e0 : Function.update (inputTape w) c.ip (s 0) = inputTape w := by
      rw [hs0]; exact Function.update_eq_self _ _
    simp only [Matrix.cons_val_zero, e0] at hT0' hv0
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)] at hT1' hv1
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)] at hT2' hv2
    unfold stepCfg
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS3 _ (by decide) (by decide), hS3 _ (by decide) (by decide),
        hS2 _ (by decide) (by decide), hS2 _ (by decide) (by decide)]
      exact hT0'
    · simp [Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide), hv0]
    · rw [hS3 _ (by decide) (by decide), hS3 _ (by decide) (by decide)]
      exact hT1'
    · simp [Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), hv1]
    · exact hT2'
    · simp [hv2]
    · rw [hS3 _ (by decide) (by decide), hS2 _ (by decide) (by decide),
        hS1 _ (by decide) (by decide)]; exact hin
    · rw [hS3 _ (by decide) (by decide), hS2 _ (by decide) (by decide),
        hS1 _ (by decide) (by decide)]; exact hout
  · have e1 : S2 (.L 2) = S (.L 2) := by
      rw [hS2 _ (by decide) (by decide), hS1 _ (by decide) (by decide)]
    have e2 : S2 (.R 2) = S (.R 2) := by
      rw [hS2 _ (by decide) (by decide), hS1 _ (by decide) (by decide)]
    rw [← e1, ← e2]; exact hsz

theorem ca_runs (q : M.Q) (s : Fin 3 → Sym) : ∀ (l : List Bool) (S : Stk → List Bool),
    S (.L 2) = l → Runs (spec M) (.run (.ca q s) S) (.run (.cb q s) (Function.update S (.L 2) []))
      (l.length + 1)
  | [], S, hS => by
    have := run_pop0 M (q := .ca q s) (q' := .cb q s) (j := .L 2) (k := .inp) (S := S) rfl
      (by simp [hS, δ'])
    simpa [hS] using this
  | a :: l, S, hS => by
    have h1 := run_pop0 M (q := .ca q s) (q' := .ca q s) (j := .L 2) (k := .inp) (S := S) rfl
      (by simp [hS, δ'])
    have h2 := ca_runs q s l (Function.update S (.L 2) (S (.L 2)).tail) (by simp [hS])
    have := h1.trans h2
    simp only [Function.update_idem] at this
    simpa [Nat.add_comm] using this

theorem cb_runs (q : M.Q) (s : Fin 3 → Sym) : ∀ (l : List Bool) (S : Stk → List Bool),
    S (.R 2) = l → Runs (spec M) (.run (.cb q s) S)
      (.run (.run q (Function.update s 2 .blank)) (Function.update S (.R 2) [])) (l.length + 1)
  | [], S, hS => by
    have := run_pop0 M (q := .cb q s) (q' := .run q (Function.update s 2 .blank)) (j := .R 2) (k := .inp)
      (S := S) rfl (by simp [hS, δ'])
    simpa [hS] using this
  | a :: l, S, hS => by
    have h1 := run_pop0 M (q := .cb q s) (q' := .cb q s) (j := .R 2) (k := .inp) (S := S) rfl
      (by simp [hS, δ'])
    have h2 := cb_runs q s l (Function.update S (.R 2) (S (.R 2)).tail) (by simp [hS])
    have := h1.trans h2
    simp only [Function.update_idem] at this
    simpa [Nat.add_comm] using this

theorem sim_loop (w : List Sym) : ∀ (N : ℕ) (c : ReaderLat4B.Cfg M.Q) (r : List Bool)
    (S : Stk → List Bool) (s : Fin 3 → Sym), haltsBy M w N c → Rep M w r c S s →
    ∃ (b : Bool) (t : ℕ) (S' : Stk → List Bool),
      t ≤ 13 * N + (S (.L 2)).length + (S (.R 2)).length + 1 ∧
      Runs (spec M) (.run (.run c.st s) S) (.run (.cl .inp) S') t ∧
      S' .out = Rev4.outBits b ∧ detRunB M w N r c = some b
  | N, c, r, S, s, hH, hR => by
    have hs0 : s 0 = inputTape w c.ip := hR.2.1
    have hs1 : s 1 = c.work c.wp := hR.2.2.2.1
    have hs2 : s 2 = c.qt c.qp := hR.2.2.2.2.2.1
    rcases hd : M.δ c.st (s 0) (s 1) (s 2) with b | ⟨q', a, b, mi, mw, mq⟩ | g | g
    · -- halt
      have hn : next M w c = .halted b := by
        unfold next; simp only [← hs0, ← hs1, ← hs2, hd]
      have hout : S .out = [] := hR.2.2.2.2.2.2.2
      have h1 := run_nopop M (S := S) (q := .run c.st s) (q' := .cl .inp) (k := .out)
        (l := Rev4.outBits b) (by simp [rd', hd]) (by simp [δ', hd])
        (by cases b <;> simp [Rev4.outBits])
      refine ⟨b, 1, _, by omega, h1, by simp [hout], ?_⟩
      cases N <;> simp [detRunB, hn]
    · -- step
      have hn : next M w c = .det (stepCfg c q' a b mi mw mq) := by
        unfold next; simp only [← hs0, ← hs1, ← hs2, hd]; rfl
      cases N with
      | zero => simp [haltsBy, hn] at hH
      | succ N =>
        simp only [haltsBy, hn] at hH
        obtain ⟨t, ht, S', s', h1, hR', hsz⟩ := step_runs M w r c S s hR q' a b mi mw mq hd
        obtain ⟨b', t', S'', ht', h2, hout, hdr⟩ := sim_loop w N _ r S' s' hH hR'
        exact ⟨b', t + t', S'', by omega, h1.trans h2, hout, by simp only [detRunB, hn]; exact hdr⟩
    · -- flip
      have hn : next M w c = .coin (fun b => { c with st := g b }) := by
        unfold next; simp only [← hs0, ← hs1, ← hs2, hd]
      cases N with
      | zero => simp [haltsBy, hn] at hH
      | succ N =>
        simp only [haltsBy, hn] at hH
        have hH' : haltsBy M w N { c with st := g (r.headD false) } := by
          cases r.headD false
          · exact hH.2
          · exact hH.1
        have hin : S .inp = r := hR.2.2.2.2.2.2.1
        have h1 : Runs (spec M) (.run (.run c.st s) S)
            (.run (.run (g (r.headD false)) s) (Function.update S .inp (S .inp).tail)) 1 :=
          run_pop0 M (k := .inp) (by simp [rd', hd]) (by cases r <;> simp [δ', hd, hin])
        have hR' : Rep M w r.tail { c with st := g (r.headD false) }
            (Function.update S .inp (S .inp).tail) s := by
          obtain ⟨hT0, hs0, hT1, hs1, hT2, hs2, hin, hout⟩ := hR
          refine ⟨?_, hs0, ?_, hs1, ?_, hs2, ?_, ?_⟩ <;> simp [hT0, hT1, hT2, hin, hout]
        obtain ⟨b', t', S'', ht', h2, hout, hdr⟩ := sim_loop w N _ r.tail _ s hH' hR'
        refine ⟨b', 1 + t', S'', ?_, h1.trans h2, hout, by simp only [detRunB, hn]; exact hdr⟩
        simp at ht'; omega
    · -- ask
      have hn : next M w c = .ask (wordFrom c.qt)
          (fun b => { c with st := g b, qt := fun _ => .blank, qp := 0 }) := by
        unfold next; simp only [← hs0, ← hs1, ← hs2, hd]
      cases N with
      | zero => simp [haltsBy, hn] at hH
      | succ N =>
        simp only [haltsBy, hn] at hH
        have h1 : Runs (spec M) (.run (.run c.st s) S) (.run (.ca (g false) s) S) 1 :=
          run_nopop0 M (k := .inp) (by simp [rd', hd]) (by simp [δ', hd])
        have h2 := ca_runs M (g false) s _ S rfl
        have h3 := cb_runs M (g false) s _ (Function.update S (.L 2) []) rfl
        have e3 : (Function.update S (.L 2) [] (.R 2)) = S (.R 2) := by simp
        rw [e3] at h3
        have hR' : Rep M w r { c with st := g false, qt := fun _ => .blank, qp := 0 }
            (Function.update (Function.update S (.L 2) []) (.R 2) []) (Function.update s 2 .blank) := by
          obtain ⟨hT0, hs0, hT1, hs1, hT2, hs2, hin, hout⟩ := hR
          refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
          · simpa using hT0
          · simpa using hs0
          · simpa using hT1
          · simpa using hs1
          · simpa using side_nil
          · simpa using side_nil
          · simp
          · simpa using hin
          · simpa using hout
        obtain ⟨b', t', S'', ht', h4, hout, hdr⟩ := sim_loop w N _ r _ _ hH.2 hR'
        refine ⟨b', 1 + ((S (.L 2)).length + 1) + ((S (.R 2)).length + 1) + t', S'', ?_,
          ((h1.trans h2).trans h3).trans h4, hout,
          by simp only [detRunB, hn]; exact hdr⟩
        simp at ht'; omega

end B4.SB
