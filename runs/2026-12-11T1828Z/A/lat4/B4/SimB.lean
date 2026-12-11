import B4.SimBInit

/-! # W2: reader B's machines are simulated by polynomial-time `TM2` machines (run 2026-12-11T1828Z)

Template: run 1228Z's `Rev4.sim` (`runs/2026-12-11T1228Z/A/lat4/rev/Sim.lean`). The stack machine `B4.SB.spec M`
(`SimBMachine.lean`) parses the input (`SimBInit.lean`), simulates reader B's machine `M` on the decoded word along
the coins until it halts (`SimBStep.lean`, `sim_loop`: at most `13 N + 1` stack steps when every branch halts within
`N` steps; the hypothesis `hM` gives `N = a · |w|^e`), writes `Rev4.outBits` of the accept bit and empties every other
stack (`cleanup`). -/

namespace B4.SB

open ReaderLat4B StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable (M : OracleTM)

theorem cl_runs (j j' : Stk) (hj : nextCl j = some j') : ∀ (l : List Bool) (S : Stk → List Bool),
    S j = l → Runs (spec M) (.run (.cl j) S) (.run (.cl j') (Function.update S j [])) (l.length + 1)
  | [], S, hS => by
    have := run_pop0 M (q := .cl j) (q' := .cl j') (j := j) (k := .inp) (S := S) rfl
      (by simp [hS, δ', hj])
    simpa [hS] using this
  | a :: l, S, hS => by
    have h1 := run_pop0 M (q := .cl j) (q' := .cl j) (j := j) (k := .inp) (S := S) rfl
      (by simp [hS, δ'])
    have h2 := cl_runs j j' hj l (Function.update S j (S j).tail) (by simp [hS])
    have := h1.trans h2
    simp only [Function.update_idem] at this
    simpa [Nat.add_comm] using this

theorem cl_halt (j : Stk) (hj : nextCl j = none) : ∀ (l : List Bool) (S : Stk → List Bool),
    S j = l → Runs (spec M) (.run (.cl j) S) (.done (Function.update S j [])) (l.length + 1)
  | [], S, hS => by
    have := run_halt M (q := .cl j) (j := j) (S := S) rfl (by simp [hS, δ', hj])
    simpa [hS] using this
  | a :: l, S, hS => by
    have h1 := run_pop0 M (q := .cl j) (q' := .cl j) (j := j) (k := .inp) (S := S) rfl
      (by simp [hS, δ'])
    have h2 := cl_halt j hj l (Function.update S j (S j).tail) (by simp [hS])
    have := h1.trans h2
    simp only [Function.update_idem] at this
    simpa [Nat.add_comm] using this

theorem sum7_le (g : Stk → ℕ) :
    g .inp + g (.L 0) + g (.R 0) + g (.L 1) + g (.R 1) + g (.L 2) + g (.R 2) ≤ ∑ k, g k := by
  have h := Finset.sum_le_sum_of_subset (f := g)
    (Finset.subset_univ ({.inp, .L 0, .R 0, .L 1, .R 1, .L 2, .R 2} : Finset Stk))
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  omega

theorem cleanup (S : Stk → List Bool) :
    ∃ t ≤ csize (StackMachine.Cfg.run (SQ.cl (Q := M.Q) .inp) S) + 7,
      Runs (spec M) (.run (.cl .inp) S) (.done (Function.update (fun _ => []) .out (S .out))) t := by
  have h1 := cl_runs M .inp (.L 0) rfl _ S rfl
  set S1 := Function.update S .inp []
  have h2 := cl_runs M (.L 0) (.R 0) rfl _ S1 rfl
  set S2 := Function.update S1 (.L 0) []
  have h3 := cl_runs M (.R 0) (.L 1) rfl _ S2 rfl
  set S3 := Function.update S2 (.R 0) []
  have h4 := cl_runs M (.L 1) (.R 1) rfl _ S3 rfl
  set S4 := Function.update S3 (.L 1) []
  have h5 := cl_runs M (.R 1) (.L 2) rfl _ S4 rfl
  set S5 := Function.update S4 (.R 1) []
  have h6 := cl_runs M (.L 2) (.R 2) rfl _ S5 rfl
  set S6 := Function.update S5 (.L 2) []
  have h7 := cl_halt M (.R 2) rfl _ S6 rfl
  have := (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7
  have e : Function.update S6 (.R 2) [] = Function.update (fun _ => []) .out (S .out) := by
    simp only [S1, S2, S3, S4, S5, S6]
    funext i
    rcases i with _ | _ | k | k <;> try fin_cases k
    all_goals simp [Function.update_apply]
  rw [e] at this
  refine ⟨_, ?_, this⟩
  have := sum7_le (fun k => (S k).length)
  simp only [S1, S2, S3, S4, S5, S6, csize, Function.update_apply]
  simp
  omega

theorem stk3_init (w : List Bool) : Function.update (fun _ => []) .inp w = stk3 w [] [] := by
  funext i; simp only [stk3, Function.update_apply]; split_ifs <;> simp_all

theorem csize_init (w : List Bool) :
    csize (StackMachine.Cfg.run (SQ.p0 (Q := M.Q) .b0) (stk3 w [] [])) = w.length := by
  have e : stk3 w [] [] = push1 .inp w := by
    funext i; simp only [stk3, push1]; split_ifs <;> simp_all
  simp only [csize, e, push1_len]

theorem splitSD_len : ∀ w : List Bool, (Rev4.splitSD w).1.length ≤ w.length
  | [] => by simp [Rev4.splitSD]
  | [_] => by simp [Rev4.splitSD]
  | true :: b :: w => by have := splitSD_len w; simp [Rev4.splitSD]; omega
  | false :: false :: w => by simp [Rev4.splitSD]
  | false :: true :: w => by simp [Rev4.splitSD]

theorem main_runs (a e : ℕ) (hM : ∀ w, RunsWithin M w (a * w.length ^ e)) (x : List Bool) :
    ∃ t ≤ 65 * (a * x.length ^ e) + 11 * x.length + 47,
      Runs (spec M) (.run (.p0 .b0) (Function.update (fun _ => []) .inp x))
        (.done (Function.update (fun _ => []) .out (simOutB M a e x))) t := by
  rw [stk3_init]
  set s := (Rev4.splitSD x).1 with hs
  set r := (Rev4.splitSD x).2 with hr
  set w := bitsWord s with hw
  obtain ⟨t1, ht1, hp⟩ := parse_runs M x .b0 []
  have e1 : (wordBits (bitsWord (Buf.b0.toList ++ (Rev4.splitSD x).1))).reverse ++ [] =
      (wordBits w).reverse := by simp [Buf.toList, hw, hs]
  rw [e1] at hp
  have htr := tr_runs M (wordBits w).reverse r []
  rw [List.reverse_reverse, List.append_nil] at htr
  obtain ⟨t3, ht3, hld⟩ := ld_runs M r w
  obtain ⟨b, t4, S', ht4, hsim, hout, hdr⟩ := sim_loop M w (a * w.length ^ e) (initCfg M) r _ _
    (hM w) (rep_init M w r)
  have hall := ((hp.trans htr).trans hld).trans hsim
  have hsize := spec_size M _ _ _ hall
  rw [csize_init] at hsize
  obtain ⟨t5, ht5, hcl⟩ := cleanup M S'
  have hres : simOutB M a e x = Rev4.outBits b := by
    simp only [simOutB, detAccB, ← hs, ← hr, ← hw, hdr, Option.getD_some]
  rw [hres, ← hout]
  refine ⟨_, ?_, hall.trans hcl⟩
  have hx : w.length * 3 ≤ x.length := by
    have h1 := bitsWord_len s; rw [← hw] at h1
    have h2 := splitSD_len x; rw [← hs] at h2
    omega
  have hN : a * w.length ^ e ≤ a * x.length ^ e :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
  have hwl : (wordBits w).reverse.length = 3 * w.length := by
    rw [List.length_reverse, wordBits_length]
  have e4 : (stk3 r [] (wordBits w.tail) (.L 2)).length = 0 := by simp [stk3]
  have e5 : (stk3 r [] (wordBits w.tail) (.R 2)).length = 0 := by simp [stk3]
  rw [e4, e5] at ht4
  simp only [hwl] at hsize ⊢
  generalize a * w.length ^ e = N at *
  generalize a * x.length ^ e = P at *
  omega

end B4.SB

namespace B4

open ReaderLat4B

/-- W2. -/
theorem simB (M : OracleTM) (a e : ℕ) (hM : ∀ w, RunsWithin M w (a * w.length ^ e)) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (simOutB M a e)) := by
  have := M.fin
  refine ⟨StackMachine.computable (SB.spec M) (.p0 .b0) .inp .out (simOutB M a e)
    (Polynomial.C (65 * a) * Polynomial.X ^ e + Polynomial.C 11 * Polynomial.X + Polynomial.C 47)
    fun x => ?_⟩
  obtain ⟨t, ht, h⟩ := SB.main_runs M a e hM x
  refine ⟨t, ?_, h⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  calc t ≤ 65 * (a * x.length ^ e) + 11 * x.length + 47 := ht
    _ = 65 * a * x.length ^ e + 11 * x.length + 47 := by ring

end B4

#print axioms B4.simB
