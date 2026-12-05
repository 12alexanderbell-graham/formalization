import Closure.DFCMachine

/-!
# O155 reader C, DFVS: the decoder's run on every word, and polynomial time (run 2026-12-05T0228Z)
-/

open StackMachine UGB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace DFC

def Reach (c c' : Cfg (Fin 6) DQ) : Prop := ∃ t, Runs spec c c' t

theorem Reach.trans {a b c : Cfg (Fin 6) DQ} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, h1.trans h2⟩

theorem Reach.single {a b : Cfg (Fin 6) DQ} (h : step spec a = some b) : Reach a b := ⟨1, Runs.single h⟩

macro "dstep" : tactic => `(tactic| (
  apply Reach.single
  simp [step, popS, spec, P, P2, P0, List.replicate_succ]
  try (funext i; fin_cases i <;> simp)))

theorem rep_cons (a : ℕ) (K : List Bool) :
    List.replicate a true ++ true :: K = List.replicate (a + 1) true ++ K := by
  simp [List.replicate_succ', List.append_assoc]

theorem tk_rev (a : ℕ) (O : List Bool) :
    (tk a).reverse ++ true :: true :: O = (tk (a + 1)).reverse ++ O := by
  simp [tk, List.append_assoc]

theorem ph_k : ∀ (x K N C O Z : List Bool), Reach (.run .k ![x, K, N, C, O, Z])
    (.run .n ![(blk x).2, List.replicate (blk x).1 true ++ K, N, C, O, Z])
  | [], K, N, C, O, Z => by simp only [blk]; dstep
  | true :: x, K, N, C, O, Z => by
    refine Reach.trans (b := .run .k ![x, true :: K, N, C, O, Z]) (by dstep) ?_
    have := ph_k x (true :: K) N C O Z
    simpa [blk, rep_cons] using this
  | false :: x, K, N, C, O, Z => by simp only [blk]; dstep

theorem ph_n : ∀ (x K N C O Z : List Bool), Reach (.run .n ![x, K, N, C, O, Z])
    (.run .s ![(blk x).2, K, List.replicate (blk x).1 true ++ N, C, (tk (blk x).1).reverse ++ O, Z])
  | [], K, N, C, O, Z => by simp only [blk]; dstep; simp [tk]
  | true :: x, K, N, C, O, Z => by
    refine Reach.trans (b := .run .n ![x, K, true :: N, C, true :: true :: O, Z]) (by dstep) ?_
    have := ph_n x K (true :: N) C (true :: true :: O) Z
    simpa [blk, rep_cons, tk_rev] using this
  | false :: x, K, N, C, O, Z => by simp only [blk]; dstep; simp [tk]

theorem ph_sb : ∀ (x K N C O Z : List Bool), Reach (.run .sb ![x, K, N, C, O, Z])
    (.run .s ![(blk x).2, K, N, C, O, Z])
  | [], K, N, C, O, Z => by simp only [blk]; dstep
  | true :: x, K, N, C, O, Z => by
    refine Reach.trans (b := .run .sb ![x, K, N, C, O, Z]) (by dstep) ?_
    simpa [blk] using ph_sb x K N C O Z
  | false :: x, K, N, C, O, Z => by simp only [blk]; dstep

theorem ph_s : ∀ (j : ℕ) (x K C O Z : List Bool), Reach (.run .s ![x, K, List.replicate j true, C, O, Z])
    (.run .m ![skipB j x, K, [], C, O, Z])
  | 0, x, K, C, O, Z => by simp only [skipB, List.replicate_zero]; dstep
  | j + 1, x, K, C, O, Z => by
    refine Reach.trans (b := .run .sb ![x, K, List.replicate j true, C, O, Z]) (by dstep) ?_
    exact (ph_sb x K _ C O Z).trans (by simpa [skipB] using ph_s j (blk x).2 K C O Z)

theorem ph_m : ∀ (x K N C O Z : List Bool), Reach (.run .m ![x, K, N, C, O, Z])
    (.run .a0 ![(blk x).2, K, N, List.replicate (blk x).1 true ++ C, (tk (blk x).1).reverse ++ O, Z])
  | [], K, N, C, O, Z => by simp only [blk]; dstep; simp [tk]
  | true :: x, K, N, C, O, Z => by
    refine Reach.trans (b := .run .m ![x, K, N, true :: C, true :: true :: O, Z]) (by dstep) ?_
    have := ph_m x K N (true :: C) (true :: true :: O) Z
    simpa [blk, rep_cons, tk_rev] using this
  | false :: x, K, N, C, O, Z => by simp only [blk]; dstep; simp [tk]

theorem ph_u : ∀ (x K N C O Z : List Bool), Reach (.run .u ![x, K, N, C, O, Z])
    (.run .v ![(blk x).2, K, N, C, (tk (blk x).1).reverse ++ O, Z])
  | [], K, N, C, O, Z => by simp only [blk]; dstep; simp [tk]
  | true :: x, K, N, C, O, Z => by
    refine Reach.trans (b := .run .u ![x, K, N, C, true :: true :: O, Z]) (by dstep) ?_
    have := ph_u x K N C (true :: true :: O) Z
    simpa [blk, tk_rev] using this
  | false :: x, K, N, C, O, Z => by simp only [blk]; dstep; simp [tk]

theorem ph_v : ∀ (x K N C O Z : List Bool), Reach (.run .v ![x, K, N, C, O, Z])
    (.run .a0 ![(blk x).2, K, N, C, (tk (blk x).1).reverse ++ O, Z])
  | [], K, N, C, O, Z => by simp only [blk]; dstep; simp [tk]
  | true :: x, K, N, C, O, Z => by
    refine Reach.trans (b := .run .v ![x, K, N, C, true :: true :: O, Z]) (by dstep) ?_
    have := ph_v x K N C (true :: true :: O) Z
    simpa [blk, tk_rev] using this
  | false :: x, K, N, C, O, Z => by simp only [blk]; dstep; simp [tk]

theorem ph_a : ∀ (j : ℕ) (x K N O Z : List Bool), Reach (.run .a0 ![x, K, N, List.replicate j true, O, Z])
    (.run .e ![(arcsP j x).2, K, N, [], (arcsS (arcsP j x).1).reverse ++ O, Z])
  | 0, x, K, N, O, Z => by simp only [arcsP, arcsS, List.replicate_zero]; dstep
  | j + 1, x, K, N, O, Z => by
    refine Reach.trans (b := .run .u ![x, K, N, List.replicate j true, O, Z]) (by dstep) ?_
    refine (ph_u x K N _ O Z).trans ((ph_v _ K N _ _ Z).trans ?_)
    have := ph_a j (blk (blk x).2).2 K N ((tk (blk (blk x).2).1).reverse ++ (tk (blk x).1).reverse ++ O) Z
    simpa [arcsP, arcsS, List.append_assoc] using this

theorem ph_e : ∀ (j : ℕ) (x N C O Z : List Bool), Reach (.run .e ![x, List.replicate j true, N, C, O, Z])
    (.run .d ![x, [], N, C, (tk j).reverse ++ O, Z])
  | 0, x, N, C, O, Z => by simp only [List.replicate_zero]; dstep; simp [tk]
  | j + 1, x, N, C, O, Z => by
    refine Reach.trans (b := .run .e ![x, List.replicate j true, N, C, true :: true :: O, Z]) (by dstep) ?_
    simpa [tk_rev] using ph_e j x N C (true :: true :: O) Z

theorem ph_d : ∀ (x O Z : List Bool), Reach (.run .d ![x, [], [], [], O, Z]) (.run .fl ![[], [], [], [], O, Z])
  | [], O, Z => by dstep
  | b :: x, O, Z => (show Reach _ (.run .d ![x, [], [], [], O, Z]) by dstep).trans (ph_d x O Z)

theorem ph_fl : ∀ (O Z : List Bool), Reach (.run .fl ![[], [], [], [], O, Z])
    (.done ![[], [], [], [], [], O.reverse ++ Z])
  | [], Z => by dstep
  | b :: O, Z => by
    refine (show Reach _ (.run .fl ![[], [], [], [], O, b :: Z]) by dstep).trans ?_
    simpa using ph_fl O (b :: Z)

theorem run_all (w : List Bool) :
    Reach (.run .k ![w, [], [], [], [], []]) (.done ![[], [], [], [], [], streamD w]) := by
  refine (ph_k w [] [] [] [] []).trans ?_
  simp only [List.append_nil]
  refine (ph_n _ _ [] [] [] []).trans ?_
  simp only [List.append_nil]
  refine (ph_s _ _ _ [] _ []).trans ?_
  refine (ph_m _ _ [] [] _ []).trans ?_
  simp only [List.append_nil]
  refine (ph_a _ _ _ [] _ []).trans ?_
  refine (ph_e _ _ [] [] _ []).trans ?_
  refine (ph_d _ _ []).trans ?_
  have := ph_fl ((tk (blk w).1).reverse ++ ((arcsS (arcsP (blk (skipB (blk (blk w).2).1 (blk (blk w).2).2)).1
      (blk (skipB (blk (blk w).2).1 (blk (blk w).2).2)).2).1).reverse ++
      ((tk (blk (skipB (blk (blk w).2).1 (blk (blk w).2).2)).1).reverse ++ (tk (blk (blk w).2).1).reverse))) []
  convert this using 3
  simp [streamD, parseN, parseM, parseA, parseK, restM, List.append_assoc]

/-! ## Polynomial time -/

theorem upd6 (w : List Bool) : Function.update (fun _ => ([] : List Bool)) (0 : Fin 6) w = ![w, [], [], [], [], []] := by
  funext i; fin_cases i <;> rfl

theorem upd6' (w : List Bool) : Function.update (fun _ => ([] : List Bool)) (5 : Fin 6) w = ![[], [], [], [], [], w] := by
  funext i; fin_cases i <;> rfl

theorem cost_init (w : List Bool) : cost ![w, [], [], [], [], []] = 30 * w.length := by
  simp [cost, Fin.sum_univ_succ, wt]

theorem runs_time (w : List Bool) : ∃ t ≤ 30 * w.length + 26,
    Runs spec (.run .k ![w, [], [], [], [], []]) (.done ![[], [], [], [], [], streamD w]) t := by
  obtain ⟨t, ht, S', hr⟩ := halts_of_potential spec Φ dec .k ![w, [], [], [], [], []]
  obtain ⟨t', hr'⟩ := run_all w
  have e := done_unique spec hr hr'
  subst e
  refine ⟨t, ?_, hr⟩
  simp only [Φ, cost_init, off] at ht; omega

/-- **The decoder's pair stream is a polynomial-time TM2 computation on every word** (`30 |w| + 26` steps). -/
noncomputable def comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    streamD :=
  StackMachine.computable spec .k 0 5 streamD (Polynomial.C 30 * Polynomial.X + Polynomial.C 26) fun w => by
    obtain ⟨t, ht, hr⟩ := runs_time w
    refine ⟨t, by simpa using ht, ?_⟩
    rw [upd6, upd6']; exact hr

theorem comp_fin : ∀ k, Finite (comp.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

end DFC

#print axioms DFC.comp
