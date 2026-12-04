import Closure.MinUncut2CNFMachine
import Closure.StackMachines

/-!
# O155 reader B, graph-to-2CNF converter: phase lemmas (refill, counters, copy, comparison, emission)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MinUncut2CNF

def Reach (c c' : Cfg (Fin 12) CQ) : Prop := ∃ t, Runs spec c c' t

theorem Reach.trans {a b c : Cfg (Fin 12) CQ} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, h1.trans h2⟩

theorem Reach.refl (a : Cfg (Fin 12) CQ) : Reach a a := ⟨0, Runs.refl _ _⟩

theorem Reach.single {a b : Cfg (Fin 12) CQ} (h : step spec a = some b) : Reach a b := ⟨1, Runs.single h⟩

macro "cq" : tactic => `(tactic| (
  apply MinUncut2CNF.Reach.single
  simp [step, popS, MinUncut2CNF.spec, MinUncut2CNF.P, MinUncut2CNF.P2, MinUncut2CNF.P0, MinUncut2CNF.nextDr,
    MinUncut2CNF.go, MinUncut2CNF.fuel, MinUncut2CNF.ctr, MinUncut2CNF.eNext, MinUncut2CNF.cNext,
    List.replicate_succ]
  try (funext k; fin_cases k <;> simp [MinUncut2CNF.P, MinUncut2CNF.P2, MinUncut2CNF.P0, List.replicate_succ])))

abbrev rep (v : ℕ) : List Bool := List.replicate v true
abbrev repF (v : ℕ) : List Bool := List.replicate v false

theorem rep_add (a b : ℕ) : List.replicate 10 true ++ rep b = rep (b + 10) := by
  rw [List.replicate_append_replicate]; congr 1; omega

/-! ## Refill -/

theorem r1_run (c : Ct) (s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (B Bt : List Bool) (f : ℕ),
    Reach (.run (.r1 c) ![s0, B, Bt, rep f, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.r2 c) ![s0, [], B.reverse ++ Bt, rep (f + 10 * B.length), s4, s5, s6, s7, s8, s9, s10, s11])
  | [], Bt, f => by cq
  | b :: B, Bt, f => by
    refine Reach.trans (b := .run (.r1 c) ![s0, B, b :: Bt, rep (f + 10), s4, s5, s6, s7, s8, s9, s10, s11])
      (by cq) ?_
    have := r1_run c s0 s4 s5 s6 s7 s8 s9 s10 s11 B (b :: Bt) (f + 10)
    convert this using 3 <;> simp; ring

theorem r2_run (c : Ct) (s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) (f : ℕ) : ∀ (Bt B : List Bool),
    Reach (.run (.r2 c) ![s0, B, Bt, rep f, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (go c) ![s0, Bt.reverse ++ B, [], rep (f + 10), s4, s5, s6, s7, s8, s9, s10, s11])
  | [], B => by cq
  | b :: Bt, B => by
    refine Reach.trans (b := .run (.r2 c) ![s0, b :: B, Bt, rep f, s4, s5, s6, s7, s8, s9, s10, s11]) (by cq) ?_
    have := r2_run c s0 s4 s5 s6 s7 s8 s9 s10 s11 f Bt (b :: B)
    simpa using this

theorem refill (c : Ct) (s0 B s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) (f : ℕ) :
    Reach (.run (.r1 c) ![s0, B, [], rep f, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (go c) ![s0, B, [], rep (f + 10 * B.length + 10), s4, s5, s6, s7, s8, s9, s10, s11]) := by
  have := (r1_run c s0 s4 s5 s6 s7 s8 s9 s10 s11 B [] f).trans
    (r2_run c s0 s4 s5 s6 s7 s8 s9 s10 s11 _ _ [])
  simpa using this

/-! ## Increment of `J` (then the comparison of mode `md`) -/

theorem jR_run (md : Bool) (s0 s1 s2 s3 s4 s7 s8 s9 s10 s11 : List Bool) : ∀ (t x : List Bool),
    Reach (.run (.jR md) ![s0, s1, s2, s3, s4, x, t, s7, s8, s9, s10, s11])
      (.run (.qF md) ![s0, s1, s2, s3, s4, t.reverse ++ x, [], s7, s8, s9, s10, s11])
  | [], x => by cq
  | b :: t, x => by
    refine Reach.trans (b := .run (.jR md) ![s0, s1, s2, s3, s4, b :: x, t, s7, s8, s9, s10, s11]) (by cq) ?_
    simpa using jR_run md s0 s1 s2 s3 s4 s7 s8 s9 s10 s11 t (b :: x)

theorem incJ_run (md : Bool) (s0 s1 s2 s4 s7 s8 s9 s10 s11 : List Bool) : ∀ (v : List Bool) (k f : ℕ),
    v.length + 1 ≤ f →
    ∃ f', f ≤ f' + v.length + 1 ∧
      Reach (.run (.jF md) ![s0, s1, s2, rep f, s4, v, repF k, s7, s8, s9, s10, s11])
        (.run (.qF md) ![s0, s1, s2, rep f', s4, repF k ++ StackMachines.incL v, [], s7, s8, s9, s10, s11])
  | [], k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine ⟨g, by simp, ?_⟩
    refine Reach.trans (b := .run (.jW md) ![s0, s1, s2, rep g, s4, [], repF k, s7, s8, s9, s10, s11]) (by cq) ?_
    refine Reach.trans (b := .run (.jR md) ![s0, s1, s2, rep g, s4, [true], repF k, s7, s8, s9, s10, s11])
      (by cq) ?_
    simpa [StackMachines.incL] using jR_run md s0 s1 s2 (rep g) s4 s7 s8 s9 s10 s11 (repF k) [true]
  | false :: r, k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine ⟨g, by simp, ?_⟩
    refine Reach.trans (b := .run (.jW md) ![s0, s1, s2, rep g, s4, false :: r, repF k, s7, s8, s9, s10, s11])
      (by cq) ?_
    refine Reach.trans (b := .run (.jR md) ![s0, s1, s2, rep g, s4, true :: r, repF k, s7, s8, s9, s10, s11])
      (by cq) ?_
    simpa [StackMachines.incL] using jR_run md s0 s1 s2 (rep g) s4 s7 s8 s9 s10 s11 (repF k) (true :: r)
  | true :: r, k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨f', hf', h⟩ := incJ_run md s0 s1 s2 s4 s7 s8 s9 s10 s11 r (k + 1) g (by simp at hf; omega)
    refine ⟨f', by simp; omega, ?_⟩
    refine Reach.trans (b := .run (.jW md) ![s0, s1, s2, rep g, s4, true :: r, repF k, s7, s8, s9, s10, s11])
      (by cq) ?_
    refine Reach.trans (b := .run (.jF md) ![s0, s1, s2, rep g, s4, r, repF (k + 1), s7, s8, s9, s10, s11])
      (by cq) ?_
    convert h using 3
    simp [StackMachines.incL, List.replicate_succ']

/-! ## Increment of `I` (then clear `J`) -/

theorem iIR_run (s0 s1 s2 s3 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (t x : List Bool),
    Reach (.run .iIR ![s0, s1, s2, s3, x, s5, t, s7, s8, s9, s10, s11])
      (.run .cj ![s0, s1, s2, s3, t.reverse ++ x, s5, [], s7, s8, s9, s10, s11])
  | [], x => by cq
  | b :: t, x => by
    refine Reach.trans (b := .run .iIR ![s0, s1, s2, s3, b :: x, s5, t, s7, s8, s9, s10, s11]) (by cq) ?_
    simpa using iIR_run s0 s1 s2 s3 s5 s7 s8 s9 s10 s11 t (b :: x)

theorem incI_run (s0 s1 s2 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (v : List Bool) (k f : ℕ), v.length + 1 ≤ f →
    ∃ f', f ≤ f' + v.length + 1 ∧
      Reach (.run .iIF ![s0, s1, s2, rep f, v, s5, repF k, s7, s8, s9, s10, s11])
        (.run .cj ![s0, s1, s2, rep f', repF k ++ StackMachines.incL v, s5, [], s7, s8, s9, s10, s11])
  | [], k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine ⟨g, by simp, ?_⟩
    refine Reach.trans (b := .run .iIW ![s0, s1, s2, rep g, [], s5, repF k, s7, s8, s9, s10, s11]) (by cq) ?_
    refine Reach.trans (b := .run .iIR ![s0, s1, s2, rep g, [true], s5, repF k, s7, s8, s9, s10, s11]) (by cq) ?_
    simpa [StackMachines.incL] using iIR_run s0 s1 s2 (rep g) s5 s7 s8 s9 s10 s11 (repF k) [true]
  | false :: r, k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine ⟨g, by simp, ?_⟩
    refine Reach.trans (b := .run .iIW ![s0, s1, s2, rep g, false :: r, s5, repF k, s7, s8, s9, s10, s11])
      (by cq) ?_
    refine Reach.trans (b := .run .iIR ![s0, s1, s2, rep g, true :: r, s5, repF k, s7, s8, s9, s10, s11])
      (by cq) ?_
    simpa [StackMachines.incL] using iIR_run s0 s1 s2 (rep g) s5 s7 s8 s9 s10 s11 (repF k) (true :: r)
  | true :: r, k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨f', hf', h⟩ := incI_run s0 s1 s2 s5 s7 s8 s9 s10 s11 r (k + 1) g (by simp at hf; omega)
    refine ⟨f', by simp; omega, ?_⟩
    refine Reach.trans (b := .run .iIW ![s0, s1, s2, rep g, true :: r, s5, repF k, s7, s8, s9, s10, s11])
      (by cq) ?_
    refine Reach.trans (b := .run .iIF ![s0, s1, s2, rep g, r, s5, repF (k + 1), s7, s8, s9, s10, s11]) (by cq) ?_
    convert h using 3
    simp [StackMachines.incL, List.replicate_succ']

/-! ## Clear `J`, copy `I` to `J` (then the row start's increment of `J`) -/

theorem cj_run (s0 s1 s2 s3 s4 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ x : List Bool,
    Reach (.run .cj ![s0, s1, s2, s3, s4, x, s6, s7, s8, s9, s10, s11])
      (.run .cpF ![s0, s1, s2, s3, s4, [], s6, s7, s8, s9, s10, s11])
  | [] => by cq
  | b :: x => by
    refine Reach.trans (b := .run .cj ![s0, s1, s2, s3, s4, x, s6, s7, s8, s9, s10, s11]) (by cq) ?_
    exact cj_run s0 s1 s2 s3 s4 s6 s7 s8 s9 s10 s11 x

theorem cpR_run (s0 s1 s2 s3 s7 s8 s9 s10 s11 : List Bool) : ∀ (t x y : List Bool),
    Reach (.run .cpR ![s0, s1, s2, s3, x, y, t, s7, s8, s9, s10, s11])
      (.run (.jF true) ![s0, s1, s2, s3, t.reverse ++ x, t.reverse ++ y, [], s7, s8, s9, s10, s11])
  | [], x, y => by cq
  | b :: t, x, y => by
    refine Reach.trans (b := .run .cpR ![s0, s1, s2, s3, b :: x, b :: y, t, s7, s8, s9, s10, s11]) (by cq) ?_
    simpa using cpR_run s0 s1 s2 s3 s7 s8 s9 s10 s11 t (b :: x) (b :: y)

theorem cpF_run (s0 s1 s2 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (v t : List Bool) (f : ℕ), v.length + 1 ≤ f →
    Reach (.run .cpF ![s0, s1, s2, rep f, v, s5, t, s7, s8, s9, s10, s11])
      (.run .cpR ![s0, s1, s2, rep (f - (v.length + 1)), [], s5, v.reverse ++ t, s7, s8, s9, s10, s11])
  | [], t, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run .cpW ![s0, s1, s2, rep g, [], s5, t, s7, s8, s9, s10, s11]) (by cq) ?_
    simp only [List.length_nil, List.reverse_nil, List.nil_append]
    rw [show g + 1 - (0 + 1) = g by omega]
    cq
  | b :: v, t, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run .cpW ![s0, s1, s2, rep g, b :: v, s5, t, s7, s8, s9, s10, s11]) (by cq) ?_
    refine Reach.trans (b := .run .cpF ![s0, s1, s2, rep g, v, s5, b :: t, s7, s8, s9, s10, s11]) (by cq) ?_
    have := cpF_run s0 s1 s2 s5 s7 s8 s9 s10 s11 v (b :: t) g (by simp at hf; omega)
    convert this using 3 <;> simp <;> omega

/-- Clear `J`, copy `I` to `J`: from `cj` to `jF true`. -/
theorem copy_run (s0 s1 s2 s7 s8 s9 s10 s11 x : List Bool) (v : List Bool) (f : ℕ) (hf : v.length + 1 ≤ f) :
    Reach (.run .cj ![s0, s1, s2, rep f, v, x, [], s7, s8, s9, s10, s11])
      (.run (.jF true) ![s0, s1, s2, rep (f - (v.length + 1)), v, v, [], s7, s8, s9, s10, s11]) := by
  have h1 := cj_run s0 s1 s2 (rep f) v [] s7 s8 s9 s10 s11 x
  have h2 := cpF_run s0 s1 s2 [] s7 s8 s9 s10 s11 v [] f hf
  have h3 := cpR_run s0 s1 s2 (rep (f - (v.length + 1))) s7 s8 s9 s10 s11 (v.reverse ++ []) [] []
  rw [List.append_nil, List.reverse_reverse, List.append_nil] at h3
  simp only [List.append_nil] at h1 h2 h3
  exact h1.trans (h2.trans h3)

/-! ## Comparison of `J` with `N` -/

theorem rT_run (md e : Bool) (s0 s1 s2 s3 s4 s7 s8 s9 s10 s11 : List Bool) : ∀ (t x : List Bool),
    Reach (.run (.rT md e) ![s0, s1, s2, s3, s4, x, t, s7, s8, s9, s10, s11])
      (.run (.rT2 md e) ![s0, s1, s2, s3, s4, t.reverse ++ x, [], s7, s8, s9, s10, s11])
  | [], x => by cq
  | b :: t, x => by
    refine Reach.trans (b := .run (.rT md e) ![s0, s1, s2, s3, s4, b :: x, t, s7, s8, s9, s10, s11]) (by cq) ?_
    simpa using rT_run md e s0 s1 s2 s3 s4 s7 s8 s9 s10 s11 t (b :: x)

theorem rT2_run (md e : Bool) (s0 s1 s2 s3 s4 s5 s6 s9 s10 s11 : List Bool) : ∀ (t x : List Bool),
    Reach (.run (.rT2 md e) ![s0, s1, s2, s3, s4, s5, s6, x, t, s9, s10, s11])
      (.run (cNext md e) ![s0, s1, s2, s3, s4, s5, s6, t.reverse ++ x, [], s9, s10, s11])
  | [], x => by cq
  | b :: t, x => by
    refine Reach.trans (b := .run (.rT2 md e) ![s0, s1, s2, s3, s4, s5, s6, b :: x, t, s9, s10, s11]) (by cq) ?_
    simpa using rT2_run md e s0 s1 s2 s3 s4 s5 s6 s9 s10 s11 t (b :: x)

theorem qF_loop (md : Bool) (s0 s1 s2 s4 s9 s10 s11 : List Bool) : ∀ (v nb tJ tN : List Bool) (f : ℕ),
    v.length + 1 ≤ f →
    ∃ f' jr nr tJ' tN', f ≤ f' + (v.length + 1) ∧ tJ'.reverse ++ jr = tJ.reverse ++ v ∧
      tN'.reverse ++ nr = tN.reverse ++ nb ∧
      Reach (.run (.qF md) ![s0, s1, s2, rep f, s4, v, tJ, nb, tN, s9, s10, s11])
        (.run (.rT md (decide (v = nb))) ![s0, s1, s2, rep f', s4, jr, tJ', nr, tN', s9, s10, s11])
  | [], nb, tJ, tN, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    rcases nb with _ | ⟨b, nb⟩
    · refine ⟨g, [], [], tJ, tN, by simp, by simp, by simp, ?_⟩
      refine Reach.trans (b := .run (.qJ md) ![s0, s1, s2, rep g, s4, [], tJ, [], tN, s9, s10, s11]) (by cq) ?_
      refine Reach.trans (b := .run (.qE md) ![s0, s1, s2, rep g, s4, [], tJ, [], tN, s9, s10, s11]) (by cq) ?_
      cq
    · refine ⟨g, [], nb, tJ, b :: tN, by simp, by simp, by simp, ?_⟩
      refine Reach.trans (b := .run (.qJ md) ![s0, s1, s2, rep g, s4, [], tJ, b :: nb, tN, s9, s10, s11]) (by cq) ?_
      refine Reach.trans (b := .run (.qE md) ![s0, s1, s2, rep g, s4, [], tJ, b :: nb, tN, s9, s10, s11])
        (by cq) ?_
      cq
  | a :: v, nb, tJ, tN, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have h1 : Reach (.run (.qF md) ![s0, s1, s2, rep (g + 1), s4, a :: v, tJ, nb, tN, s9, s10, s11])
        (.run (.qN md a) ![s0, s1, s2, rep g, s4, v, a :: tJ, nb, tN, s9, s10, s11]) :=
      Reach.trans (b := .run (.qJ md) ![s0, s1, s2, rep g, s4, a :: v, tJ, nb, tN, s9, s10, s11]) (by cq) (by cq)
    rcases nb with _ | ⟨b, nb⟩
    · refine ⟨g, v, [], a :: tJ, tN, by simp, by simp, by simp, h1.trans ?_⟩
      cq
    · by_cases hab : a = b
      · subst hab
        obtain ⟨f', jr, nr, tJ', tN', hf', e1, e2, h⟩ :=
          qF_loop md s0 s1 s2 s4 s9 s10 s11 v nb (a :: tJ) (a :: tN) g (by simp at hf; omega)
        refine ⟨f', jr, nr, tJ', tN', by simp; omega, by simp [e1], by simp [e2], h1.trans ?_⟩
        refine Reach.trans (b := .run (.qF md) ![s0, s1, s2, rep g, s4, v, a :: tJ, nb, a :: tN, s9, s10, s11])
          (by cq) ?_
        simpa using h
      · refine ⟨g, v, nb, a :: tJ, b :: tN, by simp, by simp, by simp, h1.trans ?_⟩
        have : decide (a :: v = b :: nb) = false := by simp [hab]
        rw [this]
        apply Reach.single
        cases a <;> cases b <;> simp_all [step, popS, spec, P] <;> (funext k; fin_cases k <;> simp [P])

/-- **Comparison**: from `qF md` to `cNext md (v = nb)`, `J` and `N` restored. -/
theorem compare_run (md : Bool) (s0 s1 s2 s4 s9 s10 s11 : List Bool) (v nb : List Bool) (f : ℕ)
    (hf : v.length + 1 ≤ f) :
    ∃ f', f ≤ f' + (v.length + 1) ∧
      Reach (.run (.qF md) ![s0, s1, s2, rep f, s4, v, [], nb, [], s9, s10, s11])
        (.run (cNext md (decide (v = nb))) ![s0, s1, s2, rep f', s4, v, [], nb, [], s9, s10, s11]) := by
  obtain ⟨f', jr, nr, tJ', tN', hf', e1, e2, h⟩ := qF_loop md s0 s1 s2 s4 s9 s10 s11 v nb [] [] f hf
  refine ⟨f', hf', h.trans ?_⟩
  have h2 := rT_run md (decide (v = nb)) s0 s1 s2 (rep f') s4 nr tN' s9 s10 s11 tJ' jr
  have h3 := rT2_run md (decide (v = nb)) s0 s1 s2 (rep f') s4 (tJ'.reverse ++ jr) [] s9 s10 s11 tN' nr
  simp only [List.reverse_nil, List.nil_append] at e1 e2
  rw [e1] at h2 h3; rw [e2] at h3
  exact h2.trans h3

/-! ## Emission of a counter -/

/-- Reader B's `encNat` on a bit list: doubled bits, then `[true, false]`. -/
def encB (v : List Bool) : List Bool := (v.flatMap fun b => [b, b]) ++ [true, false]

theorem eW_loopI (p : Fin 4) (hp : ctr p = 4) (s0 s1 s2 s5 s7 s8 s9 s11 : List Bool) :
    ∀ (v t o : List Bool) (f : ℕ), v.length + 1 ≤ f →
    Reach (.run (.eF p) ![s0, s1, s2, rep f, v, s5, t, s7, s8, s9, o, s11])
      (.run (.eR p) ![s0, s1, s2, rep (f - (v.length + 1)), [], s5, v.reverse ++ t, s7, s8, s9,
        (encB v).reverse ++ o, s11])
  | [], t, o, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run (.eW p) ![s0, s1, s2, rep g, [], s5, t, s7, s8, s9, o, s11]) (by cq) ?_
    rw [show g + 1 - ([].length + 1) = g by simp]
    apply Reach.single
    simp [step, popS, spec, hp, P, encB]
    funext k; fin_cases k <;> simp [P]
  | b :: v, t, o, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run (.eW p) ![s0, s1, s2, rep g, b :: v, s5, t, s7, s8, s9, o, s11]) (by cq) ?_
    refine Reach.trans (b := .run (.eF p) ![s0, s1, s2, rep g, v, s5, b :: t, s7, s8, s9, b :: b :: o, s11]) ?_ ?_
    · apply Reach.single
      simp [step, popS, spec, hp, P2]
      funext k; fin_cases k <;> simp [P2]
    have := eW_loopI p hp s0 s1 s2 s5 s7 s8 s9 s11 v (b :: t) (b :: b :: o) g (by simp at hf; omega)
    convert this using 3 <;> simp [encB] <;> omega

theorem eW_loopJ (p : Fin 4) (hp : ctr p = 5) (s0 s1 s2 s4 s7 s8 s9 s11 : List Bool) :
    ∀ (v t o : List Bool) (f : ℕ), v.length + 1 ≤ f →
    Reach (.run (.eF p) ![s0, s1, s2, rep f, s4, v, t, s7, s8, s9, o, s11])
      (.run (.eR p) ![s0, s1, s2, rep (f - (v.length + 1)), s4, [], v.reverse ++ t, s7, s8, s9,
        (encB v).reverse ++ o, s11])
  | [], t, o, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run (.eW p) ![s0, s1, s2, rep g, s4, [], t, s7, s8, s9, o, s11]) (by cq) ?_
    rw [show g + 1 - ([].length + 1) = g by simp]
    apply Reach.single
    simp [step, popS, spec, hp, P, encB]
    funext k; fin_cases k <;> simp [P]
  | b :: v, t, o, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run (.eW p) ![s0, s1, s2, rep g, s4, b :: v, t, s7, s8, s9, o, s11]) (by cq) ?_
    refine Reach.trans (b := .run (.eF p) ![s0, s1, s2, rep g, s4, v, b :: t, s7, s8, s9, b :: b :: o, s11]) ?_ ?_
    · apply Reach.single
      simp [step, popS, spec, hp, P2]
      funext k; fin_cases k <;> simp [P2]
    have := eW_loopJ p hp s0 s1 s2 s4 s7 s8 s9 s11 v (b :: t) (b :: b :: o) g (by simp at hf; omega)
    convert this using 3 <;> simp [encB] <;> omega

theorem eR_loopI (p : Fin 4) (hp : ctr p = 4) (s0 s1 s2 s3 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (t x : List Bool),
    Reach (.run (.eR p) ![s0, s1, s2, s3, x, s5, t, s7, s8, s9, s10, s11])
      (.run (.eR p) ![s0, s1, s2, s3, t.reverse ++ x, s5, [], s7, s8, s9, s10, s11])
  | [], x => Reach.refl _
  | b :: t, x => by
    refine Reach.trans (b := .run (.eR p) ![s0, s1, s2, s3, b :: x, s5, t, s7, s8, s9, s10, s11]) ?_ ?_
    · apply Reach.single
      simp [step, popS, spec, hp, P]
      funext k; fin_cases k <;> simp [P]
    simpa using eR_loopI p hp s0 s1 s2 s3 s5 s7 s8 s9 s10 s11 t (b :: x)

theorem eR_loopJ (p : Fin 4) (hp : ctr p = 5) (s0 s1 s2 s3 s4 s7 s8 s9 s10 s11 : List Bool) : ∀ (t x : List Bool),
    Reach (.run (.eR p) ![s0, s1, s2, s3, s4, x, t, s7, s8, s9, s10, s11])
      (.run (.eR p) ![s0, s1, s2, s3, s4, t.reverse ++ x, [], s7, s8, s9, s10, s11])
  | [], x => Reach.refl _
  | b :: t, x => by
    refine Reach.trans (b := .run (.eR p) ![s0, s1, s2, s3, s4, b :: x, t, s7, s8, s9, s10, s11]) ?_ ?_
    · apply Reach.single
      simp [step, popS, spec, hp, P]
      funext k; fin_cases k <;> simp [P]
    simpa using eR_loopJ p hp s0 s1 s2 s3 s4 s7 s8 s9 s10 s11 t (b :: x)

/-- The four literals of an edge, as output (the first sign is pushed by `tk`). -/
def edgeOut (u v : List Bool) : List Bool :=
  true :: (encB u ++ (true :: (encB v ++ (false :: (encB u ++ (false :: encB v))))))

/-- **Emission of the four literals**: from `eF 0` (after the first sign) to `jF false`. -/
theorem emit_run (s0 s1 s2 s7 s8 s9 s11 : List Bool) (u v o : List Bool) (f : ℕ)
    (hf : 2 * (u.length + 1) + 2 * (v.length + 1) ≤ f) :
    Reach (.run (.eF 0) ![s0, s1, s2, rep f, u, v, [], s7, s8, s9, true :: o, s11])
      (.run (.jF false) ![s0, s1, s2, rep (f - 2 * (u.length + 1) - 2 * (v.length + 1)), u, v, [], s7, s8, s9,
        (edgeOut u v).reverse ++ o, s11]) := by
  have a0 := eW_loopI 0 rfl s0 s1 s2 v s7 s8 s9 s11 u [] (true :: o) f (by omega)
  have b0 := eR_loopI 0 rfl s0 s1 s2 (rep (f - (u.length + 1))) v s7 s8 s9 ((encB u).reverse ++ true :: o) s11
    (u.reverse ++ []) []
  have c0 : Reach (.run (.eR 0) ![s0, s1, s2, rep (f - (u.length + 1)), u, v, [], s7, s8, s9,
      (encB u).reverse ++ true :: o, s11])
      (.run (.eF 1) ![s0, s1, s2, rep (f - (u.length + 1)), u, v, [], s7, s8, s9,
      true :: ((encB u).reverse ++ true :: o), s11]) := by cq
  have a1 := eW_loopJ 1 rfl s0 s1 s2 u s7 s8 s9 s11 v [] (true :: ((encB u).reverse ++ true :: o))
    (f - (u.length + 1)) (by omega)
  have b1 := eR_loopJ 1 rfl s0 s1 s2 (rep (f - (u.length + 1) - (v.length + 1))) u s7 s8 s9
    ((encB v).reverse ++ true :: ((encB u).reverse ++ true :: o)) s11 (v.reverse ++ []) []
  have c1 : Reach (.run (.eR 1) ![s0, s1, s2, rep (f - (u.length + 1) - (v.length + 1)), u, v, [], s7, s8, s9,
      (encB v).reverse ++ true :: ((encB u).reverse ++ true :: o), s11])
      (.run (.eF 2) ![s0, s1, s2, rep (f - (u.length + 1) - (v.length + 1)), u, v, [], s7, s8, s9,
      false :: ((encB v).reverse ++ true :: ((encB u).reverse ++ true :: o)), s11]) := by cq
  have a2 := eW_loopI 2 rfl s0 s1 s2 v s7 s8 s9 s11 u []
    (false :: ((encB v).reverse ++ true :: ((encB u).reverse ++ true :: o)))
    (f - (u.length + 1) - (v.length + 1)) (by omega)
  have b2 := eR_loopI 2 rfl s0 s1 s2 (rep (f - (u.length + 1) - (v.length + 1) - (u.length + 1))) v s7 s8 s9
    ((encB u).reverse ++ false :: ((encB v).reverse ++ true :: ((encB u).reverse ++ true :: o))) s11
    (u.reverse ++ []) []
  have c2 : Reach (.run (.eR 2) ![s0, s1, s2, rep (f - (u.length + 1) - (v.length + 1) - (u.length + 1)), u, v, [],
      s7, s8, s9, (encB u).reverse ++ false :: ((encB v).reverse ++ true :: ((encB u).reverse ++ true :: o)), s11])
      (.run (.eF 3) ![s0, s1, s2, rep (f - (u.length + 1) - (v.length + 1) - (u.length + 1)), u, v, [], s7, s8, s9,
      false :: ((encB u).reverse ++ false :: ((encB v).reverse ++ true :: ((encB u).reverse ++ true :: o))),
      s11]) := by cq
  have a3 := eW_loopJ 3 rfl s0 s1 s2 u s7 s8 s9 s11 v []
    (false :: ((encB u).reverse ++ false :: ((encB v).reverse ++ true :: ((encB u).reverse ++ true :: o))))
    (f - (u.length + 1) - (v.length + 1) - (u.length + 1)) (by omega)
  have b3 := eR_loopJ 3 rfl s0 s1 s2
    (rep (f - (u.length + 1) - (v.length + 1) - (u.length + 1) - (v.length + 1))) u s7 s8 s9
    ((encB v).reverse ++ false :: ((encB u).reverse ++ false :: ((encB v).reverse ++ true ::
      ((encB u).reverse ++ true :: o)))) s11 (v.reverse ++ []) []
  have c3 : Reach (.run (.eR 3) ![s0, s1, s2,
      rep (f - (u.length + 1) - (v.length + 1) - (u.length + 1) - (v.length + 1)), u, v, [], s7, s8, s9,
      (encB v).reverse ++ false :: ((encB u).reverse ++ false :: ((encB v).reverse ++ true ::
        ((encB u).reverse ++ true :: o))), s11])
      (.run (.jF false) ![s0, s1, s2,
      rep (f - (u.length + 1) - (v.length + 1) - (u.length + 1) - (v.length + 1)), u, v, [], s7, s8, s9,
      (encB v).reverse ++ false :: ((encB u).reverse ++ false :: ((encB v).reverse ++ true ::
        ((encB u).reverse ++ true :: o))), s11]) := by cq
  simp only [List.append_nil, List.reverse_reverse] at a0 b0 a1 b1 a2 b2 a3 b3
  have := a0.trans (b0.trans (c0.trans (a1.trans (b1.trans (c1.trans (a2.trans (b2.trans (c2.trans
    (a3.trans (b3.trans c3))))))))))
  convert this using 3
  all_goals first | (simp [edgeOut]; done) | (congr 1; omega) | (simp [edgeOut]; omega) | (trace_state; simp [edgeOut])

end MinUncut2CNF
