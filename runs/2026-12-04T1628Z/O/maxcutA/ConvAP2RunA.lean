import Closure.MaxCutAP2Machine

/-!
# O155 reader A, pass 2: phase lemmas (refill, increment, copy, emit, drain, flush)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MaxCutAP2

def Reach (c c' : Cfg (Fin 9) CQ) : Prop := ∃ t, Runs spec c c' t

theorem Reach.trans {a b c : Cfg (Fin 9) CQ} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, h1.trans h2⟩

theorem Reach.refl (a : Cfg (Fin 9) CQ) : Reach a a := ⟨0, Runs.refl _ _⟩

theorem Reach.single {a b : Cfg (Fin 9) CQ} (h : step spec a = some b) : Reach a b := ⟨1, Runs.single h⟩

macro "cs" : tactic => `(tactic| (
  apply Reach.single
  simp [step, popS, spec, P, P2, P0, nextDr, go, fuel, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [P, P2, P0])))

abbrev rep (v : ℕ) : List Bool := List.replicate v true
abbrev repF (v : ℕ) : List Bool := List.replicate v false

/-! ## Refill -/

theorem r1_run (c : Ct) (s0 s4 s5 s6 s7 s8 : List Bool) : ∀ (B Bt : List Bool) (f : ℕ),
    Reach (.run (.r1 c) ![s0, B, Bt, rep f, s4, s5, s6, s7, s8])
      (.run (.r2 c) ![s0, [], B.reverse ++ Bt, rep (f + 3 * B.length), s4, s5, s6, s7, s8])
  | [], Bt, f => by cs
  | b :: B, Bt, f => by
    refine Reach.trans (b := .run (.r1 c) ![s0, B, b :: Bt, rep (f + 3), s4, s5, s6, s7, s8]) (by cs) ?_
    have := r1_run c s0 s4 s5 s6 s7 s8 B (b :: Bt) (f + 3)
    convert this using 3 <;> simp; ring

theorem r2_run (c : Ct) (s0 s3 s4 s5 s6 s7 s8 : List Bool) : ∀ (Bt B : List Bool),
    Reach (.run (.r2 c) ![s0, B, Bt, s3, s4, s5, s6, s7, s8])
      (.run (go c) ![s0, Bt.reverse ++ B, [], s3, s4, s5, s6, s7, s8])
  | [], B => by cs
  | b :: Bt, B => by
    refine Reach.trans (b := .run (.r2 c) ![s0, b :: B, Bt, s3, s4, s5, s6, s7, s8]) (by cs) ?_
    have := r2_run c s0 s3 s4 s5 s6 s7 s8 Bt (b :: B)
    simpa using this

theorem refill (c : Ct) (s0 B s4 s5 s6 s7 s8 : List Bool) (f : ℕ) :
    Reach (.run (.r1 c) ![s0, B, [], rep f, s4, s5, s6, s7, s8])
      (.run (go c) ![s0, B, [], rep (f + 3 * B.length), s4, s5, s6, s7, s8]) := by
  have := (r1_run c s0 s4 s5 s6 s7 s8 B [] f).trans (r2_run c s0 _ s4 s5 s6 s7 s8 _ [])
  simpa using this

/-! ## Increment of `I` -/

theorem iIR_run (s0 s1 s2 s3 s5 s7 s8 : List Bool) : ∀ (t x : List Bool),
    Reach (.run .iIR ![s0, s1, s2, s3, x, s5, t, s7, s8])
      (.run .cj ![s0, s1, s2, s3, t.reverse ++ x, s5, [], s7, s8])
  | [], x => by cs
  | b :: t, x => by
    refine Reach.trans (b := .run .iIR ![s0, s1, s2, s3, b :: x, s5, t, s7, s8]) (by cs) ?_
    simpa using iIR_run s0 s1 s2 s3 s5 s7 s8 t (b :: x)

theorem incI_run (s0 s1 s2 s5 s7 s8 : List Bool) : ∀ (v : List Bool) (k f : ℕ), v.length + 1 ≤ f →
    ∃ f', f ≤ f' + v.length + 1 ∧
      Reach (.run .iIF ![s0, s1, s2, rep f, v, s5, repF k, s7, s8])
        (.run .cj ![s0, s1, s2, rep f', repF k ++ StackMachines.incL v, s5, [], s7, s8])
  | [], k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine ⟨g, by simp, ?_⟩
    refine Reach.trans (b := .run .iIW ![s0, s1, s2, rep g, [], s5, repF k, s7, s8]) (by cs) ?_
    refine Reach.trans (b := .run .iIR ![s0, s1, s2, rep g, [true], s5, repF k, s7, s8]) (by cs) ?_
    simpa [StackMachines.incL] using iIR_run s0 s1 s2 (rep g) s5 s7 s8 (repF k) [true]
  | false :: r, k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine ⟨g, by simp, ?_⟩
    refine Reach.trans (b := .run .iIW ![s0, s1, s2, rep g, false :: r, s5, repF k, s7, s8]) (by cs) ?_
    refine Reach.trans (b := .run .iIR ![s0, s1, s2, rep g, true :: r, s5, repF k, s7, s8]) (by cs) ?_
    simpa [StackMachines.incL] using iIR_run s0 s1 s2 (rep g) s5 s7 s8 (repF k) (true :: r)
  | true :: r, k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨f', hf', h⟩ := incI_run s0 s1 s2 s5 s7 s8 r (k + 1) g (by simp at hf; omega)
    refine ⟨f', by simp; omega, ?_⟩
    refine Reach.trans (b := .run .iIW ![s0, s1, s2, rep g, true :: r, s5, repF k, s7, s8]) (by cs) ?_
    refine Reach.trans (b := .run .iIF ![s0, s1, s2, rep g, r, s5, repF (k + 1), s7, s8]) (by cs) ?_
    convert h using 3
    simp [StackMachines.incL, List.replicate_succ']

/-! ## Increment of `J` -/

theorem jR_run (s0 s1 s2 s3 s4 s7 s8 : List Bool) : ∀ (t x : List Bool),
    Reach (.run .jR ![s0, s1, s2, s3, s4, x, t, s7, s8])
      (.run (.rk false) ![s0, s1, s2, s3, s4, t.reverse ++ x, [], s7, s8])
  | [], x => by cs
  | b :: t, x => by
    refine Reach.trans (b := .run .jR ![s0, s1, s2, s3, s4, b :: x, t, s7, s8]) (by cs) ?_
    simpa using jR_run s0 s1 s2 s3 s4 s7 s8 t (b :: x)

theorem incJ_run (s0 s1 s2 s4 s7 s8 : List Bool) : ∀ (v : List Bool) (k f : ℕ), v.length + 1 ≤ f →
    ∃ f', f ≤ f' + v.length + 1 ∧
      Reach (.run .jF ![s0, s1, s2, rep f, s4, v, repF k, s7, s8])
        (.run (.rk false) ![s0, s1, s2, rep f', s4, repF k ++ StackMachines.incL v, [], s7, s8])
  | [], k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine ⟨g, by simp, ?_⟩
    refine Reach.trans (b := .run .jW ![s0, s1, s2, rep g, s4, [], repF k, s7, s8]) (by cs) ?_
    refine Reach.trans (b := .run .jR ![s0, s1, s2, rep g, s4, [true], repF k, s7, s8]) (by cs) ?_
    simpa [StackMachines.incL] using jR_run s0 s1 s2 (rep g) s4 s7 s8 (repF k) [true]
  | false :: r, k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine ⟨g, by simp, ?_⟩
    refine Reach.trans (b := .run .jW ![s0, s1, s2, rep g, s4, false :: r, repF k, s7, s8]) (by cs) ?_
    refine Reach.trans (b := .run .jR ![s0, s1, s2, rep g, s4, true :: r, repF k, s7, s8]) (by cs) ?_
    simpa [StackMachines.incL] using jR_run s0 s1 s2 (rep g) s4 s7 s8 (repF k) (true :: r)
  | true :: r, k, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨f', hf', h⟩ := incJ_run s0 s1 s2 s4 s7 s8 r (k + 1) g (by simp at hf; omega)
    refine ⟨f', by simp; omega, ?_⟩
    refine Reach.trans (b := .run .jW ![s0, s1, s2, rep g, s4, true :: r, repF k, s7, s8]) (by cs) ?_
    refine Reach.trans (b := .run .jF ![s0, s1, s2, rep g, s4, r, repF (k + 1), s7, s8]) (by cs) ?_
    convert h using 3
    simp [StackMachines.incL, List.replicate_succ']

/-! ## Clear `J`, copy `I` to `J` -/

theorem cj_run (s0 s1 s2 s3 s4 s6 s7 s8 : List Bool) : ∀ x : List Bool,
    Reach (.run .cj ![s0, s1, s2, s3, s4, x, s6, s7, s8]) (.run .cpF ![s0, s1, s2, s3, s4, [], s6, s7, s8])
  | [] => by cs
  | b :: x => by
    refine Reach.trans (b := .run .cj ![s0, s1, s2, s3, s4, x, s6, s7, s8]) (by cs) ?_
    exact cj_run s0 s1 s2 s3 s4 s6 s7 s8 x

theorem cpR_run (s0 s1 s2 s3 s7 s8 : List Bool) : ∀ (t x y : List Bool),
    Reach (.run .cpR ![s0, s1, s2, s3, x, y, t, s7, s8])
      (.run .dx ![s0, s1, s2, s3, t.reverse ++ x, t.reverse ++ y, [], s7, s8])
  | [], x, y => by cs
  | b :: t, x, y => by
    refine Reach.trans (b := .run .cpR ![s0, s1, s2, s3, b :: x, b :: y, t, s7, s8]) (by cs) ?_
    simpa using cpR_run s0 s1 s2 s3 s7 s8 t (b :: x) (b :: y)

theorem cpF_run (s0 s1 s2 s5 s7 s8 : List Bool) : ∀ (v t : List Bool) (f : ℕ), v.length + 1 ≤ f →
    Reach (.run .cpF ![s0, s1, s2, rep f, v, s5, t, s7, s8])
      (.run .cpR ![s0, s1, s2, rep (f - (v.length + 1)), [], s5, v.reverse ++ t, s7, s8])
  | [], t, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run .cpW ![s0, s1, s2, rep g, [], s5, t, s7, s8]) (by cs) ?_
    simp only [List.length_nil, List.reverse_nil, List.nil_append]
    rw [show g + 1 - (0 + 1) = g by omega]
    cs
  | b :: v, t, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run .cpW ![s0, s1, s2, rep g, b :: v, s5, t, s7, s8]) (by cs) ?_
    refine Reach.trans (b := .run .cpF ![s0, s1, s2, rep g, v, s5, b :: t, s7, s8]) (by cs) ?_
    have := cpF_run s0 s1 s2 s5 s7 s8 v (b :: t) g (by simp at hf; omega)
    convert this using 3 <;> simp <;> omega

/-- Clear `J`, copy `I` to `J`: from `cj` to `dx`. -/
theorem copy_run (s0 s1 s2 s7 s8 x : List Bool) (v : List Bool) (f : ℕ) (hf : v.length + 1 ≤ f) :
    Reach (.run .cj ![s0, s1, s2, rep f, v, x, [], s7, s8])
      (.run .dx ![s0, s1, s2, rep (f - (v.length + 1)), v, v, [], s7, s8]) := by
  have h1 := cj_run s0 s1 s2 (rep f) v [] s7 s8 x
  have h2 := cpF_run s0 s1 s2 [] s7 s8 v [] f hf
  have h3 := cpR_run s0 s1 s2 (rep (f - (v.length + 1))) s7 s8 (v.reverse ++ []) [] []
  rw [List.append_nil, List.reverse_reverse, List.append_nil] at h3
  simp only [List.append_nil] at h1 h2 h3
  exact h1.trans (h2.trans h3)

/-! ## Emit `encNat I`, `encNat J` -/

/-- The doubled bits and the terminator (reader A's `encNat` on a bit list). -/
def encL (v : List Bool) : List Bool := (v.flatMap fun b => [true, b]) ++ [false]

theorem eIR_run (s0 s1 s2 s3 s5 s7 s8 : List Bool) : ∀ (t x : List Bool),
    Reach (.run .eIR ![s0, s1, s2, s3, x, s5, t, s7, s8])
      (.run .eJF ![s0, s1, s2, s3, t.reverse ++ x, s5, [], s7, s8])
  | [], x => by cs
  | b :: t, x => by
    refine Reach.trans (b := .run .eIR ![s0, s1, s2, s3, b :: x, s5, t, s7, s8]) (by cs) ?_
    simpa using eIR_run s0 s1 s2 s3 s5 s7 s8 t (b :: x)

theorem eIF_run (s0 s1 s2 s5 s8 : List Bool) : ∀ (v t o : List Bool) (f : ℕ), v.length + 1 ≤ f →
    Reach (.run .eIF ![s0, s1, s2, rep f, v, s5, t, o, s8])
      (.run .eIR ![s0, s1, s2, rep (f - (v.length + 1)), [], s5, v.reverse ++ t, (encL v).reverse ++ o, s8])
  | [], t, o, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run .eIW ![s0, s1, s2, rep g, [], s5, t, o, s8]) (by cs) ?_
    rw [show g + 1 - ([].length + 1) = g by simp, show (encL ([] : List Bool)).reverse = [false] from rfl,
      List.singleton_append]
    cs
  | b :: v, t, o, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run .eIW ![s0, s1, s2, rep g, b :: v, s5, t, o, s8]) (by cs) ?_
    refine Reach.trans (b := .run .eIF ![s0, s1, s2, rep g, v, s5, b :: t, b :: true :: o, s8]) (by cs) ?_
    have := eIF_run s0 s1 s2 s5 s8 v (b :: t) (b :: true :: o) g (by simp at hf; omega)
    convert this using 3 <;> simp [encL] <;> omega

theorem eJR_run (s0 s1 s2 s3 s4 s7 s8 : List Bool) : ∀ (t x : List Bool),
    Reach (.run .eJR ![s0, s1, s2, s3, s4, x, t, s7, s8])
      (.run .jF ![s0, s1, s2, s3, s4, t.reverse ++ x, [], s7, s8])
  | [], x => by cs
  | b :: t, x => by
    refine Reach.trans (b := .run .eJR ![s0, s1, s2, s3, s4, b :: x, t, s7, s8]) (by cs) ?_
    simpa using eJR_run s0 s1 s2 s3 s4 s7 s8 t (b :: x)

theorem eJF_run (s0 s1 s2 s4 s8 : List Bool) : ∀ (v t o : List Bool) (f : ℕ), v.length + 1 ≤ f →
    Reach (.run .eJF ![s0, s1, s2, rep f, s4, v, t, o, s8])
      (.run .eJR ![s0, s1, s2, rep (f - (v.length + 1)), s4, [], v.reverse ++ t, (encL v).reverse ++ o, s8])
  | [], t, o, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run .eJW ![s0, s1, s2, rep g, s4, [], t, o, s8]) (by cs) ?_
    rw [show g + 1 - ([].length + 1) = g by simp, show (encL ([] : List Bool)).reverse = [false] from rfl,
      List.singleton_append]
    cs
  | b :: v, t, o, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine Reach.trans (b := .run .eJW ![s0, s1, s2, rep g, s4, b :: v, t, o, s8]) (by cs) ?_
    refine Reach.trans (b := .run .eJF ![s0, s1, s2, rep g, s4, v, b :: t, b :: true :: o, s8]) (by cs) ?_
    have := eJF_run s0 s1 s2 s4 s8 v (b :: t) (b :: true :: o) g (by simp at hf; omega)
    convert this using 3 <;> simp [encL] <;> omega

/-- Emit `encL v ++ encL u` (after the `true` already pushed), restoring both counters: from `eIF` to `jF`. -/
theorem emit_run (s0 s1 s2 s8 : List Bool) (v u o : List Bool) (f : ℕ)
    (hf : v.length + 1 + (u.length + 1) ≤ f) :
    Reach (.run .eIF ![s0, s1, s2, rep f, v, u, [], o, s8])
      (.run .jF ![s0, s1, s2, rep (f - (v.length + 1) - (u.length + 1)), v, u, [],
        (encL u).reverse ++ ((encL v).reverse ++ o), s8]) := by
  have h1 := eIF_run s0 s1 s2 u s8 v [] o f (by omega)
  have h2 := eIR_run s0 s1 s2 (rep (f - (v.length + 1))) u ((encL v).reverse ++ o) s8 (v.reverse ++ []) []
  rw [List.append_nil, List.reverse_reverse, List.append_nil] at h2
  have h3 := eJF_run s0 s1 s2 v s8 u [] ((encL v).reverse ++ o) (f - (v.length + 1)) (by omega)
  have h4 := eJR_run s0 s1 s2 (rep (f - (v.length + 1) - (u.length + 1))) v
    ((encL u).reverse ++ ((encL v).reverse ++ o)) s8 (u.reverse ++ []) []
  rw [List.append_nil, List.reverse_reverse, List.append_nil] at h4
  simp only [List.append_nil] at h1 h2 h3 h4
  exact h1.trans (h2.trans (h3.trans h4))

end MaxCutAP2
