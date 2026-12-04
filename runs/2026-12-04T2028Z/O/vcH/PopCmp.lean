import Closure.StackMachines

/-!
# A count-and-compare machine (O155 reader B, `reading_vc_hardness`; run 2026-12-04T2028Z)

`popCmp c`: on any word `u`, the one-bit answer `[decide (#true(u) ≤ c · #false(u))]`, in time linear in `|u|`
(for fixed `c`). Stacks (`Fin 4`): 0 input, 1 credits (`c` tokens per `false`), 2 debts (one token per `true`),
3 output. After the scan, tokens are cancelled in pairs; whichever stack empties first decides, the other is drained.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace VCHPop

/-- The function computed. -/
def hb (c : ℕ) (u : List Bool) : Bool := decide (u.count true ≤ c * u.count false)

inductive PQ | scan | cmp | cmp2 | drT | drF | outT | outF | fin
  deriving DecidableEq

instance : Fintype PQ where
  elems := {.scan, .cmp, .cmp2, .drT, .drF, .outT, .outF, .fin}
  complete := fun x => by cases x <;> simp

@[simp] def nil4 : Fin 4 → List Bool := ![[], [], [], []]

@[simp] def spec (c : ℕ) : Spec (Fin 4) PQ where
  rd q := match q with
    | .scan => some 0
    | .cmp => some 2
    | .cmp2 => some 1
    | .drT => some 1
    | .drF => some 2
    | .outT => none
    | .outF => none
    | .fin => none
  δ q o := match q, o with
    | .scan, some false => some (.scan, ![[], List.replicate c true, [], []])
    | .scan, some true => some (.scan, ![[], [], [true], []])
    | .scan, none => some (.cmp, nil4)
    | .cmp, some _ => some (.cmp2, nil4)
    | .cmp, none => some (.drT, nil4)
    | .cmp2, some _ => some (.cmp, nil4)
    | .cmp2, none => some (.drF, nil4)
    | .drT, some _ => some (.drT, nil4)
    | .drT, none => some (.outT, nil4)
    | .drF, some _ => some (.drF, nil4)
    | .drF, none => some (.outF, nil4)
    | .outT, _ => some (.fin, ![[], [], [], [true]])
    | .outF, _ => some (.fin, ![[], [], [], [false]])
    | .fin, _ => none

/-- `n` tokens. -/
abbrev R (n : ℕ) : List Bool := List.replicate n true

theorem scan_loop (c : ℕ) : ∀ (w : List Bool) (a b : ℕ),
    Runs (spec c) (.run .scan ![w, R a, R b, []])
      (.run .scan ![[], R (c * w.count false + a), R (w.count true + b), []]) w.length
  | [], a, b => by simpa using Runs.refl (spec c) (.run .scan ![[], R a, R b, []])
  | false :: w, a, b => by
    have h1 : Runs (spec c) (.run .scan ![false :: w, R a, R b, []])
        (.run .scan ![w, R (c + a), R b, []]) 1 := by
      rw [show R (c + a) = List.replicate c true ++ R a from List.replicate_add c a true]
      apply Runs.single
      simp [step, popS, R]
      funext k; fin_cases k <;> simp
    have := h1.trans (scan_loop c w (c + a) b)
    refine Runs.cast (by convert this using 4 <;> simp [List.count_cons] <;> ring_nf) (by simp; omega)
  | true :: w, a, b => by
    have h1 : Runs (spec c) (.run .scan ![true :: w, R a, R b, []])
        (.run .scan ![w, R a, R (b + 1), []]) 1 := by
      apply Runs.single
      simp [step, popS, R, List.replicate_succ]
      funext k; fin_cases k <;> simp
    have := h1.trans (scan_loop c w a (b + 1))
    refine Runs.cast (by convert this using 4 <;> simp [List.count_cons] <;> ring_nf) (by simp; omega)

theorem scan_end (c : ℕ) (x y : ℕ) :
    Runs (spec c) (.run .scan ![[], R x, R y, []]) (.run .cmp ![[], R x, R y, []]) 1 := by
  apply Runs.single
  simp [step, popS]
  funext k; fin_cases k <;> simp

theorem cmp_le (c : ℕ) : ∀ (y x : ℕ), y ≤ x →
    Runs (spec c) (.run .cmp ![[], R x, R y, []]) (.run .drT ![[], R (x - y), [], []]) (2 * y + 1)
  | 0, x, _ => by
    apply Runs.single
    simp [step, popS]
    funext k; fin_cases k <;> simp
  | y + 1, x + 1, h => by
    have h1 : Runs (spec c) (.run .cmp ![[], R (x + 1), R (y + 1), []]) (.run .cmp ![[], R x, R y, []]) 2 := by
      have a1 : Runs (spec c) (.run .cmp ![[], R (x + 1), R (y + 1), []])
          (.run .cmp2 ![[], R (x + 1), R y, []]) 1 := by
        apply Runs.single
        simp [step, popS, R, List.replicate_succ]
        funext k; fin_cases k <;> simp
      have a2 : Runs (spec c) (.run .cmp2 ![[], R (x + 1), R y, []]) (.run .cmp ![[], R x, R y, []]) 1 := by
        apply Runs.single
        simp [step, popS, R, List.replicate_succ]
        funext k; fin_cases k <;> simp
      exact a1.trans a2
    have := h1.trans (cmp_le c y x (by omega))
    exact Runs.cast (by simpa using this) (by omega)
  | y + 1, 0, h => by omega

theorem cmp_gt (c : ℕ) : ∀ (x y : ℕ), x < y →
    Runs (spec c) (.run .cmp ![[], R x, R y, []]) (.run .drF ![[], [], R (y - x - 1), []]) (2 * x + 2)
  | 0, y + 1, _ => by
    have a1 : Runs (spec c) (.run .cmp ![[], R 0, R (y + 1), []]) (.run .cmp2 ![[], R 0, R y, []]) 1 := by
      apply Runs.single
      simp [step, popS, R, List.replicate_succ]
      funext k; fin_cases k <;> simp
    have a2 : Runs (spec c) (.run .cmp2 ![[], R 0, R y, []]) (.run .drF ![[], [], R y, []]) 1 := by
      apply Runs.single
      simp [step, popS, R]
      funext k; fin_cases k <;> simp
    exact Runs.cast (by simpa using a1.trans a2) (by omega)
  | x + 1, y + 1, h => by
    have h1 : Runs (spec c) (.run .cmp ![[], R (x + 1), R (y + 1), []]) (.run .cmp ![[], R x, R y, []]) 2 := by
      have a1 : Runs (spec c) (.run .cmp ![[], R (x + 1), R (y + 1), []])
          (.run .cmp2 ![[], R (x + 1), R y, []]) 1 := by
        apply Runs.single
        simp [step, popS, R, List.replicate_succ]
        funext k; fin_cases k <;> simp
      have a2 : Runs (spec c) (.run .cmp2 ![[], R (x + 1), R y, []]) (.run .cmp ![[], R x, R y, []]) 1 := by
        apply Runs.single
        simp [step, popS, R, List.replicate_succ]
        funext k; fin_cases k <;> simp
      exact a1.trans a2
    have := h1.trans (cmp_gt c x y (by omega))
    exact Runs.cast (by convert this using 4; (try simp); (try omega)) (by omega)
  | 0, 0, h => by omega

theorem drT_loop (c : ℕ) : ∀ z : ℕ,
    Runs (spec c) (.run .drT ![[], R z, [], []]) (.run .outT nil4) (z + 1)
  | 0 => by
    apply Runs.single
    simp [step, popS]
    funext k; fin_cases k <;> simp
  | z + 1 => by
    have a1 : Runs (spec c) (.run .drT ![[], R (z + 1), [], []]) (.run .drT ![[], R z, [], []]) 1 := by
      apply Runs.single
      simp [step, popS, R, List.replicate_succ]
      funext k; fin_cases k <;> simp
    exact Runs.cast (a1.trans (drT_loop c z)) (by omega)

theorem drF_loop (c : ℕ) : ∀ z : ℕ,
    Runs (spec c) (.run .drF ![[], [], R z, []]) (.run .outF nil4) (z + 1)
  | 0 => by
    apply Runs.single
    simp [step, popS]
    funext k; fin_cases k <;> simp
  | z + 1 => by
    have a1 : Runs (spec c) (.run .drF ![[], [], R (z + 1), []]) (.run .drF ![[], [], R z, []]) 1 := by
      apply Runs.single
      simp [step, popS, R, List.replicate_succ]
      funext k; fin_cases k <;> simp
    exact Runs.cast (a1.trans (drF_loop c z)) (by omega)

theorem out_end (c : ℕ) (b : Bool) :
    Runs (spec c) (.run (if b then .outT else .outF) nil4) (.done ![[], [], [], [b]]) 2 := by
  have a1 : Runs (spec c) (.run (if b then .outT else .outF) nil4) (.run .fin ![[], [], [], [b]]) 1 := by
    apply Runs.single
    cases b <;> (simp [step, popS]; funext k; fin_cases k <;> simp)
  have a2 : Runs (spec c) (.run .fin ![[], [], [], [b]]) (.done ![[], [], [], [b]]) 1 := by
    apply Runs.single
    simp [step, popS]
  exact a1.trans a2

theorem upd4 (w : List Bool) : Function.update (fun _ => ([] : List Bool)) (0 : Fin 4) w = ![w, [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd4' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (3 : Fin 4) w = ![[], [], [], w] := by
  funext k; fin_cases k <;> rfl

theorem runs_all (c : ℕ) (u : List Bool) : ∃ t ≤ (2 * c + 8) * (u.length + 1),
    Runs (spec c) (.run .scan ![u, [], [], []]) (.done ![[], [], [], [hb c u]]) t := by
  have hs := (scan_loop c u 0 0).trans (scan_end c _ _)
  simp only [add_zero] at hs
  set x := c * u.count false with hx
  set y := u.count true with hy
  have hxl : x ≤ c * u.length := by
    rw [hx]; exact Nat.mul_le_mul_left _ (List.count_le_length)
  have hyl : y ≤ u.length := List.count_le_length
  by_cases h : y ≤ x
  · have hr := ((hs.trans (cmp_le c y x h)).trans (drT_loop c (x - y))).trans (out_end c true)
    have hb1 : hb c u = true := by simp [hb, ← hx, ← hy, h]
    refine ⟨_, ?_, hb1 ▸ hr⟩
    have := Nat.sub_le x y
    nlinarith
  · have hr := ((hs.trans (cmp_gt c x y (by omega))).trans (drF_loop c (y - x - 1))).trans (out_end c false)
    have hb1 : hb c u = false := by simp [hb, ← hx, ← hy, h]
    refine ⟨_, ?_, hb1 ▸ hr⟩
    have : y - x - 1 ≤ y := by omega
    nlinarith

/-- **The count-and-compare machine is a polynomial-time TM2 computation.** -/
noncomputable def popCmp (c : ℕ) : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (fun u => [hb c u]) :=
  computable (spec c) .scan 0 3 (fun u => [hb c u])
    (Polynomial.C (2 * c + 8) * Polynomial.X + Polynomial.C (2 * c + 8)) fun u => by
    obtain ⟨t, ht, hr⟩ := runs_all c u
    refine ⟨t, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      push_cast; nlinarith
    · rw [upd4, upd4']; exact hr

theorem popCmp_finite (c : ℕ) : ∀ k, Finite ((popCmp c).tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)

end VCHPop

#print axioms VCHPop.popCmp
#print axioms VCHPop.popCmp_finite
