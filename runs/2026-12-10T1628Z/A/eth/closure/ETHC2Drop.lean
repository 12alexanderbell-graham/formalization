import Closure.StackMachines

/-!
# Output machine for reader C's Theorem 2 closure: drop the last four bits (run 2026-12-10T1628Z)

`dropTM` maps `u ++ v` with `|v| = 4` to `u` within `2|u| + 10` steps (3 Bool stacks: input,
reversed copy, output). With `ClosureETH.binary_take` it turns the frozen `binary (n+4) c` into
`binary n c`.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ETHC2Drop

inductive DQ | rd | d (j : Fin 4) | fl
  deriving DecidableEq, Fintype

@[simp] def nil3 : Fin 3 → List Bool := ![[], [], []]

@[simp] def dspec : Spec (Fin 3) DQ where
  rd q := match q with
    | .rd => some 0
    | .fl => some 1
    | _ => some 1
  δ q o := match q, o with
    | .rd, some b => some (.rd, ![[], [b], []])
    | .rd, none => some (.d 0, nil3)
    | .d j, _ => if j = 3 then some (.fl, nil3) else some (.d (j + 1), nil3)
    | .fl, some b => some (.fl, ![[], [], [b]])
    | .fl, none => none

theorem rd_loop : ∀ (w acc : List Bool),
    Runs dspec (.run .rd ![w, acc, []]) (.run .rd ![[], w.reverse ++ acc, []]) w.length
  | [], acc => by simpa using Runs.refl dspec (.run .rd ![[], acc, []])
  | b :: w, acc => by
    have h1 : Runs dspec (.run .rd ![b :: w, acc, []]) (.run .rd ![w, b :: acc, []]) 1 := by
      sm_step
    have := h1.trans (rd_loop w (b :: acc))
    simpa [Nat.add_comm] using this

theorem fl_loop : ∀ (R O : List Bool),
    Runs dspec (.run .fl ![[], R, O]) (.done ![[], [], R.reverse ++ O]) (R.length + 1)
  | [], O => by
    apply Runs.single
    simp [step, popS]
    try (funext k; fin_cases k <;> simp)
  | x :: R, O => by
    have h : Runs dspec (.run .fl ![[], x :: R, O]) (.run .fl ![[], R, x :: O]) 1 := by
      sm_step
    have h' := fl_loop R (x :: O)
    have e : R.reverse ++ x :: O = (x :: R).reverse ++ O := by simp
    rw [e] at h'
    exact (h.trans h').cast (by simp only [List.length_cons]; omega)

theorem drop_runs (u : List Bool) (a b c d : Bool) :
    Runs dspec (.run .rd ![u ++ [a, b, c, d], [], []]) (.done ![[], [], u])
      (2 * u.length + 10) := by
  have h1 := rd_loop (u ++ [a, b, c, d]) []
  have e : (u ++ [a, b, c, d]).reverse ++ [] = d :: c :: b :: a :: u.reverse := by simp
  rw [e] at h1
  have h2 : Runs dspec (.run .rd ![[], d :: c :: b :: a :: u.reverse, []])
      (.run (.d 0) ![[], d :: c :: b :: a :: u.reverse, []]) 1 := by sm_step
  have h3 : Runs dspec (.run (.d 0) ![[], d :: c :: b :: a :: u.reverse, []])
      (.run (.d 1) ![[], c :: b :: a :: u.reverse, []]) 1 := by sm_step
  have h4 : Runs dspec (.run (.d 1) ![[], c :: b :: a :: u.reverse, []])
      (.run (.d 2) ![[], b :: a :: u.reverse, []]) 1 := by sm_step
  have h5 : Runs dspec (.run (.d 2) ![[], b :: a :: u.reverse, []])
      (.run (.d 3) ![[], a :: u.reverse, []]) 1 := by sm_step
  have h6 : Runs dspec (.run (.d 3) ![[], a :: u.reverse, []])
      (.run .fl ![[], u.reverse, []]) 1 := by sm_step
  have h7 := fl_loop u.reverse []
  rw [List.reverse_reverse, List.append_nil] at h7
  exact ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).cast
    (by simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]; omega)

/-- The drop machine. -/
noncomputable abbrev dropTM : Turing.FinTM2 := StackMachine.tm dspec .rd 0 2

/-- **Drop the last four bits.** -/
theorem dropTM_outputs (u v : List Bool) (hv : v.length = 4) :
    Nonempty (Turing.TM2OutputsInTime dropTM (u ++ v) (some u) (2 * u.length + 10)) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, v = [a, b, c, d] := by
    match v, hv with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  refine ⟨⟨⟨2 * u.length + 10, ?_⟩, le_rfl⟩⟩
  show _ = some (Turing.haltList dropTM u)
  rw [init_eq, halt_eq, upd3, upd3']
  exact (tm2_iter dspec _ _).trans (congrArg (Option.map emb) (drop_runs u a b c d))

end ETHC2Drop
