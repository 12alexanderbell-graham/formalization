import Mathlib

/-!
# Stack machines over any finite alphabet (run 2026-12-10T2028Z, general tool; A3 readers A and B)

`runs/2026-12-04T0228Z/tm2/StackMachine.lean` compiles pure step functions over **Bool** stacks to
Mathlib's `FinTM2`. Readers who choose an input alphabet other than `Bool` (A3 readers A and B: 6 and
4 symbols) need machines that read those symbols. This file is the same construction with every stack
over one finite alphabet `Γ` (`Fintype`, `DecidableEq`): in state `q` the machine pops at most one
symbol from stack `rd q`, then `δ q o` halts or gives the next state and a constant list pushed on
every stack. One TM2 step per machine step.

The TM2 program dispatches on the popped symbol by a chain of `branch`es over `Finset.univ.toList`.

Also:
* `outputs`: a `Runs` from the input configuration to the halted output configuration is a
  `TM2OutputsInTime` of the compiled machine (no `init_eq`/`halt_eq` work at the use site);
* `idTM α`: a one-step machine over any finite alphabet `α` that outputs its input, with
  `idTM_outputs`. Composed in front (`TM2Compose.comp (idTM α) M c`), it makes a machine whose input
  stack alphabet is exactly `α` (a reading's `tm.Γ tm.k₀ ≃ Sym`), while `M` works over a larger `Γ`
  through the letter map `c : α → Γ`.
-/

open Turing

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace StackMachineG

variable {K : Type} [Fintype K] [DecidableEq K] {Q : Type} {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- A stack machine over the alphabet `Γ`. -/
structure Spec (K Q Γ : Type) where
  rd : Q → Option K
  δ : Q → Option Γ → Option (Q × (K → List Γ))

/-- Configurations: running in a state, or halted. -/
inductive Cfg (K Q Γ : Type)
  | run (q : Q) (S : K → List Γ)
  | done (S : K → List Γ)

/-- Pop from the stack the state reads (if any). -/
def popS (M : Spec K Q Γ) (q : Q) (S : K → List Γ) : Option Γ × (K → List Γ) :=
  match M.rd q with
  | none => (none, S)
  | some k => ((S k).head?, Function.update S k (S k).tail)

/-- One step. -/
def step (M : Spec K Q Γ) : Cfg K Q Γ → Option (Cfg K Q Γ)
  | .run q S =>
    some (match M.δ q (popS M q S).1 with
      | none => .done (popS M q S).2
      | some (q', pu) => .run q' (fun k => pu k ++ (popS M q S).2 k))
  | .done _ => none

/-- `t` steps lead from `c` to `c'`. -/
def Runs (M : Spec K Q Γ) (c c' : Cfg K Q Γ) (t : ℕ) : Prop :=
  (flip bind (step M))^[t] (some c) = some c'

theorem Runs.refl (M : Spec K Q Γ) (c : Cfg K Q Γ) : Runs M c c 0 := rfl

theorem Runs.trans {M : Spec K Q Γ} {c c' c'' : Cfg K Q Γ} {a b : ℕ} (h₁ : Runs M c c' a)
    (h₂ : Runs M c' c'' b) : Runs M c c'' (a + b) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem Runs.single {M : Spec K Q Γ} {c c' : Cfg K Q Γ} (h : step M c = some c') :
    Runs M c c' 1 := by
  simp only [Runs, Function.iterate_one, flip]
  exact h

theorem Runs.cast {M : Spec K Q Γ} {c c' : Cfg K Q Γ} {a b : ℕ} (h : Runs M c c' a) (e : a = b) :
    Runs M c c' b := e ▸ h

theorem step_run (M : Spec K Q Γ) (q : Q) (S : K → List Γ) (q' : Q) (pu : K → List Γ)
    (h : M.δ q (popS M q S).1 = some (q', pu)) :
    step M (.run q S) = some (.run q' (fun k => pu k ++ (popS M q S).2 k)) := by
  simp only [step, h]

theorem step_halt (M : Spec K Q Γ) (q : Q) (S : K → List Γ)
    (h : M.δ q (popS M q S).1 = none) :
    step M (.run q S) = some (.done (popS M q S).2) := by
  simp only [step, h]

/-! ## Compilation to TM2 -/

open TM2 TM2.Stmt

abbrev Γs (K Γ : Type) : K → Type := fun _ => Γ
abbrev TStmt (K Q Γ : Type) := TM2.Stmt (Γs K Γ) Q (Option Γ)

/-- Push a constant list so that the stack becomes `l ++ S k`. -/
def pushList (k : K) : List Γ → TStmt K Q Γ → TStmt K Q Γ
  | [], c => c
  | a :: l, c => pushList k l (push k (fun _ => a) c)

/-- Push `pu k` on every stack of `ks`. -/
def pushAll (ks : List K) (pu : K → List Γ) (c : TStmt K Q Γ) : TStmt K Q Γ :=
  ks.foldr (fun k c => pushList k (pu k) c) c

theorem stepAux_pushList (k : K) (l : List Γ) (c : TStmt K Q Γ) (v : Option Γ)
    (S : ∀ k : K, List (Γs K Γ k)) :
    stepAux (pushList k l c) v S = stepAux c v (Function.update S k (l ++ S k)) := by
  induction l generalizing c S with
  | nil => simp [pushList]
  | cons a l ih =>
    simp only [pushList, ih, stepAux, Function.update_self, Function.update_idem, List.cons_append]

theorem stepAux_pushAll (ks : List K) (hks : ks.Nodup) (pu : K → List Γ) (c : TStmt K Q Γ)
    (v : Option Γ) (S : ∀ k : K, List (Γs K Γ k)) :
    stepAux (pushAll ks pu c) v S =
      stepAux c v (fun k => if k ∈ ks then pu k ++ S k else S k) := by
  induction ks generalizing S with
  | nil => simp [pushAll]
  | cons k ks ih =>
    have hk : k ∉ ks := (List.nodup_cons.1 hks).1
    simp only [pushAll, List.foldr_cons] at ih ⊢
    rw [stepAux_pushList, ih (List.nodup_cons.1 hks).2]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj; simp [hk]
    · simp [hj, Function.update_of_ne hj]

/-- The statement executing `δ q o` for a known `o`. -/
noncomputable def body (M : Spec K Q Γ) (q : Q) (o : Option Γ) : TStmt K Q Γ :=
  match M.δ q o with
  | none => load (fun _ => none) halt
  | some (q', pu) =>
    pushAll (Finset.univ : Finset K).toList pu (load (fun _ => none) (goto fun _ => q'))

/-- Dispatch on the popped symbol (held in the local state) over the symbols of `l`. -/
noncomputable def dispatch (M : Spec K Q Γ) (q : Q) : List Γ → TStmt K Q Γ
  | [] => body M q none
  | a :: l => branch (fun s => decide (s = some a)) (body M q (some a)) (dispatch M q l)

/-- The TM2 program: label `q` pops (if `rd q`), dispatches on the symbol, runs `body`. -/
noncomputable def prog (M : Spec K Q Γ) (q : Q) : TStmt K Q Γ :=
  match M.rd q with
  | none => body M q none
  | some k => pop k (fun _ o => o) (dispatch M q (Finset.univ : Finset Γ).toList)

/-- Embedding of configurations. -/
def emb : Cfg K Q Γ → TM2.Cfg (Γs K Γ) Q (Option Γ)
  | .run q S => ⟨some q, none, S⟩
  | .done S => ⟨none, none, S⟩

theorem stepAux_body (M : Spec K Q Γ) (q : Q) (o : Option Γ) (S : ∀ k : K, List (Γs K Γ k)) :
    stepAux (body M q o) o S =
      emb (match M.δ q o with
        | none => .done S
        | some (q', pu) => .run q' (fun k => pu k ++ S k)) := by
  unfold body
  rcases h : M.δ q o with _ | ⟨q', pu⟩
  · simp [stepAux, emb]
  · simp only
    rw [stepAux_pushAll _ (Finset.nodup_toList _)]
    simp [stepAux, emb]

theorem stepAux_dispatch (M : Spec K Q Γ) (q : Q) (S : ∀ k : K, List (Γs K Γ k)) :
    ∀ (l : List Γ) (o : Option Γ), (∀ a, o = some a → a ∈ l) →
      stepAux (dispatch M q l) o S = stepAux (body M q o) o S
  | [], o, h => by
    cases o with
    | none => rfl
    | some a => exact absurd (h a rfl) (by simp)
  | a :: l, o, h => by
    simp only [dispatch, stepAux]
    by_cases ho : o = some a
    · subst ho; simp
    · have hl : ∀ b, o = some b → b ∈ l := by
        intro b hb
        rcases List.mem_cons.1 (h b hb) with e | e
        · exact absurd (e ▸ hb) ho
        · exact e
      simp only [ho, decide_false, cond_false]
      exact stepAux_dispatch M q S l o hl

theorem tm2_step (M : Spec K Q Γ) (c : Cfg K Q Γ) :
    TM2.step (prog M) (emb c) = (step M c).map emb := by
  cases c with
  | done S => rfl
  | run q S =>
    simp only [emb, TM2.step, step, Option.map_some]
    congr 1
    unfold prog popS
    rcases hr : M.rd q with _ | k
    · simp only
      rw [stepAux_body]; rfl
    · simp only [stepAux]
      rw [stepAux_dispatch M q _ _ _ (fun a _ => Finset.mem_toList.2 (Finset.mem_univ a)),
        stepAux_body]
      rfl

theorem iter_none {α : Type} (f : α → Option α) : ∀ t : ℕ, (flip bind f)^[t] none = none
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply]; exact iter_none f t

theorem tm2_iter (M : Spec K Q Γ) : ∀ (t : ℕ) (c : Cfg K Q Γ),
    (flip bind (TM2.step (prog M)))^[t] (some (emb c)) =
      ((flip bind (step M))^[t] (some c)).map emb
  | 0, c => rfl
  | t + 1, c => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e1 : flip bind (TM2.step (prog M)) (some (emb c)) = (step M c).map emb := tm2_step M c
    have e2 : flip bind (step M) (some c) = step M c := rfl
    rw [e1, e2]
    rcases step M c with _ | c'
    · rw [Option.map_none, iter_none, iter_none]; rfl
    · exact tm2_iter M t c'

variable [Fintype Q]

/-- The bundled TM2 machine. -/
noncomputable def tm (M : Spec K Q Γ) (q₀ : Q) (k₀ k₁ : K) : FinTM2 where
  K := K
  k₀ := k₀
  k₁ := k₁
  Γ := Γs K Γ
  Λ := Q
  main := q₀
  σ := Option Γ
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ)
  m := prog M

theorem init_eq (M : Spec K Q Γ) (q₀ : Q) (k₀ k₁ : K) (w : List Γ) :
    (initList (tm M q₀ k₀ k₁) w : (tm M q₀ k₀ k₁).Cfg) =
      emb (.run q₀ (Function.update (fun _ => []) k₀ w)) := by
  simp only [initList, emb]
  congr 1
  funext k
  split_ifs with hk
  · have e : Function.update (fun _ => ([] : List Γ)) k₀ w k = w := by
      rw [show k = k₀ from hk, Function.update_self]
    rw [e]; rfl
  · have e : Function.update (fun _ => ([] : List Γ)) k₀ w k = [] :=
      Function.update_of_ne (show (k : K) ≠ k₀ from hk) _ _
    exact e.symm

theorem halt_eq (M : Spec K Q Γ) (q₀ : Q) (k₀ k₁ : K) (w : List Γ) :
    (haltList (tm M q₀ k₀ k₁) w : (tm M q₀ k₀ k₁).Cfg) =
      emb (.done (Function.update (fun _ => []) k₁ w)) := by
  simp only [haltList, emb]
  congr 1
  funext k
  split_ifs with hk
  · have e : Function.update (fun _ => ([] : List Γ)) k₁ w k = w := by
      rw [show k = k₁ from hk, Function.update_self]
    rw [e]; rfl
  · have e : Function.update (fun _ => ([] : List Γ)) k₁ w k = [] :=
      Function.update_of_ne (show (k : K) ≠ k₁ from hk) _ _
    exact e.symm

/-- **A run of the stack machine from the input configuration to the output configuration is a
`TM2OutputsInTime` of the compiled machine**, with the same number of steps. -/
noncomputable def outputs (M : Spec K Q Γ) (q₀ : Q) (k₀ k₁ : K) (w z : List Γ) (t : ℕ)
    (h : Runs M (.run q₀ (Function.update (fun _ => []) k₀ w))
      (.done (Function.update (fun _ => []) k₁ z)) t) :
    TM2OutputsInTime (tm M q₀ k₀ k₁) w (some z) t where
  steps := t
  evals_in_steps := by
    show _ = some (haltList (tm M q₀ k₀ k₁) z)
    rw [init_eq, halt_eq]
    exact (tm2_iter M _ _).trans (congrArg (Option.map emb) h)
  steps_le_m := le_rfl

/-! ## The identity machine over a finite alphabet -/

/-- One label, one stack (input = output), halts at once. -/
noncomputable def idTM (α : Type) [Fintype α] : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => α
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  Γk₀Fin := inferInstanceAs (Fintype α)
  m := fun _ => TM2.Stmt.halt

/-- The identity machine outputs its input after one step. -/
noncomputable def idTM_outputs (α : Type) [Fintype α] (w : List α) :
    TM2OutputsInTime (idTM α) w (some w) 1 where
  steps := 1
  evals_in_steps := by
    show (flip bind (idTM α).step)^[1] (some (initList (idTM α) w)) = some (haltList (idTM α) w)
    simp only [Function.iterate_one, flip, Option.bind_some]
    rfl
  steps_le_m := le_rfl

theorem idTM_fin (α : Type) [Fintype α] (k : (idTM α).K) : Finite ((idTM α).Γ k) :=
  inferInstanceAs (Finite α)

end StackMachineG

/-- One machine step of a `StackMachineG.Spec`, proved by evaluating the pure step function. -/
macro "smg_step" : tactic => `(tactic| (
  apply StackMachineG.Runs.single
  simp [StackMachineG.step, StackMachineG.popS, List.replicate_succ]
  try (funext k; fin_cases k <;> simp)))

#print axioms StackMachineG.outputs
#print axioms StackMachineG.idTM_outputs
