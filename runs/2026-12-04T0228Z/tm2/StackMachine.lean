import Mathlib

/-!
# Stack machines: TM2 programs written as pure step functions (general tool for target O)

Writing a polynomial-time TM2 machine directly means reasoning about `TM2.stepAux` on statement
trees. This file proves once that a much simpler model compiles to Mathlib's `FinTM2` with **one
TM2 step per machine step**:

* a finite state set `Q`, finitely many stacks `K` over `Bool`;
* in state `q` the machine pops at most one symbol from the stack `rd q` (or none),
  then `δ q o` either halts or gives the next state and, for every stack `k`, a constant
  list `pu k` that is pushed on top of `k` (the new stack is `pu k ++ S k`).

`Spec.step` is a pure function on configurations, so loop lemmas about a concrete machine are
proved by `simp` on that function. `Spec.computable` turns "for every input `w` the machine stops,
within `p.eval |w|` steps, with `f w` on the output stack and every other stack empty" into
`TM2ComputableInPolyTime id id f`.
-/

open Turing

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace StackMachine

variable {K : Type} [Fintype K] [DecidableEq K] {Q : Type}

/-- A stack machine over `Bool`. -/
structure Spec (K Q : Type) where
  rd : Q → Option K
  δ : Q → Option Bool → Option (Q × (K → List Bool))

/-- Configurations: running in a state, or halted. -/
inductive Cfg (K Q : Type)
  | run (q : Q) (S : K → List Bool)
  | done (S : K → List Bool)

/-- Pop from the stack the state reads (if any). -/
def popS (M : Spec K Q) (q : Q) (S : K → List Bool) : Option Bool × (K → List Bool) :=
  match M.rd q with
  | none => (none, S)
  | some k => ((S k).head?, Function.update S k (S k).tail)

/-- One step. -/
def step (M : Spec K Q) : Cfg K Q → Option (Cfg K Q)
  | .run q S =>
    some (match M.δ q (popS M q S).1 with
      | none => .done (popS M q S).2
      | some (q', pu) => .run q' (fun k => pu k ++ (popS M q S).2 k))
  | .done _ => none

/-- `t` steps lead from `c` to `c'`. -/
def Runs (M : Spec K Q) (c c' : Cfg K Q) (t : ℕ) : Prop :=
  (flip bind (step M))^[t] (some c) = some c'

theorem Runs.refl (M : Spec K Q) (c : Cfg K Q) : Runs M c c 0 := rfl

theorem Runs.trans {M : Spec K Q} {c c' c'' : Cfg K Q} {a b : ℕ} (h₁ : Runs M c c' a)
    (h₂ : Runs M c' c'' b) : Runs M c c'' (a + b) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem Runs.single {M : Spec K Q} {c c' : Cfg K Q} (h : step M c = some c') : Runs M c c' 1 := by
  simp only [Runs, Function.iterate_one, flip]
  exact h

theorem Runs.cast {M : Spec K Q} {c c' : Cfg K Q} {a b : ℕ} (h : Runs M c c' a) (e : a = b) :
    Runs M c c' b := e ▸ h

/-- The step in state `q` when `δ` continues. -/
theorem step_run (M : Spec K Q) (q : Q) (S : K → List Bool) (q' : Q) (pu : K → List Bool)
    (h : M.δ q (popS M q S).1 = some (q', pu)) :
    step M (.run q S) = some (.run q' (fun k => pu k ++ (popS M q S).2 k)) := by
  simp only [step, h]

theorem step_halt (M : Spec K Q) (q : Q) (S : K → List Bool)
    (h : M.δ q (popS M q S).1 = none) :
    step M (.run q S) = some (.done (popS M q S).2) := by
  simp only [step, h]

/-! ## Compilation to TM2 -/

open TM2 TM2.Stmt

abbrev Γ (K : Type) : K → Type := fun _ => Bool
abbrev TStmt (K Q : Type) := TM2.Stmt (Γ K) Q (Option Bool)

/-- Push a constant list so that the stack becomes `l ++ S k`. -/
def pushList (k : K) : List Bool → TStmt K Q → TStmt K Q
  | [], c => c
  | a :: l, c => pushList k l (push k (fun _ => a) c)

/-- Push `pu k` on every stack of `ks`. -/
def pushAll (ks : List K) (pu : K → List Bool) (c : TStmt K Q) : TStmt K Q :=
  ks.foldr (fun k c => pushList k (pu k) c) c

theorem stepAux_pushList (k : K) (l : List Bool) (c : TStmt K Q) (v : Option Bool)
    (S : ∀ k : K, List (Γ K k)) :
    stepAux (pushList k l c) v S = stepAux c v (Function.update S k (l ++ S k)) := by
  induction l generalizing c S with
  | nil => simp [pushList]
  | cons a l ih =>
    simp only [pushList, ih, stepAux, Function.update_self, Function.update_idem, List.cons_append]

theorem stepAux_pushAll (ks : List K) (hks : ks.Nodup) (pu : K → List Bool) (c : TStmt K Q)
    (v : Option Bool) (S : ∀ k : K, List (Γ K k)) :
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
noncomputable def body (M : Spec K Q) (q : Q) (o : Option Bool) : TStmt K Q :=
  match M.δ q o with
  | none => load (fun _ => none) halt
  | some (q', pu) => pushAll (Finset.univ : Finset K).toList pu (load (fun _ => none) (goto fun _ => q'))

/-- The TM2 program: label `q` pops (if `rd q`), branches on the symbol, runs `body`. -/
noncomputable def prog (M : Spec K Q) (q : Q) : TStmt K Q :=
  match M.rd q with
  | none => body M q none
  | some k => pop k (fun _ o => o)
      (branch (fun s => decide (s = some true)) (body M q (some true))
        (branch (fun s => decide (s = some false)) (body M q (some false)) (body M q none)))

/-- Embedding of configurations. -/
def emb : Cfg K Q → TM2.Cfg (Γ K) Q (Option Bool)
  | .run q S => ⟨some q, none, S⟩
  | .done S => ⟨none, none, S⟩

theorem stepAux_body (M : Spec K Q) (q : Q) (o : Option Bool) (S : ∀ k : K, List (Γ K k)) :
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

theorem tm2_step (M : Spec K Q) (c : Cfg K Q) :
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
      rcases ho : (S k).head? with _ | b
      · simp only [cond, decide_eq_true_eq, reduceCtorEq, decide_false]
        rw [stepAux_body]; rfl
      · cases b
        · simp only [cond, decide_eq_true_eq, reduceCtorEq, decide_false, decide_true,
            Option.some.injEq, Bool.false_eq_true]
          rw [stepAux_body]; rfl
        · simp only [cond, decide_true]
          rw [stepAux_body]; rfl

theorem iter_none {α : Type} (f : α → Option α) : ∀ t : ℕ, (flip bind f)^[t] none = none
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply]; exact iter_none f t

theorem tm2_iter (M : Spec K Q) : ∀ (t : ℕ) (c : Cfg K Q),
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
noncomputable def tm (M : Spec K Q) (q₀ : Q) (k₀ k₁ : K) : FinTM2 where
  K := K
  k₀ := k₀
  k₁ := k₁
  Γ := Γ K
  Λ := Q
  main := q₀
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog M

theorem init_eq (M : Spec K Q) (q₀ : Q) (k₀ k₁ : K) (w : List Bool) :
    (initList (tm M q₀ k₀ k₁) w : (tm M q₀ k₀ k₁).Cfg) =
      emb (.run q₀ (Function.update (fun _ => []) k₀ w)) := by
  simp only [initList, emb]
  congr 1
  funext k
  split_ifs with hk
  · have e : Function.update (fun _ => ([] : List Bool)) k₀ w k = w := by
      rw [show k = k₀ from hk, Function.update_self]
    rw [e]; rfl
  · have e : Function.update (fun _ => ([] : List Bool)) k₀ w k = [] :=
      Function.update_of_ne (show (k : K) ≠ k₀ from hk) _ _
    exact e.symm

theorem halt_eq (M : Spec K Q) (q₀ : Q) (k₀ k₁ : K) (w : List Bool) :
    (haltList (tm M q₀ k₀ k₁) w : (tm M q₀ k₀ k₁).Cfg) =
      emb (.done (Function.update (fun _ => []) k₁ w)) := by
  simp only [haltList, emb]
  congr 1
  funext k
  split_ifs with hk
  · have e : Function.update (fun _ => ([] : List Bool)) k₁ w k = w := by
      rw [show k = k₁ from hk, Function.update_self]
    rw [e]; rfl
  · have e : Function.update (fun _ => ([] : List Bool)) k₁ w k = [] :=
      Function.update_of_ne (show (k : K) ≠ k₁ from hk) _ _
    exact e.symm

/-- **A stack machine that computes `f` within a polynomial number of steps is a polynomial-time
TM2 computation.** -/
noncomputable def computable (M : Spec K Q) (q₀ : Q) (k₀ k₁ : K) (f : List Bool → List Bool)
    (p : Polynomial ℕ)
    (h : ∀ w, ∃ t ≤ p.eval w.length, Runs M (.run q₀ (Function.update (fun _ => []) k₀ w))
      (.done (Function.update (fun _ => []) k₁ (f w))) t) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f where
  tm := tm M q₀ k₀ k₁
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := p
  outputsFun w := by
    have hm : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => List.map_id l
    refine ⟨⟨Classical.choose (h w), ?_⟩, ?_⟩
    · simp only [id, Option.map_some]
      have e1 : (List.map (Equiv.refl Bool).invFun w :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₀)) = w := List.map_id w
      have e2 : (List.map (Equiv.refl Bool).invFun (f w) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₁)) = f w := List.map_id (f w)
      rw [e1, e2, init_eq, halt_eq]
      have := (Classical.choose_spec (h w)).2
      unfold Runs at this
      exact (tm2_iter M _ _).trans (congrArg (Option.map emb) this)
    · simpa only [id, hm] using (Classical.choose_spec (h w)).1

end StackMachine

#print axioms StackMachine.computable
