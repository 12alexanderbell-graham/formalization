-- Portable copy of runs/2026-12-04T0028Z/tm2/Compose.lean (run 2026-12-10T1628Z): `dite_eq_left` (absent from Lean 4.33.1 / Mathlib 0df444a) replaced by `dite_true, dite_false, dif_pos, dif_neg`; nothing else changed. Compiles under Lean 4.33.1 and 4.35.0.
import Mathlib

/-!
# Composition of TM2 computations (general tool for target O; blocker O51)

Mathlib's `Turing.TM2ComputableInPolyTime` has no composition lemma (only `idComputableInPolyTime`).
Every closure whose reader chose an encoding other than the frozen one needs it: a reader's machine
is "translate the reader's encoding, run the frozen machine, translate back". This file builds the
sequential composition of two bundled TM2 machines `M₁ ; M₂` and proves:

* `Compose.outputsInTime`: if `M₁` turns `x` into `y` within `t₁` steps and `M₂` turns `y` (symbols
  converted by `c`) into `z` within `t₂` steps, then the composite turns `x` into `z` within
  `t₁ + 2 (|y| + 1) + t₂` steps;
* `TM2ComputableInPolyTime.compOfBound`: polynomial-time computable functions compose, given a
  polynomial bound on the middle word (every frozen challenge of the release that uses TM2 asks
  for such an output bound, and the readers' do too);
* `TM2ComputableInTime.comp` and `TM2Computable.comp` likewise.

Construction: stacks `K₁ ⊕ K₂ ⊕ Unit` (the last a transfer stack), labels `Λ₁ ⊕ Λ₂ ⊕ Bool`, local state
`σ₁ × σ₂ × Option Γ₂(k₀)`. `M₁`'s `halt` becomes a jump to transfer phase A (pop `M₁`'s output stack
onto the transfer stack, converting symbols), then phase B (pop the transfer stack onto `M₂`'s input
stack, which restores the order), then `M₂`'s `main`. No `sorry`, no axioms beyond the standard ones.
-/

open Turing Computability StateTransition

namespace TM2Compose

open TM2 TM2.Stmt

section Machine

variable (M₁ M₂ : FinTM2) (c : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

/-- Stack index type of the composite. -/
abbrev K := M₁.K ⊕ (M₂.K ⊕ Unit)

/-- Stack alphabets of the composite. -/
abbrev Γ : K M₁ M₂ → Type := Sum.elim M₁.Γ (Sum.elim M₂.Γ (fun _ => M₂.Γ M₂.k₀))

/-- Labels: `M₁`'s, `M₂`'s, and the two transfer phases (`false` = A, `true` = B). -/
abbrev Λ := M₁.Λ ⊕ (M₂.Λ ⊕ Bool)

/-- Local state. -/
abbrev σ := M₁.σ × M₂.σ × Option (M₂.Γ M₂.k₀)

abbrev Stmt := TM2.Stmt (Γ M₁ M₂) (Λ M₁ M₂) (σ M₁ M₂)

/-- The transfer stack. -/
abbrev kT : K M₁ M₂ := Sum.inr (Sum.inr ())

/-- `M₁`'s statements inside the composite: `halt` jumps to transfer phase A. -/
def lift₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → Stmt M₁ M₂
  | push k f q => push (Sum.inl k) (fun s => f s.1) (lift₁ q)
  | peek k f q => peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | pop k f q => pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | load a q => load (fun s => (a s.1, s.2)) (lift₁ q)
  | branch f q₁ q₂ => branch (fun s => f s.1) (lift₁ q₁) (lift₁ q₂)
  | goto f => goto (fun s => Sum.inl (f s.1))
  | halt => goto (fun _ => Sum.inr (Sum.inr false))

/-- `M₂`'s statements inside the composite. -/
def lift₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → Stmt M₁ M₂
  | push k f q => push (Sum.inr (Sum.inl k)) (fun s => f s.2.1) (lift₂ q)
  | peek k f q => peek (Sum.inr (Sum.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | pop k f q => pop (Sum.inr (Sum.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | load a q => load (fun s => (s.1, a s.2.1, s.2.2)) (lift₂ q)
  | branch f q₁ q₂ => branch (fun s => f s.2.1) (lift₂ q₁) (lift₂ q₂)
  | goto f => goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | halt => halt

open Classical in
/-- Transfer phase A: pop `M₁`'s output stack, push the converted symbol on the transfer stack. -/
noncomputable def phaseA : Stmt M₁ M₂ :=
  if h : Nonempty (M₂.Γ M₂.k₀) then
    pop (Sum.inl M₁.k₁) (fun s o => (s.1, s.2.1, o.map c))
      (branch (fun s => s.2.2.isSome)
        (push (kT M₁ M₂) (fun s => s.2.2.getD (Classical.choice h))
          (load (fun s => (s.1, s.2.1, none)) (goto (fun _ => Sum.inr (Sum.inr false)))))
        (goto (fun _ => Sum.inr (Sum.inr true))))
  else goto (fun _ => Sum.inr (Sum.inr true))

open Classical in
/-- Transfer phase B: pop the transfer stack onto `M₂`'s input stack (restoring the order). -/
noncomputable def phaseB : Stmt M₁ M₂ :=
  if h : Nonempty (M₂.Γ M₂.k₀) then
    pop (kT M₁ M₂) (fun s o => (s.1, s.2.1, o))
      (branch (fun s => s.2.2.isSome)
        (push (Sum.inr (Sum.inl M₂.k₀)) (fun s => s.2.2.getD (Classical.choice h))
          (load (fun s => (s.1, s.2.1, none)) (goto (fun _ => Sum.inr (Sum.inr true)))))
        (goto (fun _ => Sum.inr (Sum.inl M₂.main))))
  else goto (fun _ => Sum.inr (Sum.inl M₂.main))

/-- The program of the composite. -/
noncomputable def prog : Λ M₁ M₂ → Stmt M₁ M₂
  | Sum.inl l => lift₁ M₁ M₂ (M₁.m l)
  | Sum.inr (Sum.inl l) => lift₂ M₁ M₂ (M₂.m l)
  | Sum.inr (Sum.inr false) => phaseA M₁ M₂ c
  | Sum.inr (Sum.inr true) => phaseB M₁ M₂

/-- The composite machine `M₁ ; M₂`. -/
noncomputable def comp : FinTM2 where
  K := K M₁ M₂
  kDecidableEq := inferInstance
  kFin := by haveI := M₁.kFin; haveI := M₂.kFin; infer_instance
  k₀ := Sum.inl M₁.k₀
  k₁ := Sum.inr (Sum.inl M₂.k₁)
  Γ := Γ M₁ M₂
  Λ := Λ M₁ M₂
  main := Sum.inl M₁.main
  ΛFin := by haveI := M₁.ΛFin; haveI := M₂.ΛFin; infer_instance
  σ := σ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  σFin := by haveI := M₁.σFin; haveI := M₂.σFin; haveI := M₂.Γk₀Fin; infer_instance
  Γk₀Fin := M₁.Γk₀Fin
  m := prog M₁ M₂ c

end Machine

/-! ## Stacks of the composite, assembled from the parts -/

section Stacks

variable {M₁ M₂ : FinTM2}

/-- Assemble composite stacks. -/
def mk (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (T : List (M₂.Γ M₂.k₀)) :
    ∀ k : K M₁ M₂, List (Γ M₁ M₂ k)
  | Sum.inl k => S₁ k
  | Sum.inr (Sum.inl k) => S₂ k
  | Sum.inr (Sum.inr _) => T

theorem update_mk_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (T : List (M₂.Γ M₂.k₀))
    (k : M₁.K) (x : List (M₁.Γ k)) :
    Function.update (mk S₁ S₂ T) (Sum.inl k) x = mk (Function.update S₁ k x) S₂ T := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h
      exact (Function.update_self (β := fun k => List (Γ M₁ M₂ k)) _ _ _).trans
        (Function.update_self k' x S₁).symm
    · exact (Function.update_of_ne (β := fun k => List (Γ M₁ M₂ k)) (by simpa using h) _ _).trans
        (Function.update_of_ne (β := fun k => List (M₁.Γ k)) h x S₁).symm
  · exact Function.update_of_ne (β := fun k => List (Γ M₁ M₂ k)) (by simp) _ _
  · exact Function.update_of_ne (β := fun k => List (Γ M₁ M₂ k)) (by simp) _ _

theorem update_mk_inr (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (T : List (M₂.Γ M₂.k₀))
    (k : M₂.K) (x : List (M₂.Γ k)) :
    Function.update (mk S₁ S₂ T) (Sum.inr (Sum.inl k)) x = mk S₁ (Function.update S₂ k x) T := by
  funext k'
  rcases k' with k' | k' | u
  · exact Function.update_of_ne (β := fun k => List (Γ M₁ M₂ k)) (by simp) _ _
  · by_cases h : k' = k
    · subst h
      exact (Function.update_self (β := fun k => List (Γ M₁ M₂ k)) _ _ _).trans
        (Function.update_self k' x S₂).symm
    · exact (Function.update_of_ne (β := fun k => List (Γ M₁ M₂ k)) (by simpa using h) _ _).trans
        (Function.update_of_ne (β := fun k => List (M₂.Γ k)) h x S₂).symm
  · exact Function.update_of_ne (β := fun k => List (Γ M₁ M₂ k)) (by simp) _ _

theorem update_mk_T (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (T : List (M₂.Γ M₂.k₀))
    (x : List (M₂.Γ M₂.k₀)) :
    Function.update (mk S₁ S₂ T) (kT M₁ M₂) x = mk S₁ S₂ x := by
  funext k'
  rcases k' with k' | k' | u
  · exact Function.update_of_ne (β := fun k => List (Γ M₁ M₂ k)) (by simp) _ _
  · exact Function.update_of_ne (β := fun k => List (Γ M₁ M₂ k)) (by simp) _ _
  · cases u; exact Function.update_self (β := fun k => List (Γ M₁ M₂ k)) _ _ _

end Stacks

/-! ## One statement of `M₁` or `M₂` inside the composite -/

section Sim

variable (M₁ M₂ : FinTM2) (c : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

theorem stepAux_lift₁ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ)
    (w : M₂.σ × Option (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (T : List (M₂.Γ M₂.k₀)) :
    TM2.stepAux (lift₁ M₁ M₂ q) (v, w) (mk S₁ S₂ T) =
      ⟨some ((TM2.stepAux q v S₁).l.elim (Sum.inr (Sum.inr false)) Sum.inl),
        ((TM2.stepAux q v S₁).var, w), mk (TM2.stepAux q v S₁).stk S₂ T⟩ := by
  induction q generalizing v S₁ with
  | push k f q ih =>
    exact (congrArg (TM2.stepAux (lift₁ M₁ M₂ q) (v, w))
      (update_mk_inl S₁ S₂ T k (f v :: S₁ k))).trans (ih _ _)
  | peek k f q ih =>
    simp only [lift₁, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    exact (congrArg (TM2.stepAux (lift₁ M₁ M₂ q) (f v (S₁ k).head?, w))
      (update_mk_inl S₁ S₂ T k (S₁ k).tail)).trans (ih _ _)
  | load a q ih =>
    simp only [lift₁, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift₁, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => simp [lift₁, TM2.stepAux]
  | halt => simp [lift₁, TM2.stepAux]

theorem stepAux_lift₂ (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v₁ : M₁.σ) (v : M₂.σ)
    (o : Option (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (T : List (M₂.Γ M₂.k₀)) :
    TM2.stepAux (lift₂ M₁ M₂ q) (v₁, v, o) (mk S₁ S₂ T) =
      ⟨(TM2.stepAux q v S₂).l.map (fun l => Sum.inr (Sum.inl l)),
        (v₁, (TM2.stepAux q v S₂).var, o), mk S₁ (TM2.stepAux q v S₂).stk T⟩ := by
  induction q generalizing v S₂ with
  | push k f q ih =>
    exact (congrArg (TM2.stepAux (lift₂ M₁ M₂ q) (v₁, v, o))
      (update_mk_inr S₁ S₂ T k (f v :: S₂ k))).trans (ih _ _)
  | peek k f q ih =>
    simp only [lift₂, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    exact (congrArg (TM2.stepAux (lift₂ M₁ M₂ q) (v₁, f v (S₂ k).head?, o))
      (update_mk_inr S₁ S₂ T k (S₂ k).tail)).trans (ih _ _)
  | load a q ih =>
    simp only [lift₂, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift₂, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => simp [lift₂, TM2.stepAux]
  | halt => simp [lift₂, TM2.stepAux]

end Sim

/-! ## Runs of `M₁`, the transfer and `M₂` inside the composite -/

section Runs

variable {M₁ M₂ : FinTM2} (c : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

/-- A configuration of `M₁` inside the composite (`M₁` halted ↦ transfer phase A). -/
def emb₁ (w : M₂.σ × Option (M₂.Γ M₂.k₀)) (S₂ : ∀ k, List (M₂.Γ k)) (T : List (M₂.Γ M₂.k₀))
    (d : M₁.Cfg) : (comp M₁ M₂ c).Cfg :=
  ⟨some (d.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (d.var, w), mk d.stk S₂ T⟩

/-- A configuration of `M₂` inside the composite. -/
def emb₂ (v₁ : M₁.σ) (S₁ : ∀ k, List (M₁.Γ k)) (d : M₂.Cfg) : (comp M₁ M₂ c).Cfg :=
  ⟨d.l.map (fun l => Sum.inr (Sum.inl l)), (v₁, d.var, none), mk S₁ d.stk []⟩

theorem step_emb₁ (w : M₂.σ × Option (M₂.Γ M₂.k₀)) (S₂ : ∀ k, List (M₂.Γ k))
    (T : List (M₂.Γ M₂.k₀)) (d d' : M₁.Cfg) (h : M₁.step d = some d') :
    (comp M₁ M₂ c).step (emb₁ c w S₂ T d) = some (emb₁ c w S₂ T d') := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    exact congrArg some (stepAux_lift₁ M₁ M₂ (M₁.m l) v w S S₂ T)

theorem step_emb₂ (v₁ : M₁.σ) (S₁ : ∀ k, List (M₁.Γ k)) (d d' : M₂.Cfg)
    (h : M₂.step d = some d') :
    (comp M₁ M₂ c).step (emb₂ c v₁ S₁ d) = some (emb₂ c v₁ S₁ d') := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    exact congrArg some (stepAux_lift₂ M₁ M₂ (M₂.m l) v₁ v none S₁ S [])

/-- Generic: a step simulation lifts to iterates. -/
theorem iter_sim {α β : Type} (f : α → Option α) (g : β → Option β) (e : α → β)
    (he : ∀ a a', f a = some a' → g (e a) = some (e a')) :
    ∀ (n : ℕ) (a a' : α), (flip bind f)^[n] (some a) = some a' →
      (flip bind g)^[n] (some (e a)) = some (e a')
  | 0, a, a', h => by
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; rfl
  | n + 1, a, a', h => by
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hn : (flip bind f)^[n] (some a) with
    | none => rw [hn] at h; simp [flip] at h
    | some an =>
      rw [iter_sim f g e he n a an hn]
      rw [hn] at h
      simp only [flip, Option.bind_eq_bind, Option.bind_some] at h ⊢
      exact he _ _ h

end Runs

section Transfer

variable {M₁ M₂ : FinTM2} (c : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

/-- Phase A configuration. -/
def cfgA (v : σ M₁ M₂) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (T : List (M₂.Γ M₂.k₀)) : (comp M₁ M₂ c).Cfg :=
  ⟨some (Sum.inr (Sum.inr false)), v, mk S₁ S₂ T⟩

/-- Phase B configuration. -/
def cfgB (v : σ M₁ M₂) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (T : List (M₂.Γ M₂.k₀)) : (comp M₁ M₂ c).Cfg :=
  ⟨some (Sum.inr (Sum.inr true)), v, mk S₁ S₂ T⟩

theorem stepA_cons (hne : Nonempty (M₂.Γ M₂.k₀)) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (T : List (M₂.Γ M₂.k₀))
    (a : M₁.Γ M₁.k₁) (y : List (M₁.Γ M₁.k₁)) (hy : S₁ M₁.k₁ = a :: y) :
    (comp M₁ M₂ c).step (cfgA c (v₁, v₂, none) S₁ S₂ T) =
      some (cfgA c (v₁, v₂, none) (Function.update S₁ M₁.k₁ y) S₂ (c a :: T)) := by
  have e1 := update_mk_inl S₁ S₂ T M₁.k₁ y
  have e2 := update_mk_T (Function.update S₁ M₁.k₁ y) S₂ T (c a :: T)
  simp only [FinTM2.step, TM2.step, cfgA, comp, prog, phaseA, dite_true, dite_false, dif_pos, dif_neg, hne, TM2.stepAux]
  have e3 := (congrArg (fun S => Function.update S (kT M₁ M₂) (c a :: T)) e1).trans e2
  simp [mk, hy, e1]
  exact congrArg (fun S => some (⟨_, _, S⟩ : (comp M₁ M₂ c).Cfg)) e3

theorem stepA_nil (hne : Nonempty (M₂.Γ M₂.k₀)) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (T : List (M₂.Γ M₂.k₀))
    (hy : S₁ M₁.k₁ = []) :
    (comp M₁ M₂ c).step (cfgA c (v₁, v₂, none) S₁ S₂ T) =
      some (cfgB c (v₁, v₂, none) (Function.update S₁ M₁.k₁ []) S₂ T) := by
  have e1 := update_mk_inl S₁ S₂ T M₁.k₁ []
  simp only [FinTM2.step, TM2.step, cfgA, cfgB, comp, prog, phaseA, dite_true, dite_false, dif_pos, dif_neg, hne, TM2.stepAux]
  simp [mk, hy]
  exact congrArg (fun S => some (⟨_, _, S⟩ : (comp M₁ M₂ c).Cfg)) e1

theorem stepA_empty (hne : ¬ Nonempty (M₂.Γ M₂.k₀)) (v : σ M₁ M₂)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (T : List (M₂.Γ M₂.k₀)) :
    (comp M₁ M₂ c).step (cfgA c v S₁ S₂ T) = some (cfgB c v S₁ S₂ T) := by
  simp only [FinTM2.step, TM2.step, cfgA, cfgB, comp, prog, phaseA, hne, dite_false, TM2.stepAux]
  rfl

theorem stepB_cons (hne : Nonempty (M₂.Γ M₂.k₀)) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (b : M₂.Γ M₂.k₀)
    (z : List (M₂.Γ M₂.k₀)) :
    (comp M₁ M₂ c).step (cfgB c (v₁, v₂, none) S₁ S₂ (b :: z)) =
      some (cfgB c (v₁, v₂, none) S₁ (Function.update S₂ M₂.k₀ (b :: S₂ M₂.k₀)) z) := by
  have e1 := update_mk_T S₁ S₂ (b :: z) z
  have e2 := update_mk_inr S₁ S₂ z M₂.k₀ (b :: S₂ M₂.k₀)
  have e3 := (congrArg (fun S => Function.update S (Sum.inr (Sum.inl M₂.k₀))
    (b :: S₂ M₂.k₀)) e1).trans e2
  simp only [FinTM2.step, TM2.step, cfgB, comp, prog, phaseB, dite_true, dite_false, dif_pos, dif_neg, hne, TM2.stepAux]
  simp [mk]
  exact congrArg (fun S => some (⟨_, _, S⟩ : (comp M₁ M₂ c).Cfg)) e3

theorem stepB_nil (hne : Nonempty (M₂.Γ M₂.k₀)) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    (comp M₁ M₂ c).step (cfgB c (v₁, v₂, none) S₁ S₂ []) =
      some ⟨some (Sum.inr (Sum.inl M₂.main)), (v₁, v₂, none), mk S₁ S₂ []⟩ := by
  have e1 := update_mk_T S₁ S₂ [] []
  simp only [FinTM2.step, TM2.step, cfgB, comp, prog, phaseB, dite_true, dite_false, dif_pos, dif_neg, hne, TM2.stepAux]
  simp [mk]
  exact congrArg (fun S => some (⟨_, _, S⟩ : (comp M₁ M₂ c).Cfg)) e1

theorem stepB_empty (hne : ¬ Nonempty (M₂.Γ M₂.k₀)) (v : σ M₁ M₂)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (T : List (M₂.Γ M₂.k₀)) :
    (comp M₁ M₂ c).step (cfgB c v S₁ S₂ T) =
      some ⟨some (Sum.inr (Sum.inl M₂.main)), v, mk S₁ S₂ T⟩ := by
  simp only [FinTM2.step, TM2.step, cfgB, comp, prog, phaseB, hne, dite_false, TM2.stepAux]
  rfl

theorem iter_succ_some {α : Type} (f : α → Option α) (n : ℕ) (a : α) :
    (flip bind f)^[n + 1] (some a) = (flip bind f)^[n] (f a) := by
  rw [Function.iterate_succ_apply]; rfl

/-- Phase A moves `M₁`'s output `y` to the transfer stack (reversed, converted) in `|y| + 1` steps. -/
theorem runA (v₁ : M₁.σ) (v₂ : M₂.σ) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ (y : List (M₁.Γ M₁.k₁)) (S₁ : ∀ k, List (M₁.Γ k)) (T : List (M₂.Γ M₂.k₀)),
      S₁ M₁.k₁ = y →
      (flip bind (comp M₁ M₂ c).step)^[y.length + 1] (some (cfgA c (v₁, v₂, none) S₁ S₂ T)) =
        some (cfgB c (v₁, v₂, none) (Function.update S₁ M₁.k₁ []) S₂ ((y.map c).reverse ++ T)) := by
  by_cases hne : Nonempty (M₂.Γ M₂.k₀)
  · intro y
    induction y with
    | nil =>
      intro S₁ T hy
      rw [iter_succ_some, stepA_nil c hne v₁ v₂ S₁ S₂ T hy]; rfl
    | cons a y ih =>
      intro S₁ T hy
      rw [List.length_cons, iter_succ_some, stepA_cons c hne v₁ v₂ S₁ S₂ T a y hy,
        ih _ _ (by simp)]
      simp [Function.update_idem]
  · intro y S₁ T hy
    have hy' : y = [] := by
      cases y with
      | nil => rfl
      | cons a _ => exact absurd ⟨c a⟩ hne
    subst hy'
    have hu : Function.update S₁ M₁.k₁ [] = S₁ := by rw [← hy]; exact Function.update_eq_self _ _
    rw [iter_succ_some, stepA_empty c hne, hu]
    simp

/-- Phase B moves the transfer stack onto `M₂`'s input stack in `|z| + 1` steps. -/
theorem runB (v₁ : M₁.σ) (v₂ : M₂.σ) (S₁ : ∀ k, List (M₁.Γ k)) :
    ∀ (z : List (M₂.Γ M₂.k₀)) (S₂ : ∀ k, List (M₂.Γ k)),
      (flip bind (comp M₁ M₂ c).step)^[z.length + 1] (some (cfgB c (v₁, v₂, none) S₁ S₂ z)) =
        some ⟨some (Sum.inr (Sum.inl M₂.main)), (v₁, v₂, none),
          mk S₁ (Function.update S₂ M₂.k₀ (z.reverse ++ S₂ M₂.k₀)) []⟩ := by
  by_cases hne : Nonempty (M₂.Γ M₂.k₀)
  · intro z
    induction z with
    | nil =>
      intro S₂
      rw [iter_succ_some, stepB_nil c hne v₁ v₂ S₁ S₂]
      simp [Function.update_eq_self]
    | cons b z ih =>
      intro S₂
      rw [List.length_cons, iter_succ_some, stepB_cons c hne v₁ v₂ S₁ S₂ b z, ih]
      simp [Function.update_idem]
  · intro z S₂
    have hz : z = [] := by
      cases z with
      | nil => rfl
      | cons b _ => exact absurd ⟨b⟩ hne
    subst hz
    rw [iter_succ_some, stepB_empty c hne]
    simp [Function.update_eq_self]

end Transfer

/-! ## Initial and final configurations -/

section Ends

theorem initList_stk (M : FinTM2) (x : List (M.Γ M.k₀)) :
    (initList M x).stk = Function.update (fun _ => []) M.k₀ x := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem haltList_stk (M : FinTM2) (x : List (M.Γ M.k₁)) :
    (haltList M x).stk = Function.update (fun _ => []) M.k₁ x := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp [haltList]
  · simp [haltList, h]

variable {M₁ M₂ : FinTM2} (c : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

theorem mk_empty : (mk (fun _ => []) (fun _ => []) [] : ∀ k : K M₁ M₂, List (Γ M₁ M₂ k)) =
    fun _ => [] := by
  funext k; rcases k with k | k | u <;> rfl

theorem init_eq (x : List (M₁.Γ M₁.k₀)) :
    initList (comp M₁ M₂ c) x =
      emb₁ c (M₂.initialState, none) (fun _ => []) [] (initList M₁ x) := by
  have e := update_mk_inl (M₁ := M₁) (M₂ := M₂) (fun _ => []) (fun _ => []) [] M₁.k₀ x
  rw [mk_empty] at e
  simp only [emb₁, initList_stk]
  rw [← e]
  have h2 := initList_stk (comp M₁ M₂ c) x
  simp only [initList] at h2 ⊢
  exact congrArg (fun S => (⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none), S⟩ :
    (comp M₁ M₂ c).Cfg)) h2

theorem halt_eq (z : List (M₂.Γ M₂.k₁)) :
    emb₂ c M₁.initialState (fun _ => []) (haltList M₂ z) = haltList (comp M₁ M₂ c) z := by
  have e := update_mk_inr (M₁ := M₁) (M₂ := M₂) (fun _ => []) (fun _ => []) [] M₂.k₁ z
  rw [mk_empty] at e
  simp only [emb₂, haltList_stk]
  rw [← e]
  have h2 := haltList_stk (comp M₁ M₂ c) z
  simp only [haltList] at h2 ⊢
  exact (congrArg (fun S => (⟨none, (M₁.initialState, M₂.initialState, none), S⟩ :
    (comp M₁ M₂ c).Cfg)) h2).symm

theorem update_haltList_empty (y : List (M₁.Γ M₁.k₁)) :
    Function.update (haltList M₁ y).stk M₁.k₁ [] = fun _ => [] := by
  rw [haltList_stk, Function.update_idem]
  funext k
  by_cases h : k = M₁.k₁
  · subst h; simp
  · simp [h]

end Ends

/-! ## The composite computes the composition -/

section Main

variable {M₁ M₂ : FinTM2} (c : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

theorem evals (x : List (M₁.Γ M₁.k₀)) (y : List (M₁.Γ M₁.k₁)) (z : List (M₂.Γ M₂.k₁))
    (n₁ n₂ : ℕ)
    (h₁ : (flip bind M₁.step)^[n₁] (some (initList M₁ x)) = some (haltList M₁ y))
    (h₂ : (flip bind M₂.step)^[n₂] (some (initList M₂ (y.map c))) = some (haltList M₂ z)) :
    (flip bind (comp M₁ M₂ c).step)^[n₂ + ((y.length + 1) + ((y.length + 1) + n₁))]
      (some (initList (comp M₁ M₂ c) x)) = some (haltList (comp M₁ M₂ c) z) := by
  set F := flip bind (comp M₁ M₂ c).step with hF
  -- phase 1
  have s1 : F^[n₁] (some (initList (comp M₁ M₂ c) x)) =
      some (cfgA c (M₁.initialState, M₂.initialState, none) (haltList M₁ y).stk (fun _ => []) []) := by
    rw [init_eq c x]
    exact iter_sim M₁.step (comp M₁ M₂ c).step (emb₁ c (M₂.initialState, none) (fun _ => []) [])
      (step_emb₁ c _ _ _) n₁ _ _ h₁
  -- phase A
  have hy : (haltList M₁ y).stk M₁.k₁ = y := by rw [haltList_stk]; simp
  have s2 : F^[y.length + 1]
      (some (cfgA c (M₁.initialState, M₂.initialState, none) (haltList M₁ y).stk (fun _ => []) [])) =
      some (cfgB c (M₁.initialState, M₂.initialState, none) (fun _ => []) (fun _ => [])
        (y.map c).reverse) := by
    have := runA c M₁.initialState M₂.initialState (fun _ => []) y _ [] hy
    rw [update_haltList_empty, List.append_nil] at this
    exact this
  -- phase B
  have s3 : F^[y.length + 1]
      (some (cfgB c (M₁.initialState, M₂.initialState, none) (fun _ => []) (fun _ => [])
        (y.map c).reverse)) =
      some (emb₂ c M₁.initialState (fun _ => []) (initList M₂ (y.map c))) := by
    have hlen : y.length = ((y.map c).reverse).length := by simp
    have := runB c M₁.initialState M₂.initialState (fun _ => []) ((y.map c).reverse) (fun _ => [])
    rw [← hlen] at this
    rw [this]
    simp only [emb₂, initList_stk, List.reverse_reverse, List.append_nil]
    rfl
  -- phase 2
  have s4 : F^[n₂] (some (emb₂ c M₁.initialState (fun _ => []) (initList M₂ (y.map c)))) =
      some (haltList (comp M₁ M₂ c) z) := by
    rw [iter_sim M₂.step (comp M₁ M₂ c).step (emb₂ c M₁.initialState (fun _ => []))
      (step_emb₂ c _ _) n₂ _ _ h₂, halt_eq]
  calc F^[n₂ + ((y.length + 1) + ((y.length + 1) + n₁))] (some (initList (comp M₁ M₂ c) x))
      = F^[n₂] (F^[y.length + 1] (F^[y.length + 1] (F^[n₁]
          (some (initList (comp M₁ M₂ c) x))))) := by
        simp only [Function.iterate_add_apply]
    _ = some (haltList (comp M₁ M₂ c) z) := by rw [s1, s2, s3, s4]

/-- **Sequential composition of TM2 computations with a step bound.** -/
noncomputable def outputsInTime (x : List (M₁.Γ M₁.k₀)) (y : List (M₁.Γ M₁.k₁))
    (z : List (M₂.Γ M₂.k₁)) (t₁ t₂ : ℕ) (h₁ : TM2OutputsInTime M₁ x (some y) t₁)
    (h₂ : TM2OutputsInTime M₂ (y.map c) (some z) t₂) :
    TM2OutputsInTime (comp M₁ M₂ c) x (some z) (t₁ + 2 * (y.length + 1) + t₂) where
  steps := h₂.steps + ((y.length + 1) + ((y.length + 1) + h₁.steps))
  evals_in_steps := evals c x y z h₁.steps h₂.steps h₁.evals_in_steps h₂.evals_in_steps
  steps_le_m := by have := h₁.steps_le_m; have := h₂.steps_le_m; omega

end Main

/-! ## Polynomial time -/

section Poly

theorem eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- A step bound can be raised. -/
def TM2OutputsInTime.mono {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {l' : Option (List (tm.Γ tm.k₁))}
    {m m' : ℕ} (h : TM2OutputsInTime tm l l' m) (hm : m ≤ m') : TM2OutputsInTime tm l l' m' :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hm⟩

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ}

/-- The symbol conversion between the output alphabet of `M₁` and the input alphabet of `M₂`. -/
def conv (hf : TM2ComputableAux αΓ βΓ) (hg : TM2ComputableAux βΓ γΓ) :
    hf.tm.Γ hf.tm.k₁ → hg.tm.Γ hg.tm.k₀ :=
  fun s => hg.inputAlphabet.symm (hf.outputAlphabet s)

theorem map_conv (hf : TM2ComputableAux αΓ βΓ) (hg : TM2ComputableAux βΓ γΓ) (w : List βΓ) :
    (w.map hf.outputAlphabet.invFun).map (conv hf hg) = w.map hg.inputAlphabet.invFun := by
  simp only [List.map_map]
  congr 1
  funext b
  simp [conv, Function.comp, Equiv.invFun_as_coe]

/-- **Polynomial-time computable functions compose** (given a polynomial bound on the middle word,
which every TM2 challenge of the release supplies; `compPoly` below removes it). -/
noncomputable def compOfBound (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) (q : Polynomial ℕ)
    (hq : ∀ a, (eb (f a)).length ≤ q.eval (ea a).length) :
    TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm := comp hf.tm hg.tm (conv hf.toTM2ComputableAux hg.toTM2ComputableAux)
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hf.time + 2 * (q + 1) + hg.time.comp q
  outputsFun a := by
    have h₁ := hf.outputsFun a
    have h₂ := hg.outputsFun (f a)
    rw [← map_conv hf.toTM2ComputableAux hg.toTM2ComputableAux] at h₂
    refine TM2OutputsInTime.mono (outputsInTime _ _ _ _ _ _ h₁ h₂) ?_
    simp only [List.length_map, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    have := hq a
    have := eval_mono_nat hg.time this
    omega

end Poly

/-! ## Output size is bounded by input size plus a constant times the number of steps -/

section Size

open TM2.Stmt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin

variable {K' : Type} [DecidableEq K'] [Fintype K'] {Γ' : K' → Type} {Λ' σ' : Type}

/-- Number of `push` instructions on the longest path of a statement. -/
def pushes : TM2.Stmt Γ' Λ' σ' → ℕ
  | push _ _ q => pushes q + 1
  | peek _ _ q => pushes q
  | pop _ _ q => pushes q
  | load _ q => pushes q
  | branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | goto _ => 0
  | halt => 0

/-- Total number of symbols on all stacks. -/
def size (S : ∀ k, List (Γ' k)) : ℕ := ∑ k, (S k).length

theorem size_update (S : ∀ k, List (Γ' k)) (k : K') (x : List (Γ' k)) :
    size (Function.update S k x) + (S k).length = size S + x.length := by
  have hpt : (fun k' => (Function.update S k x k').length) =
      Function.update (fun k' => (S k').length) k x.length := by
    funext k'
    by_cases h : k' = k
    · subst h; simp
    · simp [h]
  have hself : (fun k' => (S k').length) =
      Function.update (fun k' => (S k').length) k (S k).length := (Function.update_eq_self _ _).symm
  unfold size
  rw [hpt, Finset.sum_update_of_mem (Finset.mem_univ k)]
  conv_rhs => rw [hself, Finset.sum_update_of_mem (Finset.mem_univ k)]
  have : ∀ k' ∈ Finset.univ \ {k}, Function.update (fun k' => (S k').length) k (S k).length k' =
      (S k').length := fun k' hk' => by
    rw [Function.update_of_ne (by simpa using hk')]
  ring

theorem size_stepAux (q : TM2.Stmt Γ' Λ' σ') (v : σ') (S : ∀ k, List (Γ' k)) :
    size (TM2.stepAux q v S).stk ≤ size S + pushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := size_update S k (f v :: S k)
    simp only [TM2.stepAux, pushes, List.length_cons] at h1 h2 ⊢
    omega
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := size_update S k (S k).tail
    simp only [TM2.stepAux, pushes, List.length_tail] at h1 h2 ⊢
    omega
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ v S).trans (by omega)
    · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The push constant of a bundled machine. -/
def pushConst (tm : FinTM2) : ℕ := ∑ l, pushes (tm.m l)

theorem size_iter (tm : FinTM2) : ∀ (n : ℕ) (d d' : tm.Cfg),
    (flip bind tm.step)^[n] (some d) = some d' →
    size d'.stk ≤ size d.stk + n * pushConst tm
  | 0, d, d', h => by
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | n + 1, d, d', h => by
    rw [Function.iterate_succ_apply'] at h
    cases hn : (flip bind tm.step)^[n] (some d) with
    | none => rw [hn] at h; cases h
    | some dn =>
      have ih := size_iter tm n d dn hn
      rw [hn] at h
      simp only [flip, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨l, v, S⟩ := dn
      cases l with
      | none => simp [FinTM2.step, TM2.step] at h
      | some l =>
        simp only [FinTM2.step, TM2.step] at h
        cases Option.some.inj h
        have h1 := size_stepAux (tm.m l) v S
        have h2 : pushes (tm.m l) ≤ pushConst tm := by
          exact Finset.single_le_sum (f := fun l => pushes (tm.m l)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l)
        simp only at ih
        rw [Nat.add_mul, one_mul]
        omega

theorem size_update_empty (tm : FinTM2) (k : tm.K) (x : List (tm.Γ k)) :
    size (Function.update (fun k => ([] : List (tm.Γ k))) k x) = x.length := by
  have := size_update (fun k => ([] : List (tm.Γ k))) k x
  have h0 : size (fun k => ([] : List (tm.Γ k))) = 0 := by simp [size]
  simp only [List.length_nil, add_zero, h0, zero_add] at this
  exact this

/-- **Output length ≤ input length + (push constant) × (steps).** -/
theorem output_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁)) (m : ℕ)
    (h : TM2OutputsInTime tm l (some l') m) : l'.length ≤ l.length + m * pushConst tm := by
  have := size_iter tm h.steps _ _ h.evals_in_steps
  rw [haltList_stk, initList_stk, size_update_empty, size_update_empty] at this
  exact this.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

end Size

namespace Poly'

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ}

/-- **Polynomial-time computable functions compose** (no extra hypothesis: the middle word is
bounded by input length + a constant times the first machine's time). -/
noncomputable def compPoly (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) : TM2ComputableInPolyTime ea ec (g ∘ f) :=
  compOfBound hf hg (Polynomial.X + Polynomial.C (pushConst hf.tm) * hf.time) fun a => by
    have := output_length_le hf.tm _ _ _ (hf.outputsFun a)
    simp only [List.length_map] at this
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Nat.mul_comm] at this
    exact this

end Poly'

end TM2Compose

#print axioms TM2Compose.output_length_le
#print axioms TM2Compose.Poly'.compPoly

#print axioms TM2Compose.outputsInTime
#print axioms TM2Compose.compOfBound
