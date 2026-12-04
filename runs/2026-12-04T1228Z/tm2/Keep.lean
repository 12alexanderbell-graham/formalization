import Closure.TM2Compose

/-!
# Keep the rest of the input: run a TM2 computation on the first part of a pair code (general tool)

A polynomial-time decider that must look at a computed value *and* at another part of its input (a
verifier that recomputes a reduction `f x` and checks a witness `w` against it) needs a machine that
runs `f` on one part of the input and keeps the other part. Mathlib has no such combinator, and
sequential composition (`TM2Compose`) cannot provide it (a TM2 computation ends with every stack but
the output empty).

`keep hf` turns a polynomial-time `f : List Bool → List Bool` (identity encodings) into a
polynomial-time machine for `kf f`, with
`kf f (enc x ++ [false, false] ++ w) = enc (f x) ++ [false, false] ++ w` (`kf_enc`), where
`enc x = x.flatMap fun b => [true, b]` (the pair code of O105 reader A, `ReaderA.pairEncode`).

Construction: stacks `K ⊕ Bool` (`inr false`: input and output stack `W`; `inr true`: a temporary
stack), labels `Λ ⊕ Ph`. Phase 0 splits `x` off `W` onto the temporary stack, phase 1 moves it to the
inner machine's input stack (restoring the order), the inner machine runs (its `halt` jumps to phase
2), phase 2 moves its output to the temporary stack and pushes the end marker on `W`, phase 3 pushes
the output, pair-coded, on `W`. No `sorry`, no axioms beyond the standard ones.
-/

open Turing Computability StateTransition

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TM2Keep

open TM2 TM2.Stmt

/-! ## Word level -/

/-- Split a pair-coded word: `[true, b]` = a bit `b` of the first part; a `false` (and the bit after
it) ends the first part; the rest is the second part. Total on every word. -/
def sp : List Bool → List Bool × List Bool
  | [] => ([], [])
  | true :: r => (r.head?.getD false :: (sp r.tail).1, (sp r.tail).2)
  | false :: r => ([], r.tail)
termination_by u => u.length
decreasing_by simp only [List.length_tail, List.length_cons]; omega

/-- The pair code of the first part. -/
def enc (y : List Bool) : List Bool := y.flatMap fun b => [true, b]

/-- The function computed by `keep`. -/
def kf (f : List Bool → List Bool) (u : List Bool) : List Bool :=
  enc (f (sp u).1) ++ [false, false] ++ (sp u).2

theorem sp_enc (x w : List Bool) : sp (enc x ++ [false, false] ++ w) = (x, w) := by
  induction x with
  | nil => simp [enc, sp]
  | cons b x ih =>
    have e : enc (b :: x) ++ [false, false] ++ w = true :: b :: (enc x ++ [false, false] ++ w) := by
      simp [enc]
    rw [e, sp]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ih
    simp [ih]

theorem kf_enc (f : List Bool → List Bool) (x w : List Bool) :
    kf f (enc x ++ [false, false] ++ w) = enc (f x) ++ [false, false] ++ w := by
  simp only [kf, sp_enc]

theorem sp_length_le : ∀ (n : ℕ) (u : List Bool), u.length ≤ n → (sp u).1.length ≤ u.length
  | 0, u, h => by
    cases u with
    | nil => simp [sp]
    | cons a r => simp at h
  | n + 1, u, h => by
    match u with
    | [] => simp [sp]
    | false :: r => simp [sp]
    | true :: r =>
      have ih := sp_length_le n r.tail (by simp at h ⊢; omega)
      rw [sp]
      simp only [List.length_cons, List.length_tail] at ih ⊢
      omega

theorem enc_append (a b : List Bool) : enc (a ++ b) = enc a ++ enc b := by
  simp [enc]

/-! ## The machine -/

inductive Ph | p0 | p1 | p2 | p3
  deriving DecidableEq

instance : Fintype Ph where
  elems := {.p0, .p1, .p2, .p3}
  complete := by intro x; cases x <;> simp

section Machine

variable (A : TM2ComputableAux Bool Bool)

abbrev K := A.tm.K ⊕ Bool
abbrev Γ : K A → Type := Sum.elim A.tm.Γ (fun _ => Bool)
abbrev Λ := A.tm.Λ ⊕ Ph
abbrev σ := A.tm.σ × Option Bool
abbrev Stmt := TM2.Stmt (Γ A) (Λ A) (σ A)
abbrev kW : K A := Sum.inr false
abbrev kT : K A := Sum.inr true

/-- The inner machine's statements: `halt` jumps to phase 2. -/
def lift : TM2.Stmt A.tm.Γ A.tm.Λ A.tm.σ → Stmt A
  | push k f q => push (Sum.inl k) (fun s => f s.1) (lift q)
  | peek k f q => peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (lift q)
  | pop k f q => pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (lift q)
  | load a q => load (fun s => (a s.1, s.2)) (lift q)
  | branch f q₁ q₂ => branch (fun s => f s.1) (lift q₁) (lift q₂)
  | goto f => goto (fun s => Sum.inl (f s.1))
  | halt => goto (fun _ => Sum.inr .p2)

/-- Phase 0: split the first part off `W` onto the temporary stack. -/
def ph0 : Stmt A :=
  pop (kW A) (fun s o => (s.1, o))
    (branch (fun s => s.2.getD false)
      (pop (kW A) (fun s o => (s.1, o))
        (push (kT A) (fun s => s.2.getD false)
          (load (fun s => (s.1, none)) (goto fun _ => Sum.inr .p0))))
      (branch (fun s => s.2.isSome)
        (pop (kW A) (fun s _ => (s.1, none)) (goto fun _ => Sum.inr .p1))
        (goto fun _ => Sum.inr .p1)))

/-- Phase 1: the temporary stack onto the inner machine's input stack. -/
def ph1 : Stmt A :=
  pop (kT A) (fun s o => (s.1, o))
    (branch (fun s => s.2.isSome)
      (push (Sum.inl A.tm.k₀) (fun s => A.inputAlphabet.invFun (s.2.getD false))
        (load (fun s => (s.1, none)) (goto fun _ => Sum.inr .p1)))
      (goto fun _ => Sum.inl A.tm.main))

/-- Phase 2: the inner output onto the temporary stack, then the end marker on `W`. -/
def ph2 : Stmt A :=
  pop (Sum.inl A.tm.k₁) (fun s o => (s.1, o.map A.outputAlphabet))
    (branch (fun s => s.2.isSome)
      (push (kT A) (fun s => s.2.getD false)
        (load (fun s => (s.1, none)) (goto fun _ => Sum.inr .p2)))
      (push (kW A) (fun _ => false) (push (kW A) (fun _ => false) (goto fun _ => Sum.inr .p3))))

/-- Phase 3: the temporary stack, pair-coded, onto `W`. -/
def ph3 : Stmt A :=
  pop (kT A) (fun s o => (s.1, o))
    (branch (fun s => s.2.isSome)
      (push (kW A) (fun s => s.2.getD false) (push (kW A) (fun _ => true)
        (load (fun s => (s.1, none)) (goto fun _ => Sum.inr .p3))))
      halt)

def prog : Λ A → Stmt A
  | Sum.inl l => lift A (A.tm.m l)
  | Sum.inr .p0 => ph0 A
  | Sum.inr .p1 => ph1 A
  | Sum.inr .p2 => ph2 A
  | Sum.inr .p3 => ph3 A

/-- The machine. -/
def tmK : FinTM2 where
  K := K A
  kDecidableEq := inferInstance
  kFin := by haveI := A.tm.kFin; infer_instance
  k₀ := kW A
  k₁ := kW A
  Γ := Γ A
  Λ := Λ A
  main := Sum.inr .p0
  ΛFin := by haveI := A.tm.ΛFin; infer_instance
  σ := σ A
  initialState := (A.tm.initialState, none)
  σFin := by haveI := A.tm.σFin; infer_instance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog A

end Machine

/-! ## Stacks -/

section Stacks

variable (A : TM2ComputableAux Bool Bool)

def mk (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) : ∀ k : K A, List (Γ A k)
  | Sum.inl k => S k
  | Sum.inr false => W
  | Sum.inr true => T

@[simp] theorem mk_inl (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) (k : A.tm.K) :
    mk A S W T (Sum.inl k) = S k := rfl
@[simp] theorem mk_W (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) : mk A S W T (kW A) = W := rfl
@[simp] theorem mk_T (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) : mk A S W T (kT A) = T := rfl

theorem update_mk_inl (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) (k : A.tm.K) (x : List (A.tm.Γ k)) :
    Function.update (mk A S W T) (Sum.inl k) x = mk A (Function.update S k x) W T := by
  funext k'
  rcases k' with k' | b
  · by_cases h : k' = k
    · subst h
      exact (Function.update_self (β := fun k => List (Γ A k)) _ _ _).trans
        (Function.update_self k' x S).symm
    · exact (Function.update_of_ne (β := fun k => List (Γ A k)) (by simpa using h) _ _).trans
        (Function.update_of_ne (β := fun k => List (A.tm.Γ k)) h x S).symm
  · cases b <;> exact Function.update_of_ne (β := fun k => List (Γ A k)) Sum.inr_ne_inl _ _

theorem update_mk_W (S : ∀ k, List (A.tm.Γ k)) (W T W' : List Bool) :
    Function.update (mk A S W T) (kW A) W' = mk A S W' T := by
  funext k'
  rcases k' with k' | b
  · exact Function.update_of_ne (β := fun k => List (Γ A k)) Sum.inl_ne_inr _ _
  · cases b
    · exact Function.update_self (β := fun k => List (Γ A k)) _ _ _
    · exact Function.update_of_ne (β := fun k => List (Γ A k)) (fun h => absurd (Sum.inr.inj h) (by decide)) _ _

theorem update_mk_T (S : ∀ k, List (A.tm.Γ k)) (W T T' : List Bool) :
    Function.update (mk A S W T) (kT A) T' = mk A S W T' := by
  funext k'
  rcases k' with k' | b
  · exact Function.update_of_ne (β := fun k => List (Γ A k)) Sum.inl_ne_inr _ _
  · cases b
    · exact Function.update_of_ne (β := fun k => List (Γ A k)) (fun h => absurd (Sum.inr.inj h) (by decide)) _ _
    · exact Function.update_self (β := fun k => List (Γ A k)) _ _ _

theorem mk_empty : (mk A (fun _ => []) [] [] : ∀ k : K A, List (Γ A k)) = fun _ => [] := by
  funext k; rcases k with k | b
  · rfl
  · cases b <;> rfl

end Stacks

/-! ## The inner machine inside -/

section Sim

variable (A : TM2ComputableAux Bool Bool)

theorem stepAux_lift (q : TM2.Stmt A.tm.Γ A.tm.Λ A.tm.σ) (v : A.tm.σ) (o : Option Bool)
    (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) :
    TM2.stepAux (lift A q) (v, o) (mk A S W T) =
      ⟨some ((TM2.stepAux q v S).l.elim (Sum.inr .p2) Sum.inl),
        ((TM2.stepAux q v S).var, o), mk A (TM2.stepAux q v S).stk W T⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
    exact (congrArg (TM2.stepAux (lift A q) (v, o))
      (update_mk_inl A S W T k (f v :: S k))).trans (ih _ _)
  | peek k f q ih =>
    simp only [lift, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    exact (congrArg (TM2.stepAux (lift A q) (f v (S k).head?, o))
      (update_mk_inl A S W T k (S k).tail)).trans (ih _ _)
  | load a q ih =>
    simp only [lift, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => simp [lift, TM2.stepAux]
  | halt => simp [lift, TM2.stepAux]

/-- The inner machine's configuration inside (`halt` ↦ phase 2). -/
def emb (W : List Bool) (d : A.tm.Cfg) : (tmK A).Cfg :=
  ⟨some (d.l.elim (Sum.inr .p2) Sum.inl), (d.var, none), mk A d.stk W []⟩

theorem step_emb (W : List Bool) (d d' : A.tm.Cfg) (h : A.tm.step d = some d') :
    (tmK A).step (emb A W d) = some (emb A W d') := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    exact congrArg some (stepAux_lift A (A.tm.m l) v none S W [])

end Sim

/-! ## The four phases, one step at a time -/

section Phases

variable (A : TM2ComputableAux Bool Bool)

/-- A configuration in phase `p`. -/
def cf (p : Ph) (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) : (tmK A).Cfg :=
  ⟨some (Sum.inr p), (v, none), mk A S W T⟩

theorem step_cf (p : Ph) (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) :
    (tmK A).step (cf A p v S W T) = some (TM2.stepAux (prog A (Sum.inr p)) (v, none) (mk A S W T)) :=
  rfl

theorem s0_true (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (r T : List Bool) :
    (tmK A).step (cf A .p0 v S (true :: r) T) =
      some (cf A .p0 v S r.tail (r.head?.getD false :: T)) := by
  rw [step_cf]
  simp [cf, prog, ph0, TM2.stepAux, update_mk_W, update_mk_T, update_mk_inl]
  rfl

theorem s0_false (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (r T : List Bool) :
    (tmK A).step (cf A .p0 v S (false :: r) T) = some (cf A .p1 v S r.tail T) := by
  rw [step_cf]
  simp [cf, prog, ph0, TM2.stepAux, update_mk_W, update_mk_T, update_mk_inl]
  rfl

theorem s0_nil (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (T : List Bool) :
    (tmK A).step (cf A .p0 v S [] T) = some (cf A .p1 v S [] T) := by
  rw [step_cf]
  simp [cf, prog, ph0, TM2.stepAux, update_mk_W, update_mk_T, update_mk_inl]
  rfl

theorem s1_cons (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (W : List Bool) (b : Bool) (z : List Bool) :
    (tmK A).step (cf A .p1 v S W (b :: z)) =
      some (cf A .p1 v (Function.update S A.tm.k₀ (A.inputAlphabet.invFun b :: S A.tm.k₀)) W z) := by
  rw [step_cf]
  simp [cf, prog, ph1, TM2.stepAux, update_mk_W, update_mk_T, update_mk_inl]
  rfl

theorem s1_nil (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (W : List Bool) :
    (tmK A).step (cf A .p1 v S W []) =
      some ⟨some (Sum.inl A.tm.main), (v, none), mk A S W []⟩ := by
  rw [step_cf]
  simp [cf, prog, ph1, TM2.stepAux, update_mk_W, update_mk_T, update_mk_inl]
  rfl

theorem s2_cons (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) (a : A.tm.Γ A.tm.k₁)
    (y : List (A.tm.Γ A.tm.k₁)) (hy : S A.tm.k₁ = a :: y) :
    (tmK A).step (cf A .p2 v S W T) =
      some (cf A .p2 v (Function.update S A.tm.k₁ y) W (A.outputAlphabet a :: T)) := by
  rw [step_cf]
  simp [cf, prog, ph2, TM2.stepAux, update_mk_W, update_mk_T, update_mk_inl, hy]
  rfl

theorem s2_nil (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (W T : List Bool) (hy : S A.tm.k₁ = []) :
    (tmK A).step (cf A .p2 v S W T) =
      some (cf A .p3 v (Function.update S A.tm.k₁ []) (false :: false :: W) T) := by
  rw [step_cf]
  simp [cf, prog, ph2, TM2.stepAux, update_mk_W, update_mk_T, update_mk_inl, hy]
  rfl

theorem s3_cons (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (W : List Bool) (b : Bool) (z : List Bool) :
    (tmK A).step (cf A .p3 v S W (b :: z)) = some (cf A .p3 v S (true :: b :: W) z) := by
  rw [step_cf]
  simp [cf, prog, ph3, TM2.stepAux, update_mk_W, update_mk_T, update_mk_inl]
  rfl

theorem s3_nil (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) (W : List Bool) :
    (tmK A).step (cf A .p3 v S W []) = some ⟨none, (v, none), mk A S W []⟩ := by
  rw [step_cf]
  simp [cf, prog, ph3, TM2.stepAux, update_mk_W, update_mk_T, update_mk_inl]
  rfl

end Phases

/-! ## The four phases, whole loops -/

section Loops

variable (A : TM2ComputableAux Bool Bool)

theorem run0 (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) : ∀ (n : ℕ) (u T : List Bool), u.length ≤ n →
    (flip bind (tmK A).step)^[(sp u).1.length + 1] (some (cf A .p0 v S u T)) =
      some (cf A .p1 v S (sp u).2 ((sp u).1.reverse ++ T))
  | n, [], T, _ => by
    have e : sp [] = ([], []) := by simp [sp]
    rw [e]
    rw [TM2Compose.iter_succ_some, s0_nil]
    rfl
  | n, false :: r, T, _ => by
    have e : sp (false :: r) = ([], r.tail) := by rw [sp]
    rw [e]
    rw [TM2Compose.iter_succ_some, s0_false]
    rfl
  | 0, true :: r, T, h => by simp at h
  | n + 1, true :: r, T, h => by
    rw [sp]
    dsimp only
    rw [List.length_cons, TM2Compose.iter_succ_some, s0_true,
      run0 v S n r.tail _ (by simp at h ⊢; omega)]
    simp

theorem run1 (v : A.tm.σ) (W : List Bool) : ∀ (z : List Bool) (S : ∀ k, List (A.tm.Γ k)),
    (flip bind (tmK A).step)^[z.length + 1] (some (cf A .p1 v S W z)) =
      some ⟨some (Sum.inl A.tm.main), (v, none),
        mk A (Function.update S A.tm.k₀ (z.reverse.map A.inputAlphabet.invFun ++ S A.tm.k₀)) W []⟩
  | [], S => by
    rw [TM2Compose.iter_succ_some, s1_nil]
    simp [Function.update_eq_self]
  | b :: z, S => by
    rw [List.length_cons, TM2Compose.iter_succ_some, s1_cons, run1 v W z]
    simp [Function.update_idem]

theorem run2 (v : A.tm.σ) (W : List Bool) : ∀ (y : List (A.tm.Γ A.tm.k₁)) (S : ∀ k, List (A.tm.Γ k))
    (T : List Bool), S A.tm.k₁ = y →
    (flip bind (tmK A).step)^[y.length + 1] (some (cf A .p2 v S W T)) =
      some (cf A .p3 v (Function.update S A.tm.k₁ []) (false :: false :: W)
        ((y.map A.outputAlphabet).reverse ++ T))
  | [], S, T, hy => by
    rw [TM2Compose.iter_succ_some, s2_nil A v S W T hy]
    simp
  | a :: y, S, T, hy => by
    rw [List.length_cons, TM2Compose.iter_succ_some, s2_cons A v S W T a y hy,
      run2 v W y _ _ (by simp)]
    simp [Function.update_idem]

theorem run3 (v : A.tm.σ) (S : ∀ k, List (A.tm.Γ k)) : ∀ (z W : List Bool),
    (flip bind (tmK A).step)^[z.length + 1] (some (cf A .p3 v S W z)) =
      some ⟨none, (v, none), mk A S (enc z.reverse ++ W) []⟩
  | [], W => by
    rw [TM2Compose.iter_succ_some, s3_nil]
    simp [enc]
  | b :: z, W => by
    rw [List.length_cons, TM2Compose.iter_succ_some, s3_cons, run3 v S z]
    simp [enc]

end Loops

/-! ## Ends and the whole run -/

section Main

variable (A : TM2ComputableAux Bool Bool)

theorem init_eq (u : List Bool) :
    initList (tmK A) u = cf A .p0 A.tm.initialState (fun _ => []) u [] := by
  unfold initList cf
  congr 1
  funext k
  rcases k with k | b
  · rfl
  · cases b <;> rfl

theorem halt_eq (out : List Bool) :
    haltList (tmK A) out = ⟨none, (A.tm.initialState, none), mk A (fun _ => []) out []⟩ := by
  unfold haltList
  congr 1
  funext k
  rcases k with k | b
  · rfl
  · cases b <;> rfl

theorem upd_halt (y : List (A.tm.Γ A.tm.k₁)) :
    Function.update (haltList A.tm y).stk A.tm.k₁ [] = fun _ => [] := by
  rw [TM2Compose.haltList_stk, Function.update_idem]
  funext k
  by_cases h : k = A.tm.k₁
  · subst h; simp
  · simp [h]

theorem halt_k₁ (y : List (A.tm.Γ A.tm.k₁)) : (haltList A.tm y).stk A.tm.k₁ = y := by
  rw [TM2Compose.haltList_stk]; simp

theorem emb_init (W : List Bool) (l : List (A.tm.Γ A.tm.k₀)) :
    emb A W (initList A.tm l) = ⟨some (Sum.inl A.tm.main), (A.tm.initialState, none),
      mk A (Function.update (fun _ => []) A.tm.k₀ l) W []⟩ := by
  rw [← TM2Compose.initList_stk]; rfl

theorem evals (u : List Bool) (y : List (A.tm.Γ A.tm.k₁)) (n : ℕ)
    (h : (flip bind A.tm.step)^[n] (some (initList A.tm ((sp u).1.map A.inputAlphabet.invFun))) =
      some (haltList A.tm y)) :
    (flip bind (tmK A).step)^[(y.length + 1) + ((y.length + 1) + (n + (((sp u).1.length + 1) +
      ((sp u).1.length + 1))))] (some (initList (tmK A) u)) =
      some (haltList (tmK A) (enc (y.map A.outputAlphabet) ++ [false, false] ++ (sp u).2)) := by
  have s0 : (flip bind (tmK A).step)^[(sp u).1.length + 1] (some (initList (tmK A) u)) =
      some (cf A .p1 A.tm.initialState (fun _ => []) (sp u).2 ((sp u).1.reverse ++ [])) := by
    rw [init_eq]; exact run0 A _ _ u.length u [] le_rfl
  have s1 : (flip bind (tmK A).step)^[(sp u).1.length + 1]
      (some (cf A .p1 A.tm.initialState (fun _ => []) (sp u).2 ((sp u).1.reverse ++ []))) =
      some (emb A (sp u).2 (initList A.tm ((sp u).1.map A.inputAlphabet.invFun))) := by
    have := run1 A A.tm.initialState (sp u).2 ((sp u).1.reverse ++ []) (fun _ => [])
    have hl : ((sp u).1.reverse ++ []).length = (sp u).1.length := by simp
    rw [hl] at this
    rw [this, emb_init]
    simp
  have s2 : (flip bind (tmK A).step)^[n]
      (some (emb A (sp u).2 (initList A.tm ((sp u).1.map A.inputAlphabet.invFun)))) =
      some (cf A .p2 A.tm.initialState (haltList A.tm y).stk (sp u).2 []) :=
    TM2Compose.iter_sim A.tm.step (tmK A).step (emb A (sp u).2) (step_emb A (sp u).2) n _ _ h
  have s3 : (flip bind (tmK A).step)^[y.length + 1]
      (some (cf A .p2 A.tm.initialState (haltList A.tm y).stk (sp u).2 [])) =
      some (cf A .p3 A.tm.initialState (fun _ => []) (false :: false :: (sp u).2)
        (y.map A.outputAlphabet).reverse) := by
    rw [run2 A A.tm.initialState (sp u).2 y _ [] (halt_k₁ A y), upd_halt, List.append_nil]
  have s4 : (flip bind (tmK A).step)^[y.length + 1]
      (some (cf A .p3 A.tm.initialState (fun _ => []) (false :: false :: (sp u).2)
        (y.map A.outputAlphabet).reverse)) =
      some (haltList (tmK A) (enc (y.map A.outputAlphabet) ++ [false, false] ++ (sp u).2)) := by
    have := run3 A A.tm.initialState (fun _ => []) (y.map A.outputAlphabet).reverse
      (false :: false :: (sp u).2)
    have hl : ((y.map A.outputAlphabet).reverse).length = y.length := by simp
    rw [hl] at this
    rw [this, halt_eq]
    simp
  calc (flip bind (tmK A).step)^[(y.length + 1) + ((y.length + 1) + (n + (((sp u).1.length + 1) +
      ((sp u).1.length + 1))))] (some (initList (tmK A) u))
      = (flip bind (tmK A).step)^[y.length + 1] ((flip bind (tmK A).step)^[y.length + 1]
          ((flip bind (tmK A).step)^[n] ((flip bind (tmK A).step)^[(sp u).1.length + 1]
          ((flip bind (tmK A).step)^[(sp u).1.length + 1] (some (initList (tmK A) u)))))) := by
        simp only [Function.iterate_add_apply]
    _ = some (haltList (tmK A) (enc (y.map A.outputAlphabet) ++ [false, false] ++ (sp u).2)) := by
        rw [s0, s1, s2, s3, s4]

end Main

/-! ## Polynomial time -/

/-- **Keep the rest of the input.** A polynomial-time `f` gives a polynomial-time machine for
`kf f`: on `enc x ++ [false, false] ++ w` it outputs `enc (f x) ++ [false, false] ++ w`. -/
noncomputable def keep {f : List Bool → List Bool}
    (hf : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (kf f) where
  tm := tmK hf.toTM2ComputableAux
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2 * (Polynomial.X + 1) + hf.time +
    2 * (Polynomial.X + Polynomial.C (TM2Compose.pushConst hf.tm) * hf.time + 1)
  outputsFun u := by
    have h := hf.outputsFun (sp u).1
    have hy := TM2Compose.output_length_le hf.tm _ _ _ h
    have hx := sp_length_le u.length u le_rfl
    have ht := TM2Compose.eval_mono_nat hf.time hx
    have hs := h.steps_le_m
    have ev := evals hf.toTM2ComputableAux u _ h.steps h.evals_in_steps
    have hout : ((id (f (sp u).1)).map hf.outputAlphabet.invFun).map hf.outputAlphabet =
        f (sp u).1 := by
      simp [List.map_map]
    rw [hout] at ev
    have e1 : (List.map (Equiv.refl Bool).invFun (id u) :
        List ((tmK hf.toTM2ComputableAux).Γ (tmK hf.toTM2ComputableAux).k₀)) = u := List.map_id u
    have e2 : (List.map (Equiv.refl Bool).invFun (id (kf f u)) :
        List ((tmK hf.toTM2ComputableAux).Γ (tmK hf.toTM2ComputableAux).k₁)) = kf f u :=
      List.map_id _
    have hy' : (f (sp u).1).length ≤ (sp u).1.length +
        hf.time.eval (sp u).1.length * TM2Compose.pushConst hf.tm := by simpa using hy
    have hP : hf.time.eval (sp u).1.length * TM2Compose.pushConst hf.tm ≤
        TM2Compose.pushConst hf.tm * hf.time.eval u.length := by
      rw [Nat.mul_comm (TM2Compose.pushConst hf.tm)]; exact Nat.mul_le_mul_right _ ht
    simp only [id] at hs
    refine { steps := (List.map hf.outputAlphabet.invFun (id (f (sp u).1))).length + 1 +
              ((List.map hf.outputAlphabet.invFun (id (f (sp u).1))).length + 1 +
                (h.steps + ((sp u).1.length + 1 + ((sp u).1.length + 1))))
             evals_in_steps := ?_, steps_le_m := ?_ }
    · rw [e1, e2]; exact ev
    · simp only [id, List.length_map, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]
      omega

theorem keep_finite {f : List Bool → List Bool}
    (hf : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (h : ∀ k, Finite (hf.tm.Γ k)) : ∀ k, Finite ((keep hf).tm.Γ k) := by
  intro k
  rcases k with k | b
  · exact h k
  · change Finite Bool; infer_instance

end TM2Keep

#print axioms TM2Keep.keep
#print axioms TM2Keep.keep_finite
#print axioms TM2Keep.sp_enc
#print axioms TM2Keep.kf_enc
