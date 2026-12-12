import F3.Defs
import ConsistencyDefs.Turing

/-! # R2: a polynomial-time Mathlib `TM2` function is computed by reader F's machine (run 2026-12-11T2228Z).
Statements fixed. -/

namespace F3

open Turing

noncomputable section

open Turing


section R2
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The symbols (with their stack) that a statement can push. -/
def r2_pushed : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | TM2.Stmt.push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ r2_pushed q
  | TM2.Stmt.peek _ _ q => r2_pushed q
  | TM2.Stmt.pop _ _ q => r2_pushed q
  | TM2.Stmt.load _ q => r2_pushed q
  | TM2.Stmt.branch _ q₁ q₂ => r2_pushed q₁ ∪ r2_pushed q₂
  | TM2.Stmt.goto _ => ∅
  | TM2.Stmt.halt => ∅

omit [DecidableEq K] in
theorem r2_pushed_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (r2_pushed q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

variable (T : Set (Σ k, Γ k))

/-- The new alphabets: stack `none` holds the coins; stack `some k` holds the symbols of `T` on `k` (or junk). -/
def r2_Γ : Option K → Type
  | none => Bool
  | some k => Option {g : Γ k // (⟨k, g⟩ : Σ k, Γ k) ∈ T}

open Classical in
def r2_enc (k : K) (g : Γ k) : r2_Γ T (some k) :=
  if h : (⟨k, g⟩ : Σ k, Γ k) ∈ T then some ⟨g, h⟩ else none

omit [DecidableEq K] in
theorem r2_enc_mem (k : K) (g : Γ k) (h : (⟨k, g⟩ : Σ k, Γ k) ∈ T) :
    r2_enc T k g = (some ⟨g, h⟩ : Option {g : Γ k // (⟨k, g⟩ : Σ k, Γ k) ∈ T}) := dif_pos h

def r2_dec (k : K) (o : Option (r2_Γ T (some k))) : Option (Γ k) :=
  o.bind (fun x : Option {g : Γ k // (⟨k, g⟩ : Σ k, Γ k) ∈ T} => x.map Subtype.val)

def r2_tr : TM2.Stmt Γ Λ σ → TM2.Stmt (r2_Γ T) Λ σ
  | TM2.Stmt.push k f q => TM2.Stmt.push (some k) (fun v => r2_enc T k (f v)) (r2_tr q)
  | TM2.Stmt.peek k f q => TM2.Stmt.peek (some k) (fun v o => f v (r2_dec T k o)) (r2_tr q)
  | TM2.Stmt.pop k f q => TM2.Stmt.pop (some k) (fun v o => f v (r2_dec T k o)) (r2_tr q)
  | TM2.Stmt.load a q => TM2.Stmt.load a (r2_tr q)
  | TM2.Stmt.branch f q₁ q₂ => TM2.Stmt.branch f (r2_tr q₁) (r2_tr q₂)
  | TM2.Stmt.goto f => TM2.Stmt.goto f
  | TM2.Stmt.halt => TM2.Stmt.halt

def r2_stk (r : List Bool) (S : ∀ k, List (Γ k)) : ∀ k', List (r2_Γ T k')
  | none => r
  | some k => (S k).map (r2_enc T k)

def r2_cfg (r : List Bool) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (r2_Γ T) Λ σ :=
  ⟨c.l, c.var, r2_stk T r c.stk⟩

def r2_good (S : ∀ k, List (Γ k)) : Prop := ∀ k, ∀ g ∈ S k, (⟨k, g⟩ : Σ k, Γ k) ∈ T

theorem r2_stk_update (r : List Bool) (S : ∀ k, List (Γ k)) (k : K) (x : List (Γ k)) :
    r2_stk T r (Function.update S k x) =
      Function.update (r2_stk T r S) (some k) (x.map (r2_enc T k)) := by
  funext k'
  cases k' with
  | none => simp [r2_stk]; rfl
  | some j =>
    by_cases h : j = k
    · subst h; simp [r2_stk]
    · simp [r2_stk, h]

omit [DecidableEq K] in
theorem r2_dec_head (k : K) (l : List (Γ k)) (hl : ∀ g ∈ l, (⟨k, g⟩ : Σ k, Γ k) ∈ T) :
    r2_dec T k (l.map (r2_enc T k)).head? = l.head? := by
  cases l with
  | nil => rfl
  | cons g l =>
    have hg := hl g (by simp)
    rw [List.map_cons, List.head?_cons, r2_enc_mem T k g hg]
    rfl

theorem r2_good_update (S : ∀ k, List (Γ k)) (hS : r2_good T S) (k : K) (x : List (Γ k))
    (hx : ∀ g ∈ x, (⟨k, g⟩ : Σ k, Γ k) ∈ T) : r2_good T (Function.update S k x) := by
  intro j g hg
  by_cases h : j = k
  · subst h; simp at hg; exact hx g hg
  · rw [Function.update_of_ne h] at hg; exact hS _ _ hg

theorem r2_stepAux (r : List Bool) (q : TM2.Stmt Γ Λ σ) (hq : r2_pushed q ⊆ T) (v : σ)
    (S : ∀ k, List (Γ k)) (hS : r2_good T S) :
    TM2.stepAux (r2_tr T q) v (r2_stk T r S) = r2_cfg T r (TM2.stepAux q v S) ∧
      r2_good T (TM2.stepAux q v S).stk := by
  induction q generalizing v S with
  | push k f q ih =>
    have hq' : r2_pushed q ⊆ T := fun x hx => hq (Or.inr hx)
    have hf : (⟨k, f v⟩ : Σ k, Γ k) ∈ T := hq (Or.inl ⟨v, rfl⟩)
    have hS' : r2_good T (Function.update S k (f v :: S k)) := by
      refine r2_good_update T S hS k _ ?_
      intro g hg
      simp at hg
      rcases hg with rfl | hg
      · exact hf
      · exact hS _ _ hg
    obtain ⟨e, g⟩ := ih hq' v _ hS'
    refine ⟨?_, g⟩
    simp only [r2_tr, TM2.stepAux]
    rw [← e, r2_stk_update]
    rfl
  | peek k f q ih =>
    obtain ⟨e, g⟩ := ih (fun x hx => hq hx) (f v (S k).head?) S hS
    refine ⟨?_, g⟩
    simp only [r2_tr, TM2.stepAux]
    rw [← e]
    congr 2
    exact r2_dec_head T k (S k) (hS k)
  | pop k f q ih =>
    have hS' : r2_good T (Function.update S k (S k).tail) :=
      r2_good_update T S hS k _ (fun g hg => hS k g (List.mem_of_mem_tail hg))
    obtain ⟨e, g⟩ := ih (fun x hx => hq hx) (f v (S k).head?) _ hS'
    refine ⟨?_, g⟩
    simp only [r2_tr, TM2.stepAux]
    rw [← e, r2_stk_update]
    have h1 : r2_dec T k (r2_stk T r S (some k)).head? = (S k).head? := r2_dec_head T k (S k) (hS k)
    rw [h1]
    congr 2
    simp [r2_stk]
  | load a q ih =>
    obtain ⟨e, g⟩ := ih (fun x hx => hq hx) (a v) S hS
    exact ⟨e, g⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    obtain ⟨e₁, g₁⟩ := ih₁ (fun x hx => hq (Or.inl hx)) v S hS
    obtain ⟨e₂, g₂⟩ := ih₂ (fun x hx => hq (Or.inr hx)) v S hS
    simp only [r2_tr, TM2.stepAux]
    cases f v
    · exact ⟨e₂, g₂⟩
    · exact ⟨e₁, g₁⟩
  | goto f => exact ⟨rfl, hS⟩
  | halt => exact ⟨rfl, hS⟩

theorem r2_step (m : Λ → TM2.Stmt Γ Λ σ) (hm : ∀ l, r2_pushed (m l) ⊆ T) (r : List Bool)
    (c : TM2.Cfg Γ Λ σ) (hc : r2_good T c.stk) :
    TM2.step (fun l => r2_tr T (m l)) (r2_cfg T r c) = (TM2.step m c).map (r2_cfg T r) ∧
      ∀ c' ∈ TM2.step m c, r2_good T c'.stk := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact ⟨rfl, by simp [TM2.step]⟩
  | some l =>
    obtain ⟨e, g⟩ := r2_stepAux T r (m l) (hm l) v S hc
    refine ⟨?_, ?_⟩
    · show some _ = some _
      rw [← e]
    · intro c' hc'
      simp [TM2.step] at hc'
      subst hc'
      exact g

theorem r2_iter (m : Λ → TM2.Stmt Γ Λ σ) (hm : ∀ l, r2_pushed (m l) ⊆ T) (r : List Bool)
    (n : ℕ) (c : TM2.Cfg Γ Λ σ) (hc : r2_good T c.stk) :
    (fun o => o.bind (TM2.step (fun l => r2_tr T (m l))))^[n] (some (r2_cfg T r c)) =
      ((fun o => o.bind (TM2.step m))^[n] (some c)).map (r2_cfg T r) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Option.bind_some]
    obtain ⟨e, g⟩ := r2_step T m hm r c hc
    rw [e]
    cases h : TM2.step m c with
    | none =>
      simp only [Option.map_none]
      rw [Function.iterate_fixed (by rfl), Function.iterate_fixed (by rfl)]
      rfl
    | some c' =>
      simp only [Option.map_some]
      exact ih c' (g c' (by rw [h]; rfl))

end R2


section R2Main

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable {F : List Bool → List Bool}
  (A : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F)

/-- The symbols the simulated machine ever needs: those its program pushes, the input and the output symbols. -/
def r2_T : Set (Σ k, A.tm.Γ k) :=
  (⋃ l, r2_pushed (A.tm.m l)) ∪
    Set.range (fun b : Bool => (⟨A.tm.k₀, A.inputAlphabet.symm b⟩ : Σ k, A.tm.Γ k)) ∪
    Set.range (fun b : Bool => (⟨A.tm.k₁, A.outputAlphabet.symm b⟩ : Σ k, A.tm.Γ k))

theorem r2_T_finite : (r2_T A).Finite :=
  ((Set.finite_iUnion fun _ => r2_pushed_finite _).union (Set.finite_range _)).union (Set.finite_range _)

set_option warn.classDefReducibility false in
def r2_finΓ : ∀ k, Fintype (r2_Γ (r2_T A) k)
  | none => (inferInstance : Fintype Bool)
  | some k => by
    haveI : Finite (r2_T A) := (r2_T_finite A).to_subtype
    haveI : Finite {g : A.tm.Γ k // (⟨k, g⟩ : Σ k, A.tm.Γ k) ∈ r2_T A} :=
      Finite.of_injective (fun x => (⟨⟨k, x.1⟩, x.2⟩ : r2_T A)) (by
        intro a b h
        simp only [Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
        exact Subtype.ext h)
    haveI := Fintype.ofFinite {g : A.tm.Γ k // (⟨k, g⟩ : Σ k, A.tm.Γ k) ∈ r2_T A}
    exact (inferInstance : Fintype (Option {g : A.tm.Γ k // (⟨k, g⟩ : Σ k, A.tm.Γ k) ∈ r2_T A}))

def r2_out (o : r2_Γ (r2_T A) (some A.tm.k₁)) : Bool :=
  Option.elim (o : Option {g : A.tm.Γ A.tm.k₁ // (⟨A.tm.k₁, g⟩ : Σ k, A.tm.Γ k) ∈ r2_T A}) false
    (fun g => A.outputAlphabet g.1)

/-- The machine: `A.tm` on the alphabets restricted to `r2_T A`, plus a coin stack `none`. -/
def r2_machine : ReaderLat3F.Machine where
  K := Option A.tm.K
  Γ := r2_Γ (r2_T A)
  finΓ := r2_finΓ A
  Λ := A.tm.Λ
  σ := A.tm.σ
  main := A.tm.main
  initState := A.tm.initialState
  m := fun l => r2_tr (r2_T A) (A.tm.m l)
  kIn := some A.tm.k₀
  kRnd := none
  kOut := some A.tm.k₁
  in_ne_rnd := Option.some_ne_none _
  inSym := fun b => r2_enc (r2_T A) A.tm.k₀ (A.inputAlphabet.symm b)
  rndSym := fun b => show r2_Γ (r2_T A) none from b
  outRd := r2_out A

theorem r2_initList_self (l : List (A.tm.Γ A.tm.k₀)) : (initList A.tm l).stk A.tm.k₀ = l := by
  simp [initList]

theorem r2_initList_ne (l : List (A.tm.Γ A.tm.k₀)) (k : A.tm.K) (h : k ≠ A.tm.k₀) :
    (initList A.tm l).stk k = [] := by
  simp [initList, h]

theorem r2_haltList_self (l : List (A.tm.Γ A.tm.k₁)) : (haltList A.tm l).stk A.tm.k₁ = l := by
  simp [haltList]

theorem r2_init (w r : List Bool) :
    (r2_machine A).initCfg w r = r2_cfg (r2_T A) r (initList A.tm (w.map A.inputAlphabet.invFun)) := by
  unfold ReaderLat3F.Machine.initCfg r2_cfg
  congr 1
  funext k'
  cases k' with
  | none =>
    erw [Function.update_self]
    exact List.map_id r
  | some k =>
    erw [Function.update_of_ne (Option.some_ne_none k)]
    by_cases h : k = A.tm.k₀
    · subst h
      erw [Function.update_self]
      simp only [r2_stk, r2_initList_self, List.map_map]
      rfl
    · erw [Function.update_of_ne (fun e => h (Option.some_inj.1 e))]
      simp only [r2_stk, r2_initList_ne A _ k h]
      rfl

theorem r2_init_good (w : List Bool) :
    r2_good (r2_T A) (initList A.tm (w.map A.inputAlphabet.invFun)).stk := by
  intro k g hg
  by_cases h : k = A.tm.k₀
  · subst h
    rw [r2_initList_self] at hg
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg
    exact Or.inl (Or.inr ⟨b, rfl⟩)
  · rw [r2_initList_ne A _ k h] at hg
    simp at hg

theorem r2_out_map (l : List Bool) :
    (r2_stk (r2_T A) [] (haltList A.tm (l.map A.outputAlphabet.invFun)).stk (some A.tm.k₁)).map
      (r2_out A) = l := by
  simp only [r2_stk, r2_haltList_self, List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply]
  show r2_out A (r2_enc (r2_T A) A.tm.k₁ (A.outputAlphabet.symm b)) = b
  rw [r2_enc_mem (r2_T A) A.tm.k₁ _ (Or.inr ⟨b, rfl⟩)]
  simp [r2_out]

theorem r2_outputs (w r : List Bool) :
    (r2_machine A).OutputsWithin w r (A.time.eval w.length) (F w) := by
  have h := A.outputsFun w
  have e : (fun o => o.bind (TM2.step A.tm.m))^[h.steps]
      (some (initList A.tm (w.map A.inputAlphabet.invFun))) =
      some (haltList A.tm ((F w).map A.outputAlphabet.invFun)) := h.evals_in_steps
  refine ⟨h.steps, h.steps_le_m, r2_cfg (r2_T A) r (haltList A.tm ((F w).map A.outputAlphabet.invFun)),
    ?_, rfl, ?_⟩
  · unfold ReaderLat3F.Machine.run
    rw [r2_init]
    have := r2_iter (r2_T A) A.tm.m (fun l x hx => Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩))) r h.steps _
      (r2_init_good A w)
    exact this.trans (congrArg (Option.map (r2_cfg (r2_T A) r)) e)
  · exact r2_out_map A (F w)

end R2Main

end


theorem r2_run_none (M : ReaderLat3F.Machine) (c₀ c : M.Cfg) (n : ℕ)
    (h : M.run n c₀ = some c) (hl : c.l = none) (m : ℕ) : M.run (n + (m + 1)) c₀ = none := by
  unfold ReaderLat3F.Machine.run at *
  rw [add_comm, Function.iterate_add_apply, h, Function.iterate_succ_apply]
  have h1 : (some c).bind (Turing.TM2.step M.m) = none := by
    obtain ⟨l, v, S⟩ := c
    simp only at hl
    subst hl
    rfl
  rw [h1]
  exact Function.iterate_fixed rfl m


theorem machineF (F : List Bool → List Bool) (hF : Crypto.Complexity.TM2.PolyTimeStr F) :
    ∃ (M : ReaderLat3F.Machine) (p : Polynomial ℕ), M.PolyTime p ∧
      ∀ w r : List Bool, r.length = p.eval w.length → M.OutputsWithin w r (p.eval w.length) (F w) := by
  obtain ⟨A⟩ := hF
  refine ⟨r2_machine A, A.time, fun w r _ => ?_, fun w r _ => r2_outputs A w r⟩
  obtain ⟨n, hn, c, h1, h2, -⟩ := r2_outputs A w r
  exact ⟨n, hn, c, h1, h2⟩

theorem outputs_unique (M : ReaderLat3F.Machine) (w r : List Bool) (T T' : ℕ) (o o' : List Bool)
    (h : M.OutputsWithin w r T o) (h' : M.OutputsWithin w r T' o') : o = o' := by
  obtain ⟨n, -, c, hc, hl, ho⟩ := h
  obtain ⟨n', -, c', hc', hl', ho'⟩ := h'
  have key : n = n' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := r2_run_none M _ c n hc hl (n' - n - 1)
      rw [show n + (n' - n - 1 + 1) = n' by omega, hc'] at this
      exact absurd this (by simp)
    · have := r2_run_none M _ c' n' hc' hl' (n - n' - 1)
      rw [show n' + (n - n' - 1 + 1) = n by omega, hc] at this
      exact absurd this (by simp)
  subst key
  rw [hc] at hc'
  cases hc'
  rw [← ho, ← ho']

end F3

#print axioms F3.machineF
#print axioms F3.outputs_unique
