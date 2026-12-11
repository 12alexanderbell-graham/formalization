import Readings.Lat3A

/-! # X1, part A: an abstract deterministic stack machine and its transport to reader A's `Machine`

`AInstr L ι` / `astep`: a deterministic machine over an arbitrary label type `L` and stack index type `ι`
(binary stacks, `push`, three-way `pop`, `halt`). `transport`: for finite `L`, `ι`, the program becomes a
classical reader-A `Machine` (labels and stacks renamed through `Fintype.equivFin` and swaps), whose `reach` is
the point mass of the abstract run; a run that halts after `n` steps gives `TimeBound … n` and `successProb = 1`
for any `good` output. -/

namespace C3

open ReaderLat3A Classical

noncomputable section

inductive AInstr (L ι : Type) where
  | push (k : ι) (b : Bool) (nx : L)
  | pop (k : ι) (e f t : L)
  | halt

structure ACfg (L ι : Type) where
  l : L
  stk : ι → List Bool

variable {L ι : Type} [DecidableEq ι]

/-- One step of the abstract machine. -/
def astep (P : L → AInstr L ι) (c : ACfg L ι) : ACfg L ι :=
  match P c.l with
  | .push k b nx => ⟨nx, Function.update c.stk k (b :: c.stk k)⟩
  | .pop k e f t =>
      match c.stk k with
      | [] => ⟨e, c.stk⟩
      | b :: r => ⟨if b then t else f, Function.update c.stk k r⟩
  | .halt => c

section Basic

variable {P : L → AInstr L ι}

theorem astep_push {l : L} {s : ι → List Bool} {k : ι} {b : Bool} {nx : L} (h : P l = .push k b nx) :
    astep P ⟨l, s⟩ = ⟨nx, Function.update s k (b :: s k)⟩ := by
  simp [astep, h]

theorem astep_pop_nil {l : L} {s : ι → List Bool} {k : ι} {e f t : L} (h : P l = .pop k e f t)
    (hs : s k = []) : astep P ⟨l, s⟩ = ⟨e, s⟩ := by
  simp [astep, h, hs]

theorem astep_pop_cons {l : L} {s : ι → List Bool} {k : ι} {e f t : L} {b : Bool} {r : List Bool}
    (h : P l = .pop k e f t) (hs : s k = b :: r) :
    astep P ⟨l, s⟩ = ⟨if b then t else f, Function.update s k r⟩ := by
  simp [astep, h, hs]

theorem astep_halt {c : ACfg L ι} (h : P c.l = .halt) : astep P c = c := by
  simp [astep, h]

theorem iterate_halt {c : ACfg L ι} {n : ℕ} (h : P ((astep P)^[n] c).l = .halt) :
    ∀ t, n ≤ t → (astep P)^[t] c = (astep P)^[n] c := by
  intro t ht
  induction t with
  | zero => have : n = 0 := by omega
            subst this; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le ht with h' | h'
    · rw [h']
    · rw [Function.iterate_succ_apply', ih (by omega), astep_halt h]

/-- Total number of bits on the stacks. -/
def asize [Fintype ι] (c : ACfg L ι) : ℕ := ∑ i, (c.stk i).length

theorem sum_update_len [Fintype ι] (s : ι → List Bool) (k : ι) (v : List Bool) :
    ∑ i, (Function.update s k v i).length + (s k).length = ∑ i, (s i).length + v.length := by
  have h1 : (fun i => (Function.update s k v i).length) =
      Function.update (fun i => (s i).length) k v.length := by
    funext i
    exact Function.apply_update (fun _ => List.length) s k v i
  rw [h1, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ (fun i => (s i).length) (Finset.mem_univ k)]
  omega

theorem asize_step [Fintype ι] (c : ACfg L ι) : asize (astep P c) ≤ asize c + 1 := by
  obtain ⟨l, s⟩ := c
  unfold asize
  rcases h : P l with ⟨k, b, nx⟩ | ⟨k, e, f, t⟩ | _
  · rw [astep_push h]
    have := sum_update_len s k (b :: s k)
    simp only [List.length_cons] at this ⊢
    omega
  · rcases hs : s k with _ | ⟨b, r⟩
    · rw [astep_pop_nil h hs]; exact Nat.le_succ _
    · rw [astep_pop_cons h hs]
      have := sum_update_len s k r
      simp only [hs, List.length_cons] at this ⊢
      omega
  · rw [astep_halt (c := ⟨l, s⟩) h]; omega

theorem asize_iterate [Fintype ι] (c : ACfg L ι) (n : ℕ) : asize ((astep P)^[n] c) ≤ asize c + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := asize_step (P := P) ((astep P)^[n] c)
    omega

theorem stk_le_asize [Fintype ι] (c : ACfg L ι) (i : ι) : (c.stk i).length ≤ asize c :=
  Finset.single_le_sum (f := fun i => (c.stk i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

end Basic

/-! ## Reader A's machines are deterministic when classical -/

/-- The deterministic step of a classical reader-A machine. -/
def dstep (M : Machine) (c : Config M) : Config M :=
  match M.prog c.pc with
  | .halt => c
  | .push k b nx => { c with pc := nx, stk := Function.update c.stk k (b :: c.stk k), time := c.time + 1 }
  | .pop k e f tt =>
      match c.stk k with
      | [] => { c with pc := e, time := c.time + 1 }
      | b :: rest =>
        { c with pc := (if b then tt else f), stk := Function.update c.stk k rest, time := c.time + 1 }
  | .run _ _ _ => c

theorem trans_eq {M : Machine} (hM : IsClassical M) (O : Option Circuit) (c c' : Config M) :
    ReaderLat3A.trans M O c c' = if c' = dstep M c then 1 else 0 := by
  unfold ReaderLat3A.trans dstep
  rcases h : M.prog c.pc with ⟨k, b, nx⟩ | ⟨k, e, f, t⟩ | ⟨src, dst, nx⟩ | _
  · simp only
  · simp only
    split <;> rename_i heq <;> simp only [heq]
  · exact absurd h (hM _ _ _ _)
  · simp only

theorem reach_eq {M : Machine} (hM : IsClassical M) (O : Option Circuit) (x : List Bool) (t : ℕ)
    (c : Config M) : reach M O x t c = if c = (dstep M)^[t] (initConfig M x) then 1 else 0 := by
  induction t generalizing c with
  | zero => by_cases h : c = initConfig M x <;> simp [reach, h]
  | succ t ih =>
    simp only [reach, ih, trans_eq hM, Function.iterate_succ_apply']
    rw [tsum_eq_single ((dstep M)^[t] (initConfig M x))]
    · simp
    · intro b hb; simp [hb]

/-! ## Transport -/

variable {K S : ℕ} (P : L → AInstr L ι) (eL : L ≃ Fin (S + 1)) (eι : ι ≃ Fin (K + 2))

def trI : AInstr L ι → Instr (K + 2) (S + 1)
  | .push k b nx => .push (eι k) b (eL nx)
  | .pop k e f t => .pop (eι k) (eL e) (eL f) (eL t)
  | .halt => .halt

/-- The reader-A machine of an abstract program. -/
abbrev toM : Machine := ⟨K, S, fun j => trI eL eι (P (eL.symm j))⟩

theorem toM_classical : IsClassical (toM P eL eι) := by
  intro j src dst nx
  show trI eL eι (P (eL.symm j)) ≠ _
  rcases P (eL.symm j) <;> simp only [trI] <;> intro h <;> cases h

/-- The reader-A configuration of an abstract configuration at time `τ`. -/
def toR (c : ACfg L ι) (τ : ℕ) : Config (toM P eL eι) :=
  ⟨eL c.l, fun j => c.stk (eι.symm j), τ, 0⟩

theorem upd_comp (s : ι → List Bool) (k : ι) (v : List Bool) :
    (fun j => Function.update s k v (eι.symm j)) = Function.update (fun j => s (eι.symm j)) (eι k) v := by
  funext j
  by_cases hj : j = eι k
  · subst hj; simp
  · have : eι.symm j ≠ k := fun h => hj (by rw [← h]; simp)
    simp [Function.update_of_ne hj, Function.update_of_ne this]

theorem dstep_toR (c : ACfg L ι) (τ : ℕ) :
    dstep (toM P eL eι) (toR P eL eι c τ) =
      if P c.l = .halt then toR P eL eι c τ else toR P eL eι (astep P c) (τ + 1) := by
  obtain ⟨l, s⟩ := c
  have hp : (toM P eL eι).prog (toR P eL eι ⟨l, s⟩ τ).pc = trI eL eι (P l) := by
    simp [toM, toR]
  unfold dstep
  rw [hp]
  rcases h : P l with ⟨k, b, nx⟩ | ⟨k, e, f, t⟩ | _
  · rw [astep_push h]
    simp only [trI, reduceCtorEq, if_false, toR]
    congr 1
    funext j
    simp [Function.update_apply, Equiv.symm_apply_eq]
  · simp only [trI, reduceCtorEq, if_false]
    rcases hs : s k with _ | ⟨b, r⟩
    · rw [astep_pop_nil h hs]
      have : (toR P eL eι ⟨l, s⟩ τ).stk (eι k) = [] := by simp [toR, hs]
      rw [this]; simp [toR]
    · rw [astep_pop_cons h hs]
      have : (toR P eL eι ⟨l, s⟩ τ).stk (eι k) = b :: r := by simp [toR, hs]
      rw [this]
      simp only [toR]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> congr 1 <;> funext j <;>
        simp [Function.update_apply, Equiv.symm_apply_eq]
  · simp [trI]

theorem halted_toR (c : ACfg L ι) (τ : ℕ) : Halted (toR P eL eι c τ) ↔ P c.l = .halt := by
  unfold Halted
  show trI eL eι (P (eL.symm (eL c.l))) = _ ↔ _
  rw [Equiv.symm_apply_apply]
  rcases P c.l <;> simp [trI]

theorem iterate_toR (c0 : ACfg L ι) (n : ℕ) (hn : P ((astep P)^[n] c0).l = .halt) :
    ∀ t, ∃ τ, τ ≤ t ∧ τ ≤ n ∧
      (dstep (toM P eL eι))^[t] (toR P eL eι c0 0) = toR P eL eι ((astep P)^[t] c0) τ := by
  intro t
  induction t with
  | zero => exact ⟨0, le_rfl, Nat.zero_le _, rfl⟩
  | succ t ih =>
    obtain ⟨τ, h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply', h3, dstep_toR, Function.iterate_succ_apply']
    by_cases hh : P ((astep P)^[t] c0).l = .halt
    · rw [if_pos hh, astep_halt hh]
      exact ⟨τ, by omega, h2, rfl⟩
    · rw [if_neg hh]
      have : t < n := by
        by_contra hc
        exact hh (by rw [iterate_halt hn t (by omega)]; exact hn)
      exact ⟨τ + 1, by omega, by omega, rfl⟩

theorem init_toR (l₀ : L) (i₀ : ι) (hl : eL l₀ = 0) (hi : eι i₀ = 0) (x : List Bool) :
    initConfig (toM P eL eι) x = toR P eL eι ⟨l₀, fun i => if i = i₀ then x else []⟩ 0 := by
  unfold initConfig toR
  congr 1
  · exact Fin.ext (by rw [hl]; simp)
  funext j
  have : (j = inStack (toM P eL eι)) ↔ (eι.symm j = i₀) := by
    rw [Equiv.symm_apply_eq, hi]; rfl
  by_cases hj : eι.symm j = i₀
  · rw [if_pos (this.2 hj)]; simp [hj]
  · rw [if_neg (fun h => hj (this.1 h))]; simp [hj]

theorem transport_run (l₀ : L) (i₀ i₁ : ι) (hl : eL l₀ = 0) (hi₀ : eι i₀ = 0) (hi₁ : eι i₁ = 1)
    (x : List Bool) (n : ℕ)
    (hn : P ((astep P)^[n] ⟨l₀, fun i => if i = i₀ then x else []⟩).l = .halt) :
    TimeBound (toM P eL eι) none x n ∧ ∀ good : List Bool → Prop,
      good (((astep P)^[n] ⟨l₀, fun i => if i = i₀ then x else []⟩).stk i₁) →
      successProb (toM P eL eι) none x good = 1 := by
  set c0 : ACfg L ι := ⟨l₀, fun i => if i = i₀ then x else []⟩
  have hM := toM_classical P eL eι
  have hinit := init_toR P eL eι l₀ i₀ hl hi₀ x
  refine ⟨?_, ?_⟩
  · intro t c hc
    rw [reach_eq hM] at hc
    have hc' : c = (dstep (toM P eL eι))^[t] (initConfig (toM P eL eι) x) := by
      by_contra h; exact hc (if_neg h)
    obtain ⟨τ, -, h2, h3⟩ := iterate_toR P eL eι c0 n hn t
    rw [hc', hinit, h3]
    exact_mod_cast h2
  · intro good hg
    unfold successProb
    have key : ∀ t, (∑' c : Config (toM P eL eι),
        if Halted c ∧ good (c.stk (outStack (toM P eL eι))) then reach (toM P eL eι) none x t c else 0) =
        if Halted ((dstep (toM P eL eι))^[t] (initConfig (toM P eL eι) x)) ∧
          good (((dstep (toM P eL eι))^[t] (initConfig (toM P eL eι) x)).stk (outStack (toM P eL eι)))
        then 1 else 0 := by
      intro t
      rw [tsum_eq_single ((dstep (toM P eL eι))^[t] (initConfig (toM P eL eι) x))]
      · simp [reach_eq hM]
      · intro b hb; simp [reach_eq hM, hb]
    apply le_antisymm
    · refine iSup_le fun t => ?_
      rw [key]; split_ifs <;> simp
    · refine le_iSup_of_le n ?_
      rw [key]
      obtain ⟨τ, -, -, h3⟩ := iterate_toR P eL eι c0 n hn n
      rw [hinit, h3, if_pos]
      refine ⟨(halted_toR P eL eι _ _).2 hn, ?_⟩
      have : (toR P eL eι ((astep P)^[n] c0) τ).stk (outStack (toM P eL eι)) =
          ((astep P)^[n] c0).stk i₁ := by
        have h1 : eι.symm ⟨1, by omega⟩ = i₁ := eι.symm_apply_eq.2 (by rw [hi₁]; ext; simp)
        show ((astep P)^[n] c0).stk (eι.symm ⟨1, by omega⟩) = _
        rw [h1]
      rw [this]; exact hg

/-- **Transport**: a finite abstract program with start label `l₀`, input stack `i₀` and output stack `i₁ ≠ i₀`
is a classical reader-A machine; a halting abstract run gives the time bound and success. -/
theorem transport [Fintype L] [Fintype ι] (l₀ : L) (i₀ i₁ : ι) (h01 : i₀ ≠ i₁) :
    ∃ M : Machine, IsClassical M ∧ ∀ (x : List Bool) (n : ℕ),
      P ((astep P)^[n] ⟨l₀, fun i => if i = i₀ then x else []⟩).l = .halt →
      TimeBound M none x n ∧ ∀ good : List Bool → Prop,
        good (((astep P)^[n] ⟨l₀, fun i => if i = i₀ then x else []⟩).stk i₁) →
        successProb M none x good = 1 := by
  have hL : 0 < Fintype.card L := Fintype.card_pos_iff.2 ⟨l₀⟩
  have hι : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨i₀, i₁, h01⟩
  let e1 : L ≃ Fin (Fintype.card L - 1 + 1) := (Fintype.equivFin L).trans (finCongr (by omega))
  let eL : L ≃ Fin (Fintype.card L - 1 + 1) := e1.trans (Equiv.swap (e1 l₀) 0)
  let e2 : ι ≃ Fin (Fintype.card ι - 2 + 2) := (Fintype.equivFin ι).trans (finCongr (by omega))
  let e3 : ι ≃ Fin (Fintype.card ι - 2 + 2) := e2.trans (Equiv.swap (e2 i₀) 0)
  let e4 : ι ≃ Fin (Fintype.card ι - 2 + 2) := e3.trans (Equiv.swap (e3 i₁) 1)
  have hl : eL l₀ = 0 := by simp [eL]
  have h30 : e3 i₀ = 0 := by simp [e3]
  have h31 : e3 i₁ ≠ 0 := by rw [← h30]; exact fun h => h01 (e3.injective h).symm
  have hi₀ : e4 i₀ = 0 := by
    simp only [e4, Equiv.trans_apply]
    rw [h30, Equiv.swap_apply_of_ne_of_ne (Ne.symm h31) (by simp)]
  have hi₁ : e4 i₁ = 1 := by simp [e4]
  exact ⟨toM P eL e4, toM_classical P eL e4, fun x n hn =>
    transport_run P eL e4 l₀ i₀ i₁ hl hi₀ hi₁ x n hn⟩

end

end C3
