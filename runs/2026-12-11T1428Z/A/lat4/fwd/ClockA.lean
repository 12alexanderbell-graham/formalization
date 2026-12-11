import Machine4.Model

/-! Writer W1, part A: generic lemmas and the clocked machine. -/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

/-! ## Generic tape and `haltProb` lemmas (reproved after `Machine4.OneTapeA`) -/

theorem rd_wr' {Γ : Type} (t : List (Option Γ)) (i : ℕ) (s : Option Γ) (j : ℕ) :
    rd (wr t i s) j = if j = i then s else rd t j := by
  unfold rd wr
  by_cases hi : i < t.length
  · rw [if_pos hi, List.getElem?_set]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [Ne.symm hji, hji]
  · rw [if_neg hi]
    by_cases hji : j = i
    · subst hji
      rw [List.getElem?_append_right (by simp; omega)]
      simp
      rw [show j - (t.length + (j - t.length)) = 0 by omega]
      rfl
    · rw [if_neg hji]
      by_cases hjl : j < t.length
      · rw [List.append_assoc, List.getElem?_append_left hjl]
      · rw [List.append_assoc, List.getElem?_append_right (by omega)]
        have h1 : t[j]? = none := List.getElem?_eq_none (by omega)
        rw [h1]
        rcases Nat.lt_or_gt_of_ne hji with h | h
        · rw [List.getElem?_append_left (by simp; omega)]
          simp [List.getElem?_replicate]
          split_ifs <;> rfl
        · rw [List.getElem?_append_right (by simp; omega)]
          simp
          try rw [List.getElem?_eq_none (by simp; omega)]
          try rfl

theorem readT_writeT' (t : List Sym) (i : ℕ) (s : Sym) (j : ℕ) :
    readT (writeT t i s) j = if j = i then s else readT t j :=
  rd_wr' t i s j

theorem tapeContent_congr' : ∀ (t t' : List Sym), readT t = readT t' → tapeContent t = tapeContent t'
  | [], [], _ => rfl
  | [], b :: t', h => by
      have hb : b = none := by have := congrFun h 0; simpa [readT] using this.symm
      subst hb; simp [tapeContent]
  | a :: t, [], h => by
      have ha : a = none := by have := congrFun h 0; simpa [readT] using this
      subst ha; simp [tapeContent]
  | a :: t, b :: t', h => by
      have hab : a = b := by have := congrFun h 0; simpa [readT] using this
      subst hab
      have ht : readT t = readT t' := by
        funext j; have := congrFun h (j + 1); simpa [readT] using this
      have ih := tapeContent_congr' t t' ht
      cases a with
      | none => simp [tapeContent]
      | some v =>
        simp only [tapeContent, List.takeWhile_cons, Option.isSome_some, ↓reduceIte,
          List.filterMap_cons] at ih ⊢
        rw [ih]

theorem haltVal_nonneg' (k : Kind) (out : Bool) : 0 ≤ haltVal k out := by
  cases k <;> cases out <;> simp [haltVal]

theorem haltVal_le_one' (k : Kind) (out : Bool) : haltVal k out ≤ 1 := by
  cases k <;> cases out <;> simp [haltVal]

section NTMlemmas

variable {Γ : Type} (M : NTM Γ) (O : StatelessOracle) (x : List Bool) (out : Bool)

theorem hp_bounds : ∀ (N : ℕ) (c : M.Cfg), 0 ≤ M.haltProb O x out N c ∧ M.haltProb O x out N c ≤ 1 := by
  intro N
  induction N with
  | zero => intro c; simp only [NTM.haltProb]; exact ⟨haltVal_nonneg' _ _, haltVal_le_one' _ _⟩
  | succ N ih =>
    intro c
    simp only [NTM.haltProb]
    cases M.kind c.q
    · exact ih _
    · obtain ⟨a0, a1⟩ := ih { c with q := M.onFlip c.q false }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onFlip c.q true }
      constructor <;> nlinarith
    · obtain ⟨a0, a1⟩ := ih { c with q := M.onAnswer c.q true }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onAnswer c.q false }
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      constructor <;> nlinarith
    · exact ⟨haltVal_nonneg' _ _, haltVal_le_one' _ _⟩
    · exact ⟨haltVal_nonneg' _ _, haltVal_le_one' _ _⟩

theorem hp_succ : ∀ (N : ℕ) (c : M.Cfg), M.haltProb O x out N c ≤ M.haltProb O x out (N + 1) c := by
  intro N
  induction N with
  | zero =>
    intro c
    simp only [NTM.haltProb]
    cases M.kind c.q <;> simp only [haltVal, le_refl]
    · exact (hp_bounds M O x out 0 _).1
    · have h1 := haltVal_nonneg' (M.kind (M.onFlip c.q false)) out
      have h2 := haltVal_nonneg' (M.kind (M.onFlip c.q true)) out
      simp only [haltVal] at h1 h2
      linarith
    · have h1 := haltVal_nonneg' (M.kind (M.onAnswer c.q true)) out
      have h2 := haltVal_nonneg' (M.kind (M.onAnswer c.q false)) out
      simp only [haltVal] at h1 h2
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_nonneg p0 h1
      have := mul_nonneg (sub_nonneg.mpr p1) h2
      linarith
  | succ N ih =>
    intro c
    rw [NTM.haltProb, NTM.haltProb]
    cases M.kind c.q
    · exact ih _
    · have := ih { c with q := M.onFlip c.q false }
      have := ih { c with q := M.onFlip c.q true }
      linarith
    · have h1 := ih { c with q := M.onAnswer c.q true }
      have h2 := ih { c with q := M.onAnswer c.q false }
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_le_mul_of_nonneg_left h1 p0
      have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr p1)
      linarith
    · exact le_rfl
    · exact le_rfl

theorem hp_mono (c : M.Cfg) {N N' : ℕ} (h : N ≤ N') :
    M.haltProb O x out N c ≤ M.haltProb O x out N' c := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hp_succ M O x out _ c)

/-- A halted configuration keeps its value. -/
theorem hp_halted (c : M.Cfg) (h : M.kind c.q = .accept ∨ M.kind c.q = .reject) :
    ∀ N, M.haltProb O x out N c = haltVal (M.kind c.q) out := by
  intro N
  cases N with
  | zero => rfl
  | succ N => rcases h with h | h <;> simp only [NTM.haltProb, h]

/-- After halting within `N` on every path, the value is stable. -/
theorem hp_stable : ∀ (N : ℕ) (c : M.Cfg), M.haltsWithin x N c →
    ∀ j, M.haltProb O x out (N + j) c = M.haltProb O x out N c := by
  intro N
  induction N with
  | zero =>
    intro c h j
    rw [hp_halted M O x out c h, hp_halted M O x out c h]
  | succ N ih =>
    intro c h j
    rw [show N + 1 + j = (N + j) + 1 by omega]
    simp only [NTM.haltsWithin] at h
    simp only [NTM.haltProb]
    cases hk : M.kind c.q <;> rw [hk] at h <;> simp only []
    · exact ih _ h j
    · rw [ih _ (h false) j, ih _ (h true) j]
    · rw [ih _ (h true) j, ih _ (h false) j]

/-- The supremum of a monotone, eventually constant real sequence. -/
theorem iSup_eventually (f : ℕ → ℝ) (hm : ∀ N N', N ≤ N' → f N ≤ f N') (N0 : ℕ) (a : ℝ)
    (ha : ∀ N, N0 ≤ N → f N = a) : (⨆ N, f N) = a := by
  have hb : BddAbove (Set.range f) := ⟨a, by
    rintro _ ⟨N, rfl⟩
    calc f N ≤ f (max N N0) := hm _ _ (le_max_left _ _)
      _ = a := ha _ (le_max_right _ _)⟩
  apply le_antisymm
  · apply ciSup_le
    intro N
    calc f N ≤ f (max N N0) := hm _ _ (le_max_left _ _)
      _ = a := ha _ (le_max_right _ _)
  · rw [← ha N0 le_rfl]
    exact le_ciSup hb N0

/-- Runs of compute steps. -/
def Reach : ℕ → M.Cfg → M.Cfg → Prop
  | 0, c, c' => c' = c
  | s + 1, c, c' => M.kind c.q = .compute ∧ Reach s (M.stepCompute x c) c'

theorem reach_hp : ∀ (s : ℕ) (c c' : M.Cfg), Reach M x s c c' →
    ∀ N, M.haltProb O x out (N + s) c = M.haltProb O x out N c' := by
  intro s
  induction s with
  | zero => intro c c' h N; simp only [Reach] at h; subst h; rfl
  | succ s ih =>
    intro c c' h N
    obtain ⟨hk, h⟩ := h
    rw [show N + (s + 1) = (N + s) + 1 by omega]
    simp only [NTM.haltProb, hk]
    exact ih _ _ h N

theorem reach_hw : ∀ (s : ℕ) (c c' : M.Cfg), Reach M x s c c' →
    ∀ N, M.haltsWithin x N c' → M.haltsWithin x (N + s) c := by
  intro s
  induction s with
  | zero => intro c c' h N h'; simp only [Reach] at h; subst h; exact h'
  | succ s ih =>
    intro c c' h N h'
    obtain ⟨hk, h⟩ := h
    rw [show N + (s + 1) = (N + s) + 1 by omega]
    simp only [NTM.haltsWithin, hk]
    exact ih _ _ h N h'

theorem reach_trans : ∀ (s t : ℕ) (c c' c'' : M.Cfg), Reach M x s c c' → Reach M x t c' c'' →
    Reach M x (s + t) c c'' := by
  intro s
  induction s with
  | zero => intro t c c' c'' h h'; simp only [Reach] at h; subst h; simpa using h'
  | succ s ih =>
    intro t c c' c'' h h'
    obtain ⟨hk, h⟩ := h
    rw [show s + 1 + t = (s + t) + 1 by omega]
    exact ⟨hk, ih t _ _ _ h h'⟩

theorem reach_one (c : M.Cfg) (hk : M.kind c.q = .compute) : Reach M x 1 c (M.stepCompute x c) :=
  ⟨hk, rfl⟩

end NTMlemmas

/-! ## The clocked machine -/

inductive St (Q : Type) (E : ℕ) where
  | init
  | scan
  | rew
  | inc (j : Fin (E + 1))
  | reset (j : Fin E)
  | sim (q : Q)
  | pend (q : Q)
  | rej

def St.toSum {Q : Type} {E : ℕ} : St Q E → (Fin 4 ⊕ Fin (E + 1) ⊕ Fin E ⊕ Q ⊕ Q)
  | .init => .inl 0
  | .scan => .inl 1
  | .rew => .inl 2
  | .rej => .inl 3
  | .inc j => .inr (.inl j)
  | .reset j => .inr (.inr (.inl j))
  | .sim q => .inr (.inr (.inr (.inl q)))
  | .pend q => .inr (.inr (.inr (.inr q)))

theorem St.toSum_inj {Q : Type} {E : ℕ} : Function.Injective (St.toSum (Q := Q) (E := E)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [St.toSum]

instance St.fintype {Q : Type} [Fintype Q] {E : ℕ} : Fintype (St Q E) :=
  Fintype.ofInjective _ St.toSum_inj

section Machine

variable {Γ : Type} (M : NTM Γ) (E : ℕ)

abbrev G' (Γ : Type) := Γ ⊕ Unit

def markS {Γ : Type} : Option (G' Γ) := some (Sum.inr ())

def decS {Γ : Type} : Option (G' Γ) → Option Γ
  | some (Sum.inl g) => some g
  | _ => none

/-- Read the `i`-th symbol (by number) of a read vector. -/
def rdN (r : Fin (M.K + 1 + E) → Option (G' Γ)) (i : ℕ) : Option (G' Γ) :=
  if h : i < M.K + 1 + E then r ⟨i, h⟩ else none

/-- Tape actions: `M`'s tapes kept, the clock `fc`, digit `j` by `fd j`. -/
def act (r : Fin (M.K + 1 + E) → Option (G' Γ)) (fc : Option (G' Γ) × Move)
    (fd : ℕ → Option (G' Γ) × Move) : Fin (M.K + 1 + E) → Option (G' Γ) × Move :=
  fun i => if i.val < M.K then (r i, .stay) else if i.val = M.K then fc else fd (i.val - M.K - 1)

/-- Digits rewritten with what they read, moved by `mv`. -/
def dly (r : Fin (M.K + 1 + E) → Option (G' Γ)) (mv : ℕ → Move) : ℕ → Option (G' Γ) × Move :=
  fun j => (rdN M E r (M.K + 1 + j), mv j)

/-- `M`'s reads, decoded. -/
def mreads (r : Fin (M.K + 1 + E) → Option (G' Γ)) : Fin M.K → Option Γ :=
  fun i => decS (r ⟨i.val, by omega⟩)

def delta' : St M.Q E → Sym → (Fin (M.K + 1 + E) → Option (G' Γ)) → Sym →
    St M.Q E × Move × (Fin (M.K + 1 + E) → Option (G' Γ) × Move) × Sym × Move
  | .init, _, r, y => (.scan, .stay, act M E r (none, .right) (fun _ => (none, .right)), y, .stay)
  | .scan, some _, r, y =>
      (.scan, .right, act M E r (rdN M E r M.K, .stay) (fun _ => (markS, .right)), y, .stay)
  | .scan, none, r, y =>
      (.rew, .stay, act M E r (rdN M E r M.K, .stay) (fun _ => (markS, .left)), y, .stay)
  | .rew, _, r, y =>
      match rdN M E r (M.K + 1) with
      | some _ => (.rew, .left, act M E r (rdN M E r M.K, .stay) (dly M E r fun _ => .left), y, .stay)
      | none => (.inc 0, .stay, act M E r (rdN M E r M.K, .stay) (dly M E r fun _ => .right), y, .stay)
  | .inc j, _, r, y =>
      if h : j.val < E then
        match rdN M E r (M.K + 1 + j.val) with
        | some _ => (.inc 0, .stay, act M E r (markS, .right)
            (dly M E r fun i => if i = j.val then .right else .stay), y, .stay)
        | none => (.reset ⟨j.val, h⟩, .stay, act M E r (rdN M E r M.K, .stay)
            (dly M E r fun i => if i = j.val then .left else .stay), y, .stay)
      else (.sim M.start, .stay, act M E r (rdN M E r M.K, .left) (dly M E r fun _ => .stay), y, .stay)
  | .reset j, _, r, y =>
      match rdN M E r (M.K + 1 + j.val) with
      | some _ => (.reset j, .stay, act M E r (rdN M E r M.K, .stay)
          (dly M E r fun i => if i = j.val then .left else .stay), y, .stay)
      | none => (.inc ⟨j.val + 1, by omega⟩, .stay, act M E r (rdN M E r M.K, .stay)
          (dly M E r fun i => if i = j.val then .right else .stay), y, .stay)
  | .sim q, s, r, y =>
      match rdN M E r M.K with
      | none => (.rej, .stay, act M E r (rdN M E r M.K, .stay) (dly M E r fun _ => .stay), y, .stay)
      | some _ =>
        match M.delta q s (mreads M E r) y with
        | (q', mi, w, y', mq) =>
          (.sim q', mi, fun i => if h : i.val < M.K then ((w ⟨i.val, h⟩).1.map Sum.inl, (w ⟨i.val, h⟩).2)
            else if i.val = M.K then (rdN M E r M.K, .left) else (r i, .stay), y', mq)
  | .pend q, _, r, y =>
      match rdN M E r M.K with
      | none => (.rej, .stay, act M E r (rdN M E r M.K, .stay) (dly M E r fun _ => .stay), y, .stay)
      | some _ => (.sim q, .stay, act M E r (rdN M E r M.K, .left) (dly M E r fun _ => .stay), y, .stay)
  | .rej, _, r, y => (.rej, .stay, act M E r (rdN M E r M.K, .stay) (dly M E r fun _ => .stay), y, .stay)

def kind' : St M.Q E → Kind
  | .sim q => M.kind q
  | .rej => .reject
  | _ => .compute

def onFlip' : St M.Q E → Bool → St M.Q E
  | .sim q, b => .pend (M.onFlip q b)
  | _, _ => .rej

def onAnswer' : St M.Q E → Bool → St M.Q E
  | .sim q, b => .pend (M.onAnswer q b)
  | _, _ => .rej

/-- The clocked machine. -/
def clocked : NTM (G' Γ) where
  K := M.K + 1 + E
  Q := St M.Q E
  fintypeQ := @St.fintype _ M.fintypeQ _
  start := .init
  kind := kind' M E
  delta := delta' M E
  onFlip := onFlip' M E
  onAnswer := onAnswer' M E

end Machine

end Fwd4
