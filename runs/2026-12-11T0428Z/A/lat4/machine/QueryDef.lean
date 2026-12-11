import Machine4.IfaceC

/-!
# Writer Q, part 1: the machine `MM` and its generic lemmas (run 2026-12-11T0428Z)

`MM Z` (for `Z = ⟨M, T, q₀, emb, k₀, k₁⟩`) is a `ZTM` over `G Γ Δ = Γ ⊕ (Sym × Bool × Bool) ⊕ Δ` whose work
tapes are indexed by `Idx Z = Fin M.K ⊕ Option K` (through `ι Z : Idx Z ≃ Fin _`):
* `.inl i`: `M`'s work tape `i`;
* `.inr none` ("emu"): `M`'s query tape; absolute cell `p` holds `(readT qry p, p = 0, mark)`, the flag `p = 0`
  emulates the clamp of `M`'s query head at cell `0`, the mark remembers `M`'s query head during a query;
* `.inr (some k)`: `T`'s stack `k` (the cells `1, 2, …` right of the head hold the stack, top first).
The real query tape of `MM Z` is only written when asking, from cell `0`, and its head is at `0` otherwise.
A compute or flip step of `M` is one step of `MM Z`; a query step is a chain of compute steps (mark the head, go
to cell `0`, go to the first blank, copy the query onto stack `k₀` backwards, return to the mark, run `T`, write
stack `k₁` onto the real query tape, return its head, clear the stacks) and then one query step.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

namespace QY

/-! ## Generic `ZTM` facts (as in `Machine4.StageABase`) -/

section ZGen

variable {Γ : Type} (M : ZTM Γ) (O : StatelessOracle) (x : List Bool) (out : Bool)

theorem haltVal_nonneg (κ : Kind) (b : Bool) : 0 ≤ haltVal κ b := by
  cases κ <;> cases b <;> simp [haltVal]

theorem haltVal_le_one (κ : Kind) (b : Bool) : haltVal κ b ≤ 1 := by
  cases κ <;> cases b <;> simp [haltVal]

theorem hp_zero (c : M.Cfg) : M.haltProb O x out 0 c = haltVal (M.kind c.q) out := rfl

theorem hp_acc {c : M.Cfg} (h : M.kind c.q = .accept) (N : ℕ) :
    M.haltProb O x out N c = haltVal .accept out := by
  cases N <;> simp [ZTM.haltProb, h]

theorem hp_rej {c : M.Cfg} (h : M.kind c.q = .reject) (N : ℕ) :
    M.haltProb O x out N c = haltVal .reject out := by
  cases N <;> simp [ZTM.haltProb, h]

theorem hp_comp {c : M.Cfg} (h : M.kind c.q = .compute) (N : ℕ) :
    M.haltProb O x out (N + 1) c = M.haltProb O x out N (M.stepCompute x c) := by
  simp [ZTM.haltProb, h]

theorem hp_flip {c : M.Cfg} (h : M.kind c.q = .flip) (N : ℕ) :
    M.haltProb O x out (N + 1) c =
      (1 / 2) * M.haltProb O x out N { c with q := M.onFlip c.q false } +
      (1 / 2) * M.haltProb O x out N { c with q := M.onFlip c.q true } := by
  simp [ZTM.haltProb, h]

theorem hp_query {c : M.Cfg} (h : M.kind c.q = .query) (N : ℕ) :
    M.haltProb O x out (N + 1) c =
      O.prob (tapeContent c.qry) * M.haltProb O x out N { c with q := M.onAnswer c.q true } +
      (1 - O.prob (tapeContent c.qry)) * M.haltProb O x out N { c with q := M.onAnswer c.q false } := by
  simp [ZTM.haltProb, h]

theorem hw_acc {c : M.Cfg} (h : M.kind c.q = .accept) (N : ℕ) : M.haltsWithin x N c := by
  cases N <;> simp [ZTM.haltsWithin, h]

theorem hw_rej {c : M.Cfg} (h : M.kind c.q = .reject) (N : ℕ) : M.haltsWithin x N c := by
  cases N <;> simp [ZTM.haltsWithin, h]

theorem hw_comp {c : M.Cfg} (h : M.kind c.q = .compute) (N : ℕ) :
    M.haltsWithin x (N + 1) c ↔ M.haltsWithin x N (M.stepCompute x c) := by
  simp [ZTM.haltsWithin, h]

theorem hw_flip {c : M.Cfg} (h : M.kind c.q = .flip) (N : ℕ) :
    M.haltsWithin x (N + 1) c ↔ ∀ b, M.haltsWithin x N { c with q := M.onFlip c.q b } := by
  simp [ZTM.haltsWithin, h]

theorem hw_query {c : M.Cfg} (h : M.kind c.q = .query) (N : ℕ) :
    M.haltsWithin x (N + 1) c ↔ ∀ b, M.haltsWithin x N { c with q := M.onAnswer c.q b } := by
  simp [ZTM.haltsWithin, h]

theorem hp_nonneg : ∀ (N : ℕ) (c : M.Cfg), 0 ≤ M.haltProb O x out N c
  | 0, c => haltVal_nonneg _ _
  | N + 1, c => by
    have ih := hp_nonneg N
    have p0 := O.prob_nonneg (tapeContent c.qry)
    have p1 := O.prob_le_one (tapeContent c.qry)
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hp_comp M O x out hk]; exact ih _
    · rw [hp_flip M O x out hk]
      have := ih { c with q := M.onFlip c.q false }
      have := ih { c with q := M.onFlip c.q true }
      positivity
    · rw [hp_query M O x out hk]
      have := ih { c with q := M.onAnswer c.q false }
      have := ih { c with q := M.onAnswer c.q true }
      have : 0 ≤ 1 - O.prob (tapeContent c.qry) := by linarith
      positivity
    · rw [hp_acc M O x out hk]; exact haltVal_nonneg _ _
    · rw [hp_rej M O x out hk]; exact haltVal_nonneg _ _

theorem hp_le_one : ∀ (N : ℕ) (c : M.Cfg), M.haltProb O x out N c ≤ 1
  | 0, c => haltVal_le_one _ _
  | N + 1, c => by
    have ih := hp_le_one N
    have p0 := O.prob_nonneg (tapeContent c.qry)
    have p1 := O.prob_le_one (tapeContent c.qry)
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hp_comp M O x out hk]; exact ih _
    · rw [hp_flip M O x out hk]
      have := ih { c with q := M.onFlip c.q false }
      have := ih { c with q := M.onFlip c.q true }
      linarith
    · rw [hp_query M O x out hk]
      have h1 := ih { c with q := M.onAnswer c.q false }
      have h2 := ih { c with q := M.onAnswer c.q true }
      have : 0 ≤ 1 - O.prob (tapeContent c.qry) := by linarith
      have := mul_le_mul_of_nonneg_left h1 this
      have := mul_le_mul_of_nonneg_left h2 p0
      linarith
    · rw [hp_acc M O x out hk]; exact haltVal_le_one _ _
    · rw [hp_rej M O x out hk]; exact haltVal_le_one _ _

theorem hp_mono : ∀ (N : ℕ) (c : M.Cfg), M.haltProb O x out N c ≤ M.haltProb O x out (N + 1) c
  | 0, c => by
    have p0 := O.prob_nonneg (tapeContent c.qry)
    have p1 := O.prob_le_one (tapeContent c.qry)
    have hn := hp_nonneg M O x out 0
    rw [hp_zero]
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hp_comp M O x out hk]; simpa [haltVal] using hn _
    · rw [hp_flip M O x out hk]
      have := hn { c with q := M.onFlip c.q false }
      have := hn { c with q := M.onFlip c.q true }
      simp only [haltVal]; positivity
    · rw [hp_query M O x out hk]
      have := hn { c with q := M.onAnswer c.q false }
      have := hn { c with q := M.onAnswer c.q true }
      have : 0 ≤ 1 - O.prob (tapeContent c.qry) := by linarith
      simp only [haltVal]; positivity
    · rw [hp_acc M O x out hk]
    · rw [hp_rej M O x out hk]
  | N + 1, c => by
    have ih := hp_mono N
    have p0 := O.prob_nonneg (tapeContent c.qry)
    have p1 := O.prob_le_one (tapeContent c.qry)
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hp_comp M O x out hk, hp_comp M O x out hk]; exact ih _
    · rw [hp_flip M O x out hk, hp_flip M O x out hk]
      have := ih { c with q := M.onFlip c.q false }
      have := ih { c with q := M.onFlip c.q true }
      linarith
    · rw [hp_query M O x out hk, hp_query M O x out hk]
      have h1 := ih { c with q := M.onAnswer c.q false }
      have h2 := ih { c with q := M.onAnswer c.q true }
      have : 0 ≤ 1 - O.prob (tapeContent c.qry) := by linarith
      have := mul_le_mul_of_nonneg_left h1 this
      have := mul_le_mul_of_nonneg_left h2 p0
      linarith
    · rw [hp_acc M O x out hk, hp_acc M O x out hk]
    · rw [hp_rej M O x out hk, hp_rej M O x out hk]

theorem hp_mono' {N N' : ℕ} (h : N ≤ N') (c : M.Cfg) :
    M.haltProb O x out N c ≤ M.haltProb O x out N' c := by
  have hmono : Monotone fun n => M.haltProb O x out n c :=
    monotone_nat_of_le_succ fun n => hp_mono M O x out n _
  exact hmono h

theorem hw_mono : ∀ (N : ℕ) (c : M.Cfg), M.haltsWithin x N c → ∀ j, M.haltsWithin x (N + j) c
  | 0, c, h, j => by
    rcases h with h | h
    · exact hw_acc M x h _
    · exact hw_rej M x h _
  | N + 1, c, h, j => by
    have ih := hw_mono N
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hw_comp M x hk] at h
      rw [show N + 1 + j = (N + j) + 1 by omega, hw_comp M x hk]; exact ih _ h _
    · rw [hw_flip M x hk] at h
      rw [show N + 1 + j = (N + j) + 1 by omega, hw_flip M x hk]; exact fun b => ih _ (h b) _
    · rw [hw_query M x hk] at h
      rw [show N + 1 + j = (N + j) + 1 by omega, hw_query M x hk]; exact fun b => ih _ (h b) _
    · exact hw_acc M x hk _
    · exact hw_rej M x hk _

theorem hw_mono' {N N' : ℕ} {c : M.Cfg} (h : M.haltsWithin x N c) (hN : N ≤ N') :
    M.haltsWithin x N' c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN; exact hw_mono M x N c h j

/-- `j` deterministic compute steps lead from `c` to `c'`. -/
def Steps : ℕ → M.Cfg → M.Cfg → Prop
  | 0, c, c' => c = c'
  | j + 1, c, c' => M.kind c.q = .compute ∧ Steps j (M.stepCompute x c) c'

variable {M x}

theorem Steps.zero {c : M.Cfg} : Steps M x 0 c c := rfl

theorem Steps.one {c c' : M.Cfg} (h : M.kind c.q = .compute) (h' : M.stepCompute x c = c') :
    Steps M x 1 c c' := ⟨h, h'⟩

theorem Steps.trans : ∀ {a b : ℕ} {c c' c'' : M.Cfg}, Steps M x a c c' → Steps M x b c' c'' →
    Steps M x (a + b) c c''
  | 0, b, c, c', c'', h, h' => by cases h; simpa using h'
  | a + 1, b, c, c', c'', h, h' => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ⟨h.1, Steps.trans h.2 h'⟩

theorem Steps.trans' {a b n : ℕ} {c c' c'' : M.Cfg} (h : Steps M x a c c') (h' : Steps M x b c' c'')
    (hn : n = a + b) : Steps M x n c c'' := hn ▸ h.trans h'

theorem Steps.hp : ∀ {j : ℕ} {c c' : M.Cfg}, Steps M x j c c' → ∀ N,
    M.haltProb O x out (N + j) c = M.haltProb O x out N c'
  | 0, c, c', h, N => by cases h; rfl
  | j + 1, c, c', h, N => by
    rw [show N + (j + 1) = (N + j) + 1 by omega, hp_comp M O x out h.1]; exact Steps.hp h.2 N

theorem Steps.hp_le : ∀ {j : ℕ} {c c' : M.Cfg}, Steps M x j c c' → ∀ N,
    M.haltProb O x out N c ≤ M.haltProb O x out (N - j) c'
  | 0, c, c', h, N => by cases h; simp
  | j + 1, c, c', h, N => by
    cases N with
    | zero =>
      rw [hp_zero, h.1]
      exact hp_nonneg M O x out _ _
    | succ N =>
      rw [hp_comp M O x out h.1, show N + 1 - (j + 1) = N - j by omega]
      exact Steps.hp_le h.2 N

theorem Steps.hw : ∀ {j : ℕ} {c c' : M.Cfg}, Steps M x j c c' → ∀ N,
    M.haltsWithin x N c' → M.haltsWithin x (N + j) c
  | 0, c, c', h, N, h' => by cases h; exact h'
  | j + 1, c, c', h, N, h' => by
    rw [show N + (j + 1) = (N + j) + 1 by omega, hw_comp M x h.1]; exact Steps.hw h.2 N h'

end ZGen

/-! ## Tapes of reader A -/

theorem readT_writeT (t : List Sym) (i j : ℕ) (s : Sym) :
    readT (writeT t i s) j = if j = i then s else readT t j := by
  unfold readT writeT
  split_ifs with h1 h2 h2
  · subst h2; simp [h1]
  · rw [List.getElem?_set_ne (Ne.symm h2)]
  · subst h2
    rw [List.getElem?_append_right (by simp; omega)]
    simp [show j - (t.length + (j - t.length)) = 0 by omega]
  · rcases lt_or_ge j t.length with h3 | h3
    · rw [List.append_assoc, List.getElem?_append_left h3]
    · rw [List.getElem?_eq_none_iff.mpr h3]
      rw [List.append_assoc, List.getElem?_append_right h3]
      simp only [Option.getD_none]
      rcases lt_or_ge (j - t.length) (i - t.length) with h4 | h4
      · rw [List.getElem?_append_left (by simpa using h4)]; simp [h4]
      · rw [List.getElem?_append_right (by simpa using h4)]
        simp only [List.length_replicate]
        rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]; rfl

theorem readT_writeT_self (t : List Sym) (i j : ℕ) : readT (writeT t i (readT t i)) j = readT t j := by
  rw [readT_writeT]; split_ifs with h
  · subst h; rfl
  · rfl

theorem writeT_length (t : List Sym) (i : ℕ) (s : Sym) : (writeT t i s).length ≤ max t.length (i + 1) := by
  unfold writeT; split_ifs <;> simp <;> omega

theorem readT_nil (i : ℕ) : readT [] i = none := rfl

theorem readT_cons_zero (a : Sym) (t : List Sym) : readT (a :: t) 0 = a := rfl

theorem readT_cons_succ (a : Sym) (t : List Sym) (i : ℕ) : readT (a :: t) (i + 1) = readT t i := rfl

theorem tc_none (t : List Sym) : tapeContent (none :: t) = [] := by simp [tapeContent]

theorem tc_some (b : Bool) (t : List Sym) : tapeContent (some b :: t) = b :: tapeContent t := by
  simp [tapeContent, List.takeWhile_cons]

theorem tc_spec : ∀ t : List Sym, (∀ i (h : i < (tapeContent t).length), readT t i = some (tapeContent t)[i]) ∧
    readT t (tapeContent t).length = none ∧ (tapeContent t).length ≤ t.length
  | [] => ⟨fun i h => by simp [tapeContent] at h, rfl, by simp [tapeContent]⟩
  | none :: t => by
    rw [tc_none]; exact ⟨fun i h => by simp at h, rfl, by simp⟩
  | some b :: t => by
    obtain ⟨h1, h2, h3⟩ := tc_spec t
    rw [tc_some]
    refine ⟨fun i h => ?_, ?_, by simp; omega⟩
    · cases i with
      | zero => rfl
      | succ i => rw [readT_cons_succ]; simpa using h1 i (by simpa using h)
    · simpa [readT_cons_succ] using h2

theorem tapeContent_eq : ∀ (l : List Bool) (t : List Sym),
    (∀ i (hi : i < l.length), readT t i = some l[i]) → readT t l.length = none → tapeContent t = l
  | [], [], _, _ => rfl
  | [], a :: t, _, h => by
    simp [readT] at h; subst h; simp [tapeContent]
  | b :: l, [], h, _ => by
    have := h 0 (by simp); simp [readT] at this
  | b :: l, a :: t, h, h' => by
    have ha := h 0 (by simp); simp [readT] at ha; subst ha
    have ih := tapeContent_eq l t (fun i hi => by
      have := h (i + 1) (by simp; omega); simpa [readT] using this) (by simpa [readT] using h')
    simp only [tapeContent] at ih ⊢
    simp [List.takeWhile_cons]
    exact ih

/-! ## Alphabet, codes, tape moves -/

/-- The alphabet: `M`'s letters, emulated query cells, stack letters. -/
abbrev G (Γ Δ : Type) := Γ ⊕ (Sym × Bool × Bool) ⊕ Δ

section Codes

variable {Γ Δ : Type}

def decM : Option (G Γ Δ) → Option Γ
  | some (.inl g) => some g
  | _ => none

def decE : Option (G Γ Δ) → Sym × Bool × Bool
  | some (.inr (.inl e)) => e
  | _ => (none, false, false)

def decS : Option (G Γ Δ) → Option Δ
  | some (.inr (.inr a)) => some a
  | _ => none

def encM (a : Option Γ) : Option (G Γ Δ) := a.map Sum.inl

def encE (e : Sym × Bool × Bool) : Option (G Γ Δ) := some (.inr (.inl e))

def encS (a : Δ) : Option (G Γ Δ) := some (.inr (.inr a))

@[simp] theorem decM_encM (a : Option Γ) : decM (encM (Δ := Δ) a) = a := by cases a <;> rfl
@[simp] theorem decE_encE (e : Sym × Bool × Bool) : decE (encE (Γ := Γ) (Δ := Δ) e) = e := rfl
@[simp] theorem decS_encS (a : Δ) : decS (encS (Γ := Γ) a) = some a := rfl
@[simp] theorem decS_none : decS (none : Option (G Γ Δ)) = none := rfl
@[simp] theorem decE_none : decE (none : Option (G Γ Δ)) = (none, false, false) := rfl
@[simp] theorem decM_none : decM (none : Option (G Γ Δ)) = none := rfl

end Codes

/-- Write `w.1` under the head and move by `w.2` (as `ZTM.stepCompute`). -/
def mvT {A : Type} (t : ℤ → Option A) (w : Option A × SignType) : ℤ → Option A :=
  fun z => Function.update t 0 w.1 (z + w.2)

theorem mvT_apply {A : Type} (t : ℤ → Option A) (w : Option A × SignType) (z : ℤ) :
    mvT t w z = if z + w.2 = 0 then w.1 else t (z + w.2) := by
  simp only [mvT, Function.update_apply]

theorem mvT_self {A : Type} (t : ℤ → Option A) (m : SignType) (z : ℤ) : mvT t (t 0, m) z = t (z + m) := by
  rw [mvT_apply]; split_ifs with h
  · rw [h]
  · rfl

theorem mvT_nop {A : Type} (t : ℤ → Option A) : mvT t (t 0, 0) = t := by
  funext z; rw [mvT_self]; simp

/-! ## The stack machine's push bound -/

section Plen

variable {K Q Δ : Type} [Fintype K] [Fintype Q] [Fintype Δ]

def plen (T : Spec K Q Δ) (u : Q) (o : Option Δ) : ℕ :=
  match T.δ u o with
  | none => 0
  | some (_, pu) => Finset.univ.sup fun k => (pu k).length

/-- The longest list `T` ever pushes. -/
def PP (T : Spec K Q Δ) : ℕ := Finset.univ.sup fun p : Q × Option Δ => plen T p.1 p.2

theorem len_le_PP {T : Spec K Q Δ} {u u' : Q} {o : Option Δ} {pu : K → List Δ}
    (h : T.δ u o = some (u', pu)) (k : K) : (pu k).length ≤ PP T := by
  have h1 : (pu k).length ≤ plen T u o := by
    simp only [plen, h]
    exact Finset.le_sup (f := fun k => (pu k).length) (Finset.mem_univ k)
  exact h1.trans (Finset.le_sup (f := fun p : Q × Option Δ => plen T p.1 p.2) (Finset.mem_univ (u, o)))

end Plen

/-! ## The machine -/

/-- The states of `MM`. -/
inductive St (A U D : Type) (P : ℕ) where
  | init
  | sim (q : A)
  | goL (q : A)
  | goR (q : A)
  | cp0 (q : A)
  | cp (q : A)
  | ret (q : A)
  | pop1 (q : A) (u : U)
  | pop2 (q : A) (u : U)
  | push (q : A) (u : U) (o : Option D) (i : Fin (P + 1))
  | wA (q : A)
  | wB (q : A)
  | bk1 (q : A)
  | bk2 (q : A)
  | clr0 (q : A)
  | clr (q : A)
  | ask (q : A)
  deriving Fintype

/-- The data of the construction. -/
structure Dat (Γ K Q Δ : Type) where
  M : ZTM Γ
  T : Spec K Q Δ
  q₀ : Q
  emb : Bool → Δ
  k₀ : K
  k₁ : K

variable {Γ K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Δ] [DecidableEq Δ]

/-- Work-tape indices. -/
abbrev Idx (Z : Dat Γ K Q Δ) := Fin Z.M.K ⊕ Option K

def ι (Z : Dat Γ K Q Δ) : Idx Z ≃ Fin (Fintype.card (Idx Z)) := Fintype.equivFin _

/-- The state type. -/
abbrev SQ (Z : Dat Γ K Q Δ) := St Z.M.Q Q Δ (PP Z.T)

/-- The output of a transition. -/
abbrev Out (Z : Dat Γ K Q Δ) := SQ Z × Move × (Idx Z → Option (G Γ Δ) × SignType) × Sym × Move

def nop {I A : Type} (r : I → Option A) : I → Option A × SignType := fun j => (r j, 0)

def one {I A : Type} [DecidableEq I] (r : I → Option A) (j₀ : I) (w : Option A × SignType) :
    I → Option A × SignType := Function.update (nop r) j₀ w

/-- The move of the emulated query head (the flag says: absolute cell `0`). -/
def sg (m : Move) (fl : Bool) : SignType :=
  match m with
  | .left => if fl then 0 else -1
  | .stay => 0
  | .right => 1

/-- Writes of a simulated compute step of `M`. -/
def wSim (Z : Dat Γ K Q Δ) (r : Idx Z → Option (G Γ Δ))
    (o : Z.M.Q × Move × (Fin Z.M.K → Option Γ × SignType) × Sym × Move) (fl : Bool) :
    Idx Z → Option (G Γ Δ) × SignType
  | .inl i => (encM (o.2.2.1 i).1, (o.2.2.1 i).2)
  | .inr none => (encE (o.2.2.2.1, fl, false), sg o.2.2.2.2 fl)
  | .inr (some k) => (r (.inr (some k)), 0)

def popO (Z : Dat Γ K Q Δ) (u : Q) (r : Idx Z → Option (G Γ Δ)) : Option Δ :=
  match Z.T.rd u with
  | none => none
  | some k => decS (r (.inr (some k)))

def popW1 (Z : Dat Γ K Q Δ) (u : Q) (r : Idx Z → Option (G Γ Δ)) : Idx Z → Option (G Γ Δ) × SignType :=
  match Z.T.rd u with
  | none => nop r
  | some k => one r (.inr (some k)) (r (.inr (some k)), 1)

def popW2 (Z : Dat Γ K Q Δ) (u : Q) (r : Idx Z → Option (G Γ Δ)) : Idx Z → Option (G Γ Δ) × SignType :=
  match Z.T.rd u with
  | none => nop r
  | some k => one r (.inr (some k)) (none, 0)

/-- Push letter `i` (from the end) of `L`, if any. -/
def pushW (L : List Δ) (i : ℕ) (cur : Option (G Γ Δ)) : Option (G Γ Δ) × SignType :=
  if h : i < L.length then (encS (L[L.length - 1 - i]'(by omega)), -1) else (cur, 0)

def pushAll (Z : Dat Γ K Q Δ) (pu : K → List Δ) (i : ℕ) (r : Idx Z → Option (G Γ Δ)) :
    Idx Z → Option (G Γ Δ) × SignType
  | .inr (some k) => pushW (pu k) i (r (.inr (some k)))
  | j => (r j, 0)

def shW (Z : Dat Γ K Q Δ) (r : Idx Z → Option (G Γ Δ)) : Idx Z → Option (G Γ Δ) × SignType
  | .inr (some k) => (r (.inr (some k)), 1)
  | j => (r j, 0)

def clrW (Z : Dat Γ K Q Δ) (r : Idx Z → Option (G Γ Δ)) : Idx Z → Option (G Γ Δ) × SignType
  | .inr (some k) => if decS (r (.inr (some k))) = none then (r (.inr (some k)), 0) else (none, 1)
  | j => (r j, 0)

/-- The transition (on work tapes indexed by `Idx Z`). -/
def dl (Z : Dat Γ K Q Δ) : SQ Z → Sym → (Idx Z → Option (G Γ Δ)) → Sym → Out Z
  | .init, _, r, y => (.sim Z.M.start, .stay, one r (.inr none) (encE (none, true, false), 0), y, .stay)
  | .sim q, a, r, y =>
    match Z.M.kind q with
    | .query => (.goL q, .stay, one r (.inr none)
        (encE ((decE (r (.inr none))).1, (decE (r (.inr none))).2.1, true), 0), y, .stay)
    | _ => (.sim (Z.M.delta q a (fun i => decM (r (.inl i))) (decE (r (.inr none))).1).1,
        (Z.M.delta q a (fun i => decM (r (.inl i))) (decE (r (.inr none))).1).2.1,
        wSim Z r (Z.M.delta q a (fun i => decM (r (.inl i))) (decE (r (.inr none))).1)
          (decE (r (.inr none))).2.1, y, .stay)
  | .goL q, _, r, y =>
    if (decE (r (.inr none))).2.1 then (.goR q, .stay, nop r, y, .stay)
    else (.goL q, .stay, one r (.inr none) (r (.inr none), -1), y, .stay)
  | .goR q, _, r, y =>
    if (decE (r (.inr none))).1 = none then (.cp0 q, .stay, nop r, y, .stay)
    else (.goR q, .stay, one r (.inr none) (r (.inr none), 1), y, .stay)
  | .cp0 q, _, r, y =>
    if (decE (r (.inr none))).2.1 then (.ret q, .stay, nop r, y, .stay)
    else (.cp q, .stay, one r (.inr none) (r (.inr none), -1), y, .stay)
  | .cp q, _, r, y =>
    (if (decE (r (.inr none))).2.1 then .ret q else .cp q, .stay,
      Function.update (one r (.inr none) (r (.inr none), if (decE (r (.inr none))).2.1 then 0 else -1))
        (.inr (some Z.k₀)) (encS (Z.emb ((decE (r (.inr none))).1.getD false)), -1), y, .stay)
  | .ret q, _, r, y =>
    if (decE (r (.inr none))).2.2 then
      (.pop1 q Z.q₀, .stay,
        one r (.inr none) (encE ((decE (r (.inr none))).1, (decE (r (.inr none))).2.1, false), 0), y, .stay)
    else (.ret q, .stay, one r (.inr none) (r (.inr none), 1), y, .stay)
  | .pop1 q u, _, r, y => (.pop2 q u, .stay, popW1 Z u r, y, .stay)
  | .pop2 q u, _, r, y =>
    match Z.T.δ u (popO Z u r) with
    | none => (.wA q, .stay, popW2 Z u r, y, .stay)
    | some _ => (.push q u (popO Z u r) 0, .stay, popW2 Z u r, y, .stay)
  | .push q u o i, _, r, y =>
    match Z.T.δ u o with
    | none => (.wA q, .stay, nop r, y, .stay)
    | some (u', pu) =>
      if h : i.val < PP Z.T then (.push q u o ⟨i.val + 1, by omega⟩, .stay, pushAll Z pu i.val r, y, .stay)
      else (.pop1 q u', .stay, nop r, y, .stay)
  | .wA q, _, r, y => (.wB q, .stay, one r (.inr (some Z.k₁)) (r (.inr (some Z.k₁)), 1), y, .stay)
  | .wB q, _, r, y =>
    match decS (r (.inr (some Z.k₁))) with
    | some a => (.wB q, .stay, one r (.inr (some Z.k₁)) (r (.inr (some Z.k₁)), 1),
        some (decide (a = Z.emb true)), .right)
    | none => (.bk1 q, .stay, nop r, none, .stay)
  | .bk1 q, _, r, y => (.bk2 q, .stay, one r (.inr (some Z.k₁)) (r (.inr (some Z.k₁)), -1), y, .left)
  | .bk2 q, _, r, y =>
    match decS (r (.inr (some Z.k₁))) with
    | some _ => (.bk2 q, .stay, one r (.inr (some Z.k₁)) (r (.inr (some Z.k₁)), -1), y, .left)
    | none => (.clr0 q, .stay, nop r, y, .stay)
  | .clr0 q, _, r, y => (.clr q, .stay, shW Z r, y, .stay)
  | .clr q, _, r, y =>
    if ∀ k, decS (r (.inr (some k))) = none then (.ask q, .stay, nop r, y, .stay)
    else (.clr q, .stay, clrW Z r, y, .stay)
  | .ask q, _, r, y => (.ask q, .stay, nop r, y, .stay)

def kd (Z : Dat Γ K Q Δ) : SQ Z → Kind
  | .sim q =>
    match Z.M.kind q with
    | .query => .compute
    | .compute => .compute
    | .flip => .flip
    | .accept => .accept
    | .reject => .reject
  | .ask _ => .query
  | _ => .compute

def onF (Z : Dat Γ K Q Δ) : SQ Z → Bool → SQ Z
  | .sim q, b => .sim (Z.M.onFlip q b)
  | s, _ => s

def onA (Z : Dat Γ K Q Δ) : SQ Z → Bool → SQ Z
  | .ask q, b => .sim (Z.M.onAnswer q b)
  | s, _ => s

/-- The machine. -/
abbrev MM (Z : Dat Γ K Q Δ) : ZTM (G Γ Δ) where
  K := Fintype.card (Idx Z)
  Q := SQ Z
  fintypeQ := by letI := Z.M.fintypeQ; infer_instance
  start := .init
  kind := kd Z
  delta := fun s a r y =>
    ((dl Z s a (fun j => r (ι Z j)) y).1, (dl Z s a (fun j => r (ι Z j)) y).2.1,
      fun i => (dl Z s a (fun j => r (ι Z j)) y).2.2.1 ((ι Z).symm i),
      (dl Z s a (fun j => r (ι Z j)) y).2.2.2.1, (dl Z s a (fun j => r (ι Z j)) y).2.2.2.2)
  onFlip := onF Z
  onAnswer := onA Z

/-- The transition taken in a configuration. -/
def Dc (Z : Dat Γ K Q Δ) (x : List Bool) (c : (MM Z).Cfg) : Out Z :=
  dl Z c.q (x[c.inHead]?) (fun j => c.work (ι Z j) 0) (readT c.qry c.qryHead)

theorem stp {Z : Dat Γ K Q Δ} {x : List Bool} {c : (MM Z).Cfg} {s' : SQ Z} {mi : Move}
    {w : Idx Z → Option (G Γ Δ) × SignType} {y' : Sym} {mq : Move}
    (hk : kd Z c.q = .compute) (h : Dc Z x c = (s', mi, w, y', mq)) :
    ∃ c'', Steps (MM Z) x 1 c c'' ∧ c''.q = s' ∧ c''.inHead = mi.apply c.inHead ∧
      (∀ j, c''.work (ι Z j) = mvT (c.work (ι Z j)) (w j)) ∧
      c''.qry = writeT c.qry c.qryHead y' ∧ c''.qryHead = mq.apply c.qryHead := by
  refine ⟨(MM Z).stepCompute x c, Steps.one hk rfl, ?_⟩
  have e : (MM Z).stepCompute x c = ⟨(Dc Z x c).1, (Dc Z x c).2.1.apply c.inHead,
      fun i z => Function.update (c.work i) 0 ((Dc Z x c).2.2.1 ((ι Z).symm i)).1
        (z + ((Dc Z x c).2.2.1 ((ι Z).symm i)).2),
      writeT c.qry c.qryHead (Dc Z x c).2.2.2.1, (Dc Z x c).2.2.2.2.apply c.qryHead⟩ := rfl
  rw [e, h]
  refine ⟨rfl, rfl, fun j => ?_, rfl, rfl⟩
  show (fun z => Function.update (c.work (ι Z j)) 0 (w ((ι Z).symm (ι Z j))).1
    (z + (w ((ι Z).symm (ι Z j))).2)) = _
  rw [Equiv.symm_apply_apply]; rfl

end QY

end Machine4
