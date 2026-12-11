import Rev4.RevDefs
import Rev4.StackMachine

/-! # W2, part 1: the simulating stack machine (run 2026-12-11T1228Z)

Stacks: `inp` (the input, then the coins), `out`, and for each of reader A's three tapes `k`
(0 input, 1 work, 2 query) a left stack `L k` (cells left of the head, nearest on top) and a right
stack `R k` (cells right of the head, nearest on top). The head cell is kept in the control state.
A cell `c : Sym` is the two bits `enc c` (`none ↦ false, false`, `some b ↦ true, b`). -/

namespace Fwd4.PtcS
open Rev4

open ReaderLat4A StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

-- Run 2026-12-11T1428Z (annex LIV): was `deriving instance DecidableEq for Move`, which adds `ReaderLat4A.Move.ofNat`
-- to the environment; run 0428Z's `Machine4.OneTapeB` derives the same, so no module could import both chains (the
-- Corollary 1.4 closures need both). A named instance adds no declaration in reader A's namespace.
instance decEqMove : DecidableEq Move := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => Move.noConfusion h)

instance : Fintype Move := ⟨{.left, .stay, .right}, by intro x; cases x <;> simp⟩

/-- The stacks. -/
inductive Stk
  | inp
  | out
  | L (k : Fin 3)
  | R (k : Fin 3)
  deriving DecidableEq, Fintype

/-- The control states. -/
inductive SQ (Q : Type)
  | p0
  | p1 (f : Bool)
  | dr
  | t0
  | t1 (f : Bool)
  | ld0
  | ld1 (f : Bool)
  | run (q : Q) (s : Fin 3 → Sym)
  | mv (k : Fin 3) (ph : Option Bool) (q : Q) (s : Fin 3 → Sym) (m : Fin 3 → Move)
  | cl (j : Stk)
  | ea
  | eb (f : Bool)
  | ec

/-- An injection of the states into a finite type. -/
def SQ.toSum {Q : Type} : SQ Q → Unit ⊕ Bool ⊕ Unit ⊕ Unit ⊕ Bool ⊕ Unit ⊕ Bool ⊕
    (Q × (Fin 3 → Sym)) ⊕ (Fin 3 × Option Bool × Q × (Fin 3 → Sym) × (Fin 3 → Move)) ⊕ Stk ⊕ Unit ⊕ Bool ⊕ Unit
  | .p0 => .inl ()
  | .p1 f => .inr (.inl f)
  | .dr => .inr (.inr (.inl ()))
  | .t0 => .inr (.inr (.inr (.inl ())))
  | .t1 f => .inr (.inr (.inr (.inr (.inl f))))
  | .ld0 => .inr (.inr (.inr (.inr (.inr (.inl ())))))
  | .ld1 f => .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
  | .run q s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, s))))))))
  | .mv k ph q s m => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, ph, q, s, m)))))))))
  | .cl j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))))
  | .ea => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))
  | .eb f => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl f)))))))))))
  | .ec => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))))))

theorem SQ.toSum_inj {Q : Type} : Function.Injective (SQ.toSum (Q := Q)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [SQ.toSum]

noncomputable instance {Q : Type} [Fintype Q] : Fintype (SQ Q) :=
  Fintype.ofInjective _ SQ.toSum_inj

/-- Push `l` on stack `j` only. -/
def push1 (j : Stk) (l : List Bool) : Stk → List Bool := fun i => if i = j then l else []

/-- A cell as two bits. -/
def enc (c : Sym) : List Bool := [c.isSome, c.getD false]

/-- The cell read back from its two bits. -/
def cell : Bool → Option Bool → Sym
  | true, some b => some b
  | _, _ => none

def encL (l : List Sym) : List Bool := l.flatMap enc

/-- Cells `h-1, …, 0` of a tape. -/
def lftL (f : ℕ → Sym) : ℕ → List Sym
  | 0 => []
  | h + 1 => f h :: lftL f h

/-- After tape `k`'s move, the next tape's move (or the next simulated step). -/
def nxt {Q : Type} : Fin 3 → Q → (Fin 3 → Sym) → (Fin 3 → Move) → SQ Q
  | 0, q, s, m => .mv 1 none q s m
  | 1, q, s, m => .mv 2 none q s m
  | 2, q, s, _ => .run q s

/-- The order in which the stacks are emptied at the end. -/
def nextCl : Stk → Option Stk
  | .inp => some (.L 0)
  | .L k => some (.R k)
  | .R k => if k = 0 then some (.L 1) else if k = 1 then some (.L 2) else none
  | .out => none

variable (M : POTM)

def rd' : SQ M.Q → Option Stk
  | .p0 => some .inp
  | .p1 _ => some .inp
  | .dr => some .inp
  | .t0 => some (.L 0)
  | .t1 _ => some (.L 0)
  | .ld0 => some (.R 0)
  | .ld1 _ => some (.R 0)
  | .run q _ => match M.kind q with
    | .compute => some .inp
    | .flip => some .inp
    | .query => some .inp
    | _ => none
  | .mv k none _ _ m => match m k with
    | .stay => none
    | .right => some (.R k)
    | .left => some (.L k)
  | .mv k (some _) _ _ m => match m k with
    | .left => some (.L k)
    | _ => some (.R k)
  | .cl j => some j
  | .ea => some (.R 1)
  | .eb _ => some (.R 1)
  | .ec => some (.L 1)

def δ' : SQ M.Q → Option Bool → Option (SQ M.Q × Stk × List Bool)
  | .p0, some f => some (.p1 f, .inp, [])
  | .p0, none => some (.dr, .inp, [])
  | .p1 true, some b => some (.p0, .L 0, [true, b])
  | .p1 true, none => some (.dr, .inp, [])
  | .p1 false, some false => some (.t0, .inp, [])
  | .p1 false, some true => some (.dr, .inp, [])
  | .p1 false, none => some (.dr, .inp, [])
  | .dr, some _ => some (.dr, .inp, [])
  | .dr, none => some (.t0, .inp, [])
  | .t0, some f => some (.t1 f, .inp, [])
  | .t0, none => some (.ld0, .inp, [])
  | .t1 f, some b => some (.t0, .R 0, [f, b])
  | .t1 _, none => some (.t0, .inp, [])
  | .ld0, some f => some (.ld1 f, .inp, [])
  | .ld0, none => some (.run M.start ![none, none, none], .inp, [])
  | .ld1 f, o => some (.run M.start ![cell f o, none, none], .inp, [])
  | .run q s, o => match M.kind q with
    | .compute => match o with
      | some _ => match M.delta q (s 0) (s 1) (s 2) with
        | (q', w, y, mi, mw, mq) => some (.mv 0 none q' ![s 0, w, y] ![mi, mw, mq], .inp, [])
      | none => some (.cl .inp, .inp, [])
    | .flip => match o with
      | some _ => some (.run (M.onFlip q false) s, .inp, [])
      | none => some (.cl .inp, .inp, [])
    | .query => match o with
      | some _ => some (.run (M.onAnswer q false) s, .inp, [])
      | none => some (.cl .inp, .inp, [])
    | .accept => some (.ea, .L 1, enc (s 1))
    | .reject => some (.ea, .L 1, enc (s 1))
  | .mv k none q s m, o => match m k, o with
    | .stay, _ => some (nxt k q s m, .inp, [])
    | .right, none => some (nxt k q (Function.update s k none) m, .L k, enc (s k))
    | .right, some f => some (.mv k (some f) q s m, .L k, enc (s k))
    | .left, none => some (nxt k q s m, .inp, [])
    | .left, some f => some (.mv k (some f) q s m, .R k, enc (s k))
  | .mv k (some f) q s m, o => some (nxt k q (Function.update s k (cell f o)) m, .inp, [])
  | .cl j, some _ => some (.cl j, .inp, [])
  | .cl j, none => (nextCl j).map fun j' => (.cl j', .inp, [])
  | .ea, some f => some (.eb f, .inp, [])
  | .ea, none => some (.ec, .inp, [])
  | .eb f, some b => some (.ea, .L 1, [f, b])
  | .eb _, none => some (.ec, .inp, [])
  | .ec, some f => some (.ec, .out, [f])
  | .ec, none => some (.cl .inp, .inp, [])

/-- The stack machine (pushes are capped at four bits, which bounds the growth of the stacks). -/
def spec : Spec Stk (SQ M.Q) where
  rd := rd' M
  δ q o := (δ' M q o).map fun p => (p.1, push1 p.2.1 (p.2.2.take 4))

/-! ## One-step lemmas -/

theorem run_pop {q q' : SQ M.Q} {j k : Stk} {S : Stk → List Bool} {l : List Bool}
    (hr : rd' M q = some j) (hd : δ' M q (S j).head? = some (q', k, l)) (hl : l.length ≤ 4)
    (hjk : k ≠ j) :
    Runs (spec M) (.run q S)
      (.run q' (Function.update (Function.update S j (S j).tail) k (l ++ S k))) 1 := by
  apply Runs.single
  rw [step_run (spec M) q S q' (push1 k (l.take 4))]
  · congr 2
    funext i
    simp only [popS, spec, hr, push1, Function.update_apply, List.take_of_length_le hl]
    split_ifs <;> simp_all
  · simp [popS, spec, hr, hd]

theorem run_pop0 {q q' : SQ M.Q} {j k : Stk} {S : Stk → List Bool}
    (hr : rd' M q = some j) (hd : δ' M q (S j).head? = some (q', k, [])) :
    Runs (spec M) (.run q S) (.run q' (Function.update S j (S j).tail)) 1 := by
  apply Runs.single
  rw [step_run (spec M) q S q' (push1 k [])]
  · congr 2
    funext i
    simp only [popS, spec, hr, push1]
    split_ifs <;> simp_all
  · simp [popS, spec, hr, hd]

theorem run_nopop {q q' : SQ M.Q} {k : Stk} {S : Stk → List Bool} {l : List Bool}
    (hr : rd' M q = none) (hd : δ' M q none = some (q', k, l)) (hl : l.length ≤ 4) :
    Runs (spec M) (.run q S) (.run q' (Function.update S k (l ++ S k))) 1 := by
  apply Runs.single
  rw [step_run (spec M) q S q' (push1 k (l.take 4))]
  · congr 2
    funext i
    simp only [popS, spec, hr, push1, Function.update_apply, List.take_of_length_le hl]
    split_ifs <;> simp_all
  · simp [popS, spec, hr, hd]

theorem run_nopop0 {q q' : SQ M.Q} {k : Stk} {S : Stk → List Bool}
    (hr : rd' M q = none) (hd : δ' M q none = some (q', k, [])) :
    Runs (spec M) (.run q S) (.run q' S) 1 := by
  have := run_nopop M (S := S) hr hd (by simp)
  simpa using this

theorem run_halt {q : SQ M.Q} {j : Stk} {S : Stk → List Bool}
    (hr : rd' M q = some j) (hd : δ' M q (S j).head? = none) :
    Runs (spec M) (.run q S) (.done (Function.update S j (S j).tail)) 1 := by
  apply Runs.single
  rw [step_halt]
  · simp [popS, spec, hr]
  · simp [popS, spec, hr, hd]

/-! ## Growth of the stacks -/

def csize {K Q : Type} [Fintype K] : StackMachine.Cfg K Q → ℕ
  | .run _ S => ∑ k, (S k).length
  | .done S => ∑ k, (S k).length

theorem popS_size {K Q : Type} [Fintype K] [DecidableEq K] (N : Spec K Q) (q : Q)
    (S : K → List Bool) : ∑ k, ((popS N q S).2 k).length ≤ ∑ k, (S k).length := by
  unfold popS
  rcases N.rd q with _ | j
  · exact le_rfl
  · apply Finset.sum_le_sum
    intro i _
    simp only [Function.update_apply]
    split_ifs with h
    · subst h; simp
    · exact le_rfl

theorem step_size {K Q : Type} [Fintype K] [DecidableEq K] (N : Spec K Q) (b : ℕ)
    (hb : ∀ q o q' pu, N.δ q o = some (q', pu) → ∑ k, (pu k).length ≤ b) :
    ∀ c c', step N c = some c' → csize c' ≤ csize c + b := by
  intro c c' h
  cases c with
  | done S => simp [step] at h
  | run q S =>
    simp only [step] at h
    have hp := popS_size N q S
    rcases hd : N.δ q (popS N q S).1 with _ | ⟨q', pu⟩
    · rw [hd] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [csize]; omega
    · rw [hd] at h
      simp only [Option.some.injEq] at h
      subst h
      have := hb _ _ _ _ hd
      simp only [csize, List.length_append, Finset.sum_add_distrib]
      omega

theorem runs_size {K Q : Type} [Fintype K] [DecidableEq K] (N : Spec K Q) (b : ℕ)
    (hb : ∀ q o q' pu, N.δ q o = some (q', pu) → ∑ k, (pu k).length ≤ b) :
    ∀ (t : ℕ) (c c' : StackMachine.Cfg K Q), Runs N c c' t → csize c' ≤ csize c + b * t
  | 0, c, c', h => by
    simp only [Runs, Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | t + 1, c, c', h => by
    unfold Runs at h
    rw [Function.iterate_succ_apply] at h
    have e : flip bind (step N) (some c) = step N c := rfl
    rw [e] at h
    rcases hs : step N c with _ | c₁
    · rw [hs, iter_none] at h; cases h
    · rw [hs] at h
      have h1 := runs_size N b hb t c₁ c' h
      have h2 := step_size N b hb c c₁ hs
      rw [Nat.mul_succ]; omega

theorem push1_len (j : Stk) (l : List Bool) : ∑ k, (push1 j l k).length = l.length := by
  simp only [push1, apply_ite List.length, List.length_nil]
  rw [Finset.sum_ite_eq']
  simp

theorem spec_size : ∀ (c c' : StackMachine.Cfg Stk (SQ M.Q)) (t : ℕ), Runs (spec M) c c' t →
    csize c' ≤ csize c + 4 * t :=
  fun c c' t h => runs_size (spec M) 4 (by
    intro q o q' pu hd
    simp only [spec, Option.map_eq_some_iff] at hd
    obtain ⟨⟨a, j, l⟩, _, he⟩ := hd
    simp only [Prod.mk.injEq] at he
    rw [← he.2, push1_len]
    exact List.length_take_le 4 l) t c c' h

end Fwd4.PtcS
