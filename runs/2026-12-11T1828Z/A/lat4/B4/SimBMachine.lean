import B4.Defs
import Rev4.StackMachine

/-! # W2, part 1: the stack machine simulating reader B's machine (run 2026-12-11T1828Z)

Template: run 1228Z's `Rev4.spec` (`runs/2026-12-11T1228Z/A/lat4/rev/SimMachine.lean`).

Stacks: `inp` (the input, then the coins), `out`, and for each of reader B's three tapes `k` (0 input, 1 work,
2 query) a left stack `L k` (cells left of the head, nearest on top) and a right stack `R k` (cells right of the head,
nearest on top); an empty stack reads blank. A symbol is its three bits `symBits`. The head cells are kept in the
control state (`s : Fin 3 → Sym`).

Phases: parse (`p0`, `p1`, `dr`: read the self-delimited string, decode it three bits a symbol onto `L 0`), transfer
(`t0`: `L 0` to `R 0`), load the input head cell (`ld`), simulate (`run`, `mv`; an `ask` empties the query tape's
stacks with `ca`, `cb`), write the output and empty every other stack (`cl`). -/

namespace B4.SB

open ReaderLat4B StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Local instances on reader B's types (no global instance on a reader's type). -/
def symFintype : Fintype Sym := ⟨{.zero, .one, .sep, .neg, .blank}, by intro x; cases x <;> simp⟩

def mvDecEq : DecidableEq Mv := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => Mv.noConfusion h)

attribute [local instance] symFintype mvDecEq

def mvFintype : Fintype Mv := ⟨{.left, .right, .stay}, by intro x; cases x <;> simp⟩

attribute [local instance] mvFintype

/-- Up to two bits of a symbol read so far. -/
inductive Buf
  | b0
  | b1 (a : Bool)
  | b2 (a b : Bool)
  deriving DecidableEq, Fintype

def Buf.toList : Buf → List Bool
  | .b0 => []
  | .b1 a => [a]
  | .b2 a b => [a, b]

/-- The stacks. -/
inductive Stk
  | inp
  | out
  | L (k : Fin 3)
  | R (k : Fin 3)
  deriving DecidableEq, Fintype

/-- The control states. -/
inductive SQ (Q : Type)
  | p0 (u : Buf)
  | p1 (f : Bool) (u : Buf)
  | dr
  | t0
  | ld (u : Buf)
  | run (q : Q) (s : Fin 3 → Sym)
  | mv (k : Fin 3) (q : Q) (s : Fin 3 → Sym) (m : Fin 3 → Mv) (u : Buf)
  | ca (q : Q) (s : Fin 3 → Sym)
  | cb (q : Q) (s : Fin 3 → Sym)
  | cl (j : Stk)

/-- An injection of the states into a finite type. -/
def SQ.toSum {Q : Type} : SQ Q → Buf ⊕ (Bool × Buf) ⊕ Bool ⊕ Buf ⊕ (Fin 3 × Q × (Fin 3 → Sym)) ⊕
    (Fin 3 × Q × (Fin 3 → Sym) × (Fin 3 → Mv) × Buf) ⊕ Stk
  | .p0 u => .inl u
  | .p1 f u => .inr (.inl (f, u))
  | .dr => .inr (.inr (.inl false))
  | .t0 => .inr (.inr (.inl true))
  | .ld u => .inr (.inr (.inr (.inl u)))
  | .run q s => .inr (.inr (.inr (.inr (.inl (0, q, s)))))
  | .ca q s => .inr (.inr (.inr (.inr (.inl (1, q, s)))))
  | .cb q s => .inr (.inr (.inr (.inr (.inl (2, q, s)))))
  | .mv k q s m u => .inr (.inr (.inr (.inr (.inr (.inl (k, q, s, m, u))))))
  | .cl j => .inr (.inr (.inr (.inr (.inr (.inr j)))))

theorem SQ.toSum_inj {Q : Type} : Function.Injective (SQ.toSum (Q := Q)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [SQ.toSum]

noncomputable instance {Q : Type} [Fintype Q] : Fintype (SQ Q) :=
  Fintype.ofInjective _ SQ.toSum_inj

/-- Push `l` on stack `j` only. -/
def push1 (j : Stk) (l : List Bool) : Stk → List Bool := fun i => if i = j then l else []

/-- After tape `k`'s move, the next tape's move (or the next simulated step). -/
def nxt {Q : Type} : Fin 3 → Q → (Fin 3 → Sym) → (Fin 3 → Mv) → SQ Q
  | 0, q, s, m => .mv 1 q s m .b0
  | 1, q, s, m => .mv 2 q s m .b0
  | 2, q, s, _ => .run q s

/-- The stack a move reads the new head cell from. -/
def src : Mv → Fin 3 → Stk
  | .left, k => .L k
  | _, k => .R k

/-- The stack a move pushes the old head cell on. -/
def dst : Mv → Fin 3 → Stk
  | .left, k => .R k
  | _, k => .L k

/-- The order in which the stacks are emptied at the end. -/
def nextCl : Stk → Option Stk
  | .inp => some (.L 0)
  | .L k => some (.R k)
  | .R k => if k = 0 then some (.L 1) else if k = 1 then some (.L 2) else none
  | .out => none

variable (M : OracleTM)

def rd' : SQ M.Q → Option Stk
  | .p0 _ => some .inp
  | .p1 _ _ => some .inp
  | .dr => some .inp
  | .t0 => some (.L 0)
  | .ld _ => some (.R 0)
  | .run q s => match M.δ q (s 0) (s 1) (s 2) with
    | .flip _ => some .inp
    | _ => none
  | .mv k _ _ m .b0 => match m k with
    | .stay => none
    | .left => some (.L k)
    | .right => some (.R k)
  | .mv k _ _ m _ => some (src (m k) k)
  | .ca _ _ => some (.L 2)
  | .cb _ _ => some (.R 2)
  | .cl j => some j

def δ' : SQ M.Q → Option Bool → Option (SQ M.Q × Stk × List Bool)
  | .p0 u, some f => some (.p1 f u, .inp, [])
  | .p0 _, none => some (.dr, .inp, [])
  | .p1 true .b0, some b => some (.p0 (.b1 b), .inp, [])
  | .p1 true (.b1 a), some b => some (.p0 (.b2 a b), .inp, [])
  | .p1 true (.b2 a₁ a₂), some b => some (.p0 .b0, .L 0, (symBits (sym3 a₁ a₂ b)).reverse)
  | .p1 true _, none => some (.dr, .inp, [])
  | .p1 false _, some false => some (.t0, .inp, [])
  | .p1 false _, some true => some (.dr, .inp, [])
  | .p1 false _, none => some (.dr, .inp, [])
  | .dr, some _ => some (.dr, .inp, [])
  | .dr, none => some (.t0, .inp, [])
  | .t0, some b => some (.t0, .R 0, [b])
  | .t0, none => some (.ld .b0, .inp, [])
  | .ld .b0, some a => some (.ld (.b1 a), .inp, [])
  | .ld (.b1 a), some b => some (.ld (.b2 a b), .inp, [])
  | .ld (.b2 a b), some c => some (.run M.init ![sym3 a b c, .blank, .blank], .inp, [])
  | .ld _, none => some (.run M.init ![.blank, .blank, .blank], .inp, [])
  | .run q s, o => match M.δ q (s 0) (s 1) (s 2) with
    | .halt b => some (.cl .inp, .out, Rev4.outBits b)
    | .step q' a b mi mw mq => some (.mv 0 q' ![s 0, a, b] ![mi, mw, mq] .b0, .inp, [])
    | .flip g => some (.run (g (o.getD false)) s, .inp, [])
    | .ask g => some (.ca (g false) s, .inp, [])
  | .mv k q s m .b0, o => match m k, o with
    | .stay, _ => some (nxt k q s m, .inp, [])
    | .left, none => some (nxt k q (Function.update s k .blank) m, .R k, symBits (s k))
    | .left, some a => some (.mv k q s m (.b1 a), .R k, symBits (s k))
    | .right, none => some (nxt k q (Function.update s k .blank) m, .L k, symBits (s k))
    | .right, some a => some (.mv k q s m (.b1 a), .L k, symBits (s k))
  | .mv k q s m (.b1 a), some b => some (.mv k q s m (.b2 a b), .inp, [])
  | .mv k q s m (.b2 a b), some c => some (nxt k q (Function.update s k (sym3 a b c)) m, .inp, [])
  | .mv k q s m _, none => some (nxt k q (Function.update s k .blank) m, .inp, [])
  | .ca q s, some _ => some (.ca q s, .inp, [])
  | .ca q s, none => some (.cb q s, .inp, [])
  | .cb q s, some _ => some (.cb q s, .inp, [])
  | .cb q s, none => some (.run q (Function.update s 2 .blank), .inp, [])
  | .cl j, some _ => some (.cl j, .inp, [])
  | .cl j, none => (nextCl j).map fun j' => (.cl j', .inp, [])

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

/-! ## Growth of the stacks (as `Rev4.csize`, `Rev4.runs_size`) -/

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

end B4.SB
