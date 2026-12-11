import Machine4.QueryXdBEnc

/-!
# Writer QB, part 2: the stack machine and its time bound (run 2026-12-11T0828Z)

Adapted from run 2026-12-11T0428Z's `QueryXdM.lean` (writer F). Stacks: `0` input, `1` the rows reversed, `2` the
rows, `3` the output reversed, `4` the output, `5` the binary digits of the value being read.
* `start` pops the leading `1` (the pair node).
* copy mode (`par true p`): parse the list of rows on stack 0 and copy every bit to stack 1, until the end of the list.
* `mv`: move stack 1 onto stack 2 (the rows, in order).
* emit mode (`par false p`): parse a row on stack 2, then one entry of `b` on stack 0; the digits of every value
  (least significant first, as `Nat.bits`) are pushed on stack 5; at the end of a value, `fsh` pops them (most
  significant first) and emits reader B's code (`cB` of each digit, then `cB sep`; `cB zero` for the value `0`) on
  stack 3. Repeat until the end of the rows.
* `fl`: move stack 3 onto stack 4, halt.
-/

namespace Machine4
namespace QXdB

open Spec

/-! ## Generic facts on `Spec` runs (copied from `QueryXdM.lean`) -/

section Gen

variable {K Q Γ : Type} [DecidableEq K] {M : Spec K Q Γ}

theorem runs_refl (c : Spec.Cfg K Q Γ) : M.Runs c c 0 := rfl

theorem runs_trans {c c' c'' : Spec.Cfg K Q Γ} {a b : ℕ} (h₁ : M.Runs c c' a) (h₂ : M.Runs c' c'' b) :
    M.Runs c c'' (a + b) := by
  unfold Spec.Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem runs_single {c c' : Spec.Cfg K Q Γ} (h : M.step c = some c') : M.Runs c c' 1 := by
  simp only [Spec.Runs, Function.iterate_one, flip]
  exact h

theorem iter_none {α : Type} (f : α → Option α) : ∀ t : ℕ, (flip bind f)^[t] none = none
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply]; exact iter_none f t

theorem runs_done_unique_aux {c : Spec.Cfg K Q Γ} {S S' : K → List Γ} {t d : ℕ}
    (h : M.Runs c (.done S) t) (h' : M.Runs c (.done S') (t + d)) : S = S' := by
  unfold Spec.Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h] at h'
  cases d with
  | zero => simpa using h'
  | succ d =>
    rw [Function.iterate_succ_apply] at h'
    have e : flip bind M.step (some (Spec.Cfg.done S)) = none := rfl
    rw [e, iter_none] at h'
    cases h'

theorem runs_done_unique {c : Spec.Cfg K Q Γ} {S S' : K → List Γ} {t t' : ℕ}
    (h : M.Runs c (.done S) t) (h' : M.Runs c (.done S') t') : S = S' := by
  rcases le_total t t' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact runs_done_unique_aux h h'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (runs_done_unique_aux h' h).symm

theorem halts_of_pot (Φ : Q → (K → List Γ) → ℕ)
    (h : ∀ q S q' S', M.step (.run q S) = some (.run q' S') → Φ q' S' + 1 ≤ Φ q S)
    (h1 : ∀ q S, 1 ≤ Φ q S) :
    ∀ n q S, Φ q S ≤ n → ∃ t ≤ Φ q S, ∃ S', M.Runs (.run q S) (.done S') t := by
  intro n
  induction n with
  | zero => intro q S hn; have := h1 q S; omega
  | succ n ih =>
    intro q S hn
    rcases hs : M.step (.run q S) with _ | c'
    · simp [Spec.step] at hs
    · rcases c' with ⟨q', S'⟩ | S'
      · have hd := h q S q' S' hs
        obtain ⟨t, ht, S'', hr⟩ := ih q' S' (by omega)
        exact ⟨1 + t, by omega, S'', runs_trans (runs_single hs) hr⟩
      · exact ⟨1, h1 q S, S', runs_single hs⟩

end Gen

/-! ## The machine -/

/-- Which number is being read: a row index, a column index, an index of `b`, a modulus, a value
(`true`: in `b`). -/
inductive Ctx
  | ri | ci | bi | q (b : Bool) | v (b : Bool)
  deriving DecidableEq, Fintype

/-- Read from the input stack (in emit mode). -/
def Ctx.onB : Ctx → Bool
  | .ri => false | .ci => false | .bi => true | .q b => b | .v b => b

/-- A value (emitted). -/
def Ctx.isVal : Ctx → Bool
  | .v _ => true | _ => false

/-- Parser positions. -/
inductive Pos
  | RL | RE | CL | CE | BL | BE | Z (b : Bool) | Z1 (b : Bool) | Z2 (b : Bool)
  | NS (c : Ctx) | NB (c : Ctx) | NB1 (c : Ctx) | NB2 (c : Ctx)
  deriving DecidableEq, Fintype

/-- Read from the input stack (in emit mode). -/
def Pos.onB : Pos → Bool
  | .BL => true | .BE => true | .Z b => b | .Z1 b => b | .Z2 b => b
  | .NS c => c.onB | .NB c => c.onB | .NB1 c => c.onB | .NB2 c => c.onB
  | _ => false

/-- The position after a number. -/
def after : Ctx → Pos
  | .ri => .CL | .ci => .Z false | .bi => .Z true | .q b => .Z1 b | .v false => .CL | .v true => .RL

/-- Emit only for values. -/
def emitIf (c : Ctx) (l : List Bool) : List Bool := if c.isVal then l else []

/-- The result of a parser step: go on at a position, the end of the list of rows, or the end of a value (emit
mode: flush its digits). -/
inductive Res
  | go (p : Pos) | stop | flush (s : Bool)

/-- The end of a number. -/
def nsEnd (cp : Bool) : Ctx → Res
  | .v s => if cp then .go (after (.v s)) else .flush s
  | c => .go (after c)

/-- The grammar: the next step, and the digits pushed (emit mode). -/
def gram (cp : Bool) : Pos → Bool → Option (Res × List Bool)
  | .RL, true => some (.go .RE, [])
  | .RL, false => some (.stop, [])
  | .RE, true => some (.go (.NS .ri), [])
  | .CL, true => some (.go .CE, [])
  | .CL, false => some (.go (if cp then .RL else .BL), [])
  | .CE, true => some (.go (.NS .ci), [])
  | .BL, true => some (.go .BE, [])
  | .BE, true => some (.go (.NS .bi), [])
  | .Z b, true => some (.go (.NS (.q b)), [])
  | .Z1 b, true => some (.go (.Z2 b), [])
  | .Z2 b, false => some (.go (.NS (.v b)), [])
  | .NS c, false => some (nsEnd cp c, [])
  | .NS c, true => some (.go (.NB c), [])
  | .NB c, false => some (.go (.NS c), emitIf c [false])
  | .NB c, true => some (.go (.NB1 c), [])
  | .NB1 c, false => some (.go (.NB2 c), [])
  | .NB2 c, false => some (.go (.NS c), emitIf c [true])
  | _, _ => none

/-- States. -/
inductive St
  | start | par (cp : Bool) (p : Pos) | mv | fl | fsh (s first : Bool)
  deriving DecidableEq, Fintype

/-- The stack written by the parser. -/
def dst (cp : Bool) : Fin 6 := if cp then 1 else 5

/-- The stack read by the parser. -/
def rdk (cp : Bool) (p : Pos) : Fin 6 := if cp then 0 else if p.onB then 0 else 2

/-- Push `l` on stack `k`. -/
def push (k : Fin 6) (l : List Bool) : Fin 6 → List Bool := Function.update (fun _ => []) k l

/-- The machine. -/
def T : Spec (Fin 6) St Bool where
  rd q := match q with
    | .start => some 0
    | .par cp p => some (rdk cp p)
    | .mv => some 1
    | .fl => some 3
    | .fsh _ _ => some 5
  δ q o := match q, o with
    | .start, some true => some (.par true .RL, fun _ => [])
    | .start, _ => none
    | .par cp p, some b => match gram cp p b with
      | none => none
      | some (.go p', o) => some (.par cp p', push (dst cp) (if cp then [b] else o).reverse)
      | some (.stop, o) => some (if cp then .mv else .fl, push (dst cp) (if cp then [b] else o).reverse)
      | some (.flush s, _) => some (.fsh s true, fun _ => [])
    | .par _ _, none => none
    | .mv, some b => some (.mv, push 2 [b])
    | .mv, none => some (.par false .RL, fun _ => [])
    | .fl, some b => some (.fl, push 4 [b])
    | .fl, none => none
    | .fsh s _, some b => some (.fsh s false, push 3 (cB (bsym b)).reverse)
    | .fsh s first, none => some (.par false (after (.v s)), push 3 (flushOut first []).reverse)

/-! ## The time bound -/

/-- Weights of the stacks. -/
def wt (k : Fin 6) : ℕ := ![12, 11, 10, 1, 0, 4] k

/-- Weighted size of the stacks. -/
def W (S : Fin 6 → List Bool) : ℕ :=
  12 * (S 0).length + 11 * (S 1).length + 10 * (S 2).length + (S 3).length + 4 * (S 5).length

/-- Weights of the states. -/
def cst : St → ℕ
  | .start => 2 | .par true _ => 2 | .par false _ => 1 | .mv => 2 | .fl => 1 | .fsh _ true => 8
  | .fsh _ false => 5

/-- The potential. -/
def pot (q : St) (S : Fin 6 → List Bool) : ℕ := cst q + W S

theorem W_append (A B : Fin 6 → List Bool) : W (fun j => A j ++ B j) = W A + W B := by
  simp only [W, List.length_append]; ring

theorem W_push (k : Fin 6) (l : List Bool) : W (push k l) = wt k * l.length := by
  fin_cases k <;> simp [W, push, wt, Function.update]

theorem W_update (S : Fin 6 → List Bool) (k : Fin 6) (b : Bool) (r : List Bool) (h : S k = b :: r) :
    W (Function.update S k r) + wt k = W S := by
  fin_cases k <;> simp_all [W, wt, Function.update] <;> ring

theorem W_nil : W (fun _ => []) = 0 := rfl

theorem emitIf_len (c : Ctx) (l : List Bool) : (emitIf c l).length ≤ l.length := by
  unfold emitIf; split <;> simp

theorem gram_len (cp : Bool) (p : Pos) (b : Bool) (x : Res × List Bool) (h : gram cp p b = some x) :
    x.2.length ≤ 1 := by
  cases p <;> cases b <;> simp [gram] at h <;> subst h <;> simp <;>
    exact le_trans (emitIf_len _ _) (by simp)

theorem cB_len (s : ReaderLat4B.Sym) : (cB s).length = 3 := by cases s <;> rfl

/-- What a step may cost. -/
def popw (q : St) (o : Option Bool) : ℕ :=
  match T.rd q, o with
  | some k, some _ => wt k
  | _, _ => 0

theorem rdk_wt (cp : Bool) (p : Pos) : 10 ≤ wt (rdk cp p) := by
  unfold rdk; cases cp <;> simp [wt]; split <;> simp

theorem local_ok (q : St) (o : Option Bool) (q' : St) (pu : Fin 6 → List Bool) (h : T.δ q o = some (q', pu)) :
    cst q' + W pu + 1 ≤ cst q + popw q o := by
  rcases q with _ | ⟨cp, p⟩ | _ | _ | ⟨s, first⟩ <;> rcases o with _ | b
  · simp [T] at h
  · cases b <;> simp [T] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [cst, W_nil, popw, T, wt]
  · simp [T] at h
  · have hd : T.δ (.par cp p) (some b) = match gram cp p b with
      | none => none
      | some (.go p', o) => some (.par cp p', push (dst cp) (if cp then [b] else o).reverse)
      | some (.stop, o) => some (if cp then .mv else .fl, push (dst cp) (if cp then [b] else o).reverse)
      | some (.flush s, _) => some (.fsh s true, fun _ => []) := rfl
    rw [hd] at h
    have hpw : popw (.par cp p) (some b) = wt (rdk cp p) := rfl
    rw [hpw]
    have hw := rdk_wt cp p
    rcases hg : gram cp p b with _ | ⟨r, o⟩
    · rw [hg] at h; simp at h
    · have hl := gram_len cp p b _ hg
      simp only at hl
      rw [hg] at h
      rcases r with p' | _ | s
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [W_push]
        cases cp
        · generalize wt (rdk false p) = x at hw ⊢
          simp [dst, cst, wt]; omega
        · simp [dst, cst, wt, rdk]
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [W_push]
        cases cp
        · generalize wt (rdk false p) = x at hw ⊢
          simp [dst, cst, wt]; omega
        · simp [dst, cst, wt, rdk]
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [W_nil]
        cases cp <;> simp [cst] <;> omega
  · simp [T] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [cst, W_nil]
  · simp [T] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [cst, W_push, popw, T, wt]
  · simp [T] at h
  · simp [T] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [cst, W_push, popw, T, wt]
  · simp [T] at h
    obtain ⟨rfl, rfl⟩ := h
    cases first <;> simp [cst, W_push, popw, T, wt, flushOut, cB]
  · simp [T] at h
    obtain ⟨rfl, rfl⟩ := h
    cases first <;> simp [cst, W_push, popw, T, wt, cB_len]

theorem T_rd (q : St) : ∃ k, T.rd q = some k := by
  rcases q with _ | ⟨cp, p⟩ | _ | _ | _ <;> exact ⟨_, rfl⟩

theorem pot_step (q : St) (S : Fin 6 → List Bool) (q' : St) (S' : Fin 6 → List Bool)
    (h : T.step (.run q S) = some (.run q' S')) : pot q' S' + 1 ≤ pot q S := by
  obtain ⟨k, hk⟩ := T_rd q
  have hp : T.popS q S = ((S k).head?, Function.update S k (S k).tail) := by
    simp [Spec.popS, hk]
  simp only [Spec.step, hp] at h
  rcases hδ : T.δ q (S k).head? with _ | ⟨q1, pu⟩ <;> rw [hδ] at h
  · simp at h
  · simp only [Option.some.injEq, Spec.Cfg.run.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl := local_ok q _ q1 pu hδ
    unfold pot
    rw [W_append]
    rcases hS : S k with _ | ⟨b, r⟩
    · have : Function.update S k [] = S := Function.update_eq_self_iff.2 hS.symm
      rw [hS] at hl
      simp only [List.tail_nil, this]
      simp only [List.head?_nil, popw, hk] at hl
      omega
    · have hu := W_update S k b r hS
      simp only [List.tail_cons]
      simp only [hS, List.head?_cons, popw, hk] at hl
      omega

theorem T_halts (q : St) (S : Fin 6 → List Bool) :
    ∃ t ≤ pot q S, ∃ S', T.Runs (.run q S) (.done S') t :=
  halts_of_pot pot pot_step
    (fun q S => by unfold pot; rcases q with _ | ⟨_ | _, _⟩ | _ | _ | ⟨_, _ | _⟩ <;> simp [cst] <;> omega)
    _ q S le_rfl

/-- The initial configuration. -/
def init (s : List Bool) : Spec.Cfg (Fin 6) St Bool :=
  .run .start (Function.update (fun _ => []) 0 (s.map id))

open Classical in
/-- The function computed: the output stack at the halt. -/
noncomputable def fT (s : List Bool) : List Bool :=
  if h : ∃ t, ∃ S, T.Runs (init s) (.done S) t then Classical.choose (Classical.choose_spec h) 4 else []

theorem fT_eq (s : List Bool) {t : ℕ} {S : Fin 6 → List Bool} (h : T.Runs (init s) (.done S) t) :
    fT s = S 4 := by
  have hx : ∃ t, ∃ S, T.Runs (init s) (.done S) t := ⟨t, S, h⟩
  unfold fT
  rw [dif_pos hx]
  rw [runs_done_unique (Classical.choose_spec (Classical.choose_spec hx)) h]

theorem T_computes : T.Computes .start id 0 4 fT 14 1 := by
  intro s
  obtain ⟨t, ht, S, h⟩ := T_halts .start (Function.update (fun _ => []) 0 (s.map id))
  refine ⟨t, ?_, S, h, ?_⟩
  · have : pot .start (Function.update (fun _ => []) 0 (s.map id)) = 2 + 12 * s.length := by
      simp [pot, cst, W, Function.update]
    rw [this] at ht
    simp only [pow_one]
    omega
  · rw [fT_eq s h]; simp

end QXdB
end Machine4
