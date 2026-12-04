import Closure.MaxCutBConvMachine

/-!
# O155 reader B's input bridge: reader B's 3SAT words to OpenAI's formula words (the machine and its time)

A finite-state transducer written as a `StackMachine.Spec` (stacks `Fin 3`: 0 input, 1 output reversed, 2 output).
Reader B's word (`ReaderB.encCNF3`): per clause three literals `sign :: encNat var`, with `encNat` the doubled bits
`[b, b]` then `[true, false]`; no clause flags, no terminator. OpenAI's word: per clause `true ::` three literals
`sign :: frame var.bits` (`frame` turns each bit `b` into `[true, b]` and ends with `[false]`), then `[false]`.

States: `c0` (start of a clause: input empty → write the terminator; else the first literal's sign, written after the
clause flag), `sg k` (sign of literal `k`), `d k` / `d2 k x` (a doubled bit pair of literal `k`'s number), `dr`
(drain the input of a malformed word), `fl` (flip the reversed output onto stack 2). Linear potential:
`10 |input| + 2 |O| + |out| + off`, so it halts within `10 |w| + 4` steps on every word.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InB

inductive CQ
  | c0 | sg (k : Fin 3) | d (k : Fin 3) | d2 (k : Fin 3) (x : Bool) | dr | fl
  deriving DecidableEq, Fintype

/-- `l` pushed on stack `k`. -/
def P (k : Fin 3) (l : List Bool) : Fin 3 → List Bool := fun j => if j = k then l else []
def P0 : Fin 3 → List Bool := fun _ => []

/-- After the number of literal `k`: the next literal's sign, or the next clause. -/
def nextL : Fin 3 → CQ
  | 0 => .sg 1
  | 1 => .sg 2
  | 2 => .c0

def spec : Spec (Fin 3) CQ where
  rd q := match q with
    | .fl => some 1
    | _ => some 0
  δ q o := match q, o with
    | .c0, some s => some (.d 0, P 1 [s, true])
    | .c0, none => some (.fl, P 1 [false])
    | .sg k, some s => some (.d k, P 1 [s])
    | .sg _, none => some (.dr, P0)
    | .d k, some x => some (.d2 k x, P0)
    | .d _, none => some (.dr, P0)
    | .d2 k true, some true => some (.d k, P 1 [true, true])
    | .d2 k false, some false => some (.d k, P 1 [false, true])
    | .d2 k true, some false => some (nextL k, P 1 [false])
    | .d2 _ false, some true => some (.dr, P0)
    | .d2 _ _, none => some (.dr, P0)
    | .dr, some _ => some (.dr, P0)
    | .dr, none => some (.fl, P0)
    | .fl, some b => some (.fl, P 2 [b])
    | .fl, none => none

/-! ## The potential -/

def wt : Fin 3 → ℕ := ![10, 2, 1]

def off : CQ → ℕ
  | .fl => 0
  | .dr => 1
  | _ => 3

def cost (S : Fin 3 → List Bool) : ℕ := ∑ k, wt k * (S k).length

def Φ (q : CQ) (S : Fin 3 → List Bool) : ℕ := cost S + off q

theorem cost_push (pu S : Fin 3 → List Bool) : cost (fun k => pu k ++ S k) = cost pu + cost S := by
  simp only [cost, List.length_append, Nat.mul_add, Finset.sum_add_distrib]

theorem cost_pop (S : Fin 3 → List Bool) (k : Fin 3) (b : Bool) (l : List Bool) (h : S k = b :: l) :
    cost (Function.update S k l) + wt k = cost S := by
  simp only [cost]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [Function.update_self, h]
  have : ∑ x ∈ Finset.univ.erase k, wt x * (Function.update S k l x).length =
      ∑ x ∈ Finset.univ.erase k, wt x * (S x).length :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; simp; ring

theorem trans_ok : ∀ (q : CQ) (o : Option Bool) (q' : CQ) (pu : Fin 3 → List Bool),
    spec.δ q o = some (q', pu) →
      cost pu + off q' < off q + (match o, spec.rd q with | some _, some k => wt k | _, _ => 0) := by
  intro q o q' pu h
  rcases q with _ | k | k | ⟨k, _ | _⟩ | _ | _ <;>
    rcases o with _ | ⟨_ | _⟩ <;>
    simp [spec] at h <;> (try (obtain ⟨rfl, rfl⟩ := h)) <;>
    simp [cost, Fin.sum_univ_succ, P, P0, wt, off, spec] <;>
    (try (fin_cases k <;> simp [nextL, off]))

theorem dec (q : CQ) (S : Fin 3 → List Bool) (q' : CQ) (S' : Fin 3 → List Bool)
    (h : step spec (.run q S) = some (.run q' S')) : Φ q' S' < Φ q S := by
  rcases hδ : spec.δ q (popS spec q S).1 with _ | ⟨q2, pu⟩
  · simp [step, hδ] at h
  · simp only [step, hδ, Option.some.injEq, Cfg.run.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ht := trans_ok q _ q2 pu hδ
    simp only [Φ, cost_push]
    rcases hr : spec.rd q with _ | k
    · have e : popS spec q S = (none, S) := by simp [popS, hr]
      rw [e] at ht ⊢; dsimp only at ht ⊢; omega
    · rcases hk : S k with _ | ⟨b, l⟩
      · have e : popS spec q S = (none, S) := by
          simp only [popS, hr, hk, List.head?_nil, List.tail_nil]
          congr 1; funext j; by_cases hj : j = k
          · subst hj; simp [hk]
          · simp [Function.update_of_ne hj]
        rw [e] at ht ⊢; dsimp only at ht ⊢; omega
      · have e : popS spec q S = (some b, Function.update S k l) := by simp [popS, hr, hk]
        rw [e] at ht ⊢; dsimp only at ht ⊢; simp only [hr] at ht
        have := cost_pop S k b l hk
        omega

/-! ## Halting with every stack but the output empty -/

def Inv : Cfg (Fin 3) CQ → Prop
  | .run .fl S => S 0 = []
  | .run _ _ => True
  | .done S => S 0 = [] ∧ S 1 = []

theorem halt_fl (q : CQ) (o : Option Bool) (h : spec.δ q o = none) : q = .fl ∧ o = none := by
  rcases q with _ | k | k | ⟨k, _ | _⟩ | _ | _ <;> rcases o with _ | ⟨_ | _⟩ <;> simp [spec] at h ⊢

theorem into_fl (q : CQ) (o : Option Bool) (pu : Fin 3 → List Bool) (h : spec.δ q o = some (.fl, pu)) :
    (q = .fl ∧ ∃ b, o = some b ∧ pu = P 2 [b]) ∨ ((q = .c0 ∨ q = .dr) ∧ o = none ∧ pu 0 = []) := by
  rcases q with _ | k | k | ⟨k, _ | _⟩ | _ | _ <;> rcases o with _ | ⟨_ | _⟩ <;> simp [spec] at h ⊢ <;>
    (try (obtain ⟨-, rfl⟩ := h; simp [P, P0])) <;> (try (obtain ⟨rfl, rfl⟩ := h; simp [P, P0])) <;>
    (try (fin_cases k <;> simp [nextL] at h))
  all_goals (try (obtain ⟨-, rfl⟩ := h; rfl))
  all_goals (try (obtain ⟨rfl⟩ := h; rfl))

theorem inv_step (c c' : Cfg (Fin 3) CQ) (hc : Inv c) (hs : step spec c = some c') : Inv c' := by
  rcases c with ⟨q, S⟩ | S
  · rcases hδ : spec.δ q (popS spec q S).1 with _ | ⟨q2, pu⟩
    · simp only [step, hδ, Option.some.injEq] at hs
      subst hs
      obtain ⟨rfl, ho⟩ := halt_fl _ _ hδ
      simp only [Inv] at hc
      simp only [popS, spec, List.head?_eq_none_iff] at ho ⊢
      simp [Inv, Function.update, hc, ho]
    · simp only [step, hδ, Option.some.injEq] at hs
      subst hs
      cases q2
      all_goals (try trivial)
      rcases into_fl _ _ _ hδ with ⟨rfl, b, ho, rfl⟩ | ⟨hq, ho, hp⟩
      · simp only [Inv] at hc ⊢
        simp [P, popS, spec, Function.update, hc]
      · have hr : spec.rd q = some 0 := by rcases hq with rfl | rfl <;> rfl
        simp only [popS, hr, List.head?_eq_none_iff] at ho
        simp only [Inv, popS, hr, hp, ho]
        simp

  · simp [step] at hs

def init (w : List Bool) : Cfg (Fin 3) CQ := .run .c0 (Function.update (fun _ => []) 0 w)

theorem cost_init (w : List Bool) : cost (Function.update (fun _ => []) 0 w) = 10 * w.length := by
  simp [cost, Fin.sum_univ_succ, Function.update, wt]

theorem halts (w : List Bool) : ∃ S' : Fin 3 → List Bool, ∃ t ≤ 10 * w.length + 4,
    Runs spec (init w) (.done S') t ∧ ∀ k, k ≠ 2 → S' k = [] := by
  obtain ⟨t, ht, S', hr⟩ := halts_of_potential spec Φ dec .c0 (Function.update (fun _ => []) 0 w)
  refine ⟨S', t, by simp only [Φ, cost_init, off] at ht; omega, hr, ?_⟩
  have := runs_inv spec Inv inv_step t (init w) (.done S') (by simp [init, Inv]) hr
  intro k hk
  fin_cases k
  · exact this.1
  · exact this.2
  · exact absurd rfl hk

/-- **The translator** (the machine's output, which exists on every word). -/
noncomputable def T (w : List Bool) : List Bool := (Classical.choose (halts w)) 2

theorem T_run (w : List Bool) : ∃ t ≤ 10 * w.length + 4,
    Runs spec (init w) (.done (Function.update (fun _ => []) 2 (T w))) t := by
  obtain ⟨t, ht, hr, h0⟩ := Classical.choose_spec (halts w)
  refine ⟨t, ht, ?_⟩
  have e : Classical.choose (halts w) = Function.update (fun _ => []) 2 (T w) := by
    funext k; by_cases hk : k = 2
    · subst hk; simp [T]
    · rw [Function.update_of_ne hk, h0 k hk]
  rw [← e]; exact hr

theorem T_eq (w y : List Bool) (t : ℕ)
    (h : Runs spec (init w) (.done (Function.update (fun _ => []) 2 y)) t) : T w = y := by
  obtain ⟨t', -, h'⟩ := T_run w
  have := congrFun (done_unique spec h' h) 2
  simpa using this

/-- **`T` is a polynomial-time TM2 computation** (time `10 |w| + 4`, every word). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) T :=
  StackMachine.computable spec .c0 0 2 T (Polynomial.C 10 * Polynomial.X + Polynomial.C 4) fun w => by
    obtain ⟨t, ht, hr⟩ := T_run w
    exact ⟨t, by simpa using ht, hr⟩

theorem computable_finite : ∀ k, Finite (computable.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end InB

#print axioms InB.computable
#print axioms InB.T_eq
