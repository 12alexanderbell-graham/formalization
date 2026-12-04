import Closure.MaxCutBConvMachine

/-!
# O155 reader A: the answer normalizer as a stack machine

Input (valid case): `enc (encList encBool l) ++ [false, false] ++ G.bits`. Output (valid case):
`enc (List.ofFn fun v : Fin n => l.getD v false) ++ [false, false] ++ G.bits`.

Stacks (`Fin 10`): 0 input, 1 `L` (entries of `l`, last on top), 2 `L2` (entries, first on top), 3 `R` (bits of `n`,
most significant on top), 4 `A`, 5 `B` (unary), 6 `T` (one tick per table entry: the budget), 7 `X` (`G.bits`
reversed), 8 `Y` (signs, last on top), 9 output.

Phases: parse the pair code and reader A's list (entries to `L`); copy `G.bits` to `X` while reading the frame of
`n` (bits to `R`), skipping the frame of `Q` and counting the table on `T`; Horner's rule in unary, **every tick paid
by one budget tick** (fork CONV's idea, so malformed words stay polynomial); reverse `L`; one sign per tick of `A`
(missing entries `false`); output `X`, the separator, the signs; drain stacks 0–8. Halting on every word by the
potential tools of `ConvMachine.lean`; the function is the machine's output (`outF`).
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MaxCutANorm

inductive NQ
  | pP (par : Bool) | pV (par : Bool) | pS
  | gA | gB | qA | qB | tb
  | hR | db (d : Bool) | p1 (d : Bool) | p2 (d : Bool) | ad (d : Bool) | cb
  | rv | sg | sl | ox | ff | oy
  | dr (j : Fin 9)
  deriving DecidableEq, Fintype

def P (k : Fin 10) (l : List Bool) : Fin 10 → List Bool := fun j => if j = k then l else []
def P2 (k : Fin 10) (l : List Bool) (k' : Fin 10) (m : List Bool) : Fin 10 → List Bool :=
  fun j => if j = k then l else if j = k' then m else []
def P0 : Fin 10 → List Bool := fun _ => []

def nextDr (j : Fin 9) : Option (NQ × (Fin 10 → List Bool)) :=
  if h : j.val + 1 < 9 then some (.dr ⟨j.val + 1, h⟩, P0) else none

def spec : Spec (Fin 10) NQ where
  rd q := match q with
    | .pP _ | .pV _ | .pS | .gA | .gB | .qA | .qB | .tb => some 0
    | .hR => some 3
    | .db _ => some 4
    | .p1 _ | .p2 _ | .ad true => some 6
    | .ad false => none
    | .cb => some 5
    | .rv => some 1
    | .sg => some 4
    | .sl => some 2
    | .ox => some 7
    | .ff => none
    | .oy => some 8
    | .dr j => some ⟨j.val, by omega⟩
  δ q o := match q, o with
    | .pP par, some true => some (.pV par, P0)
    | .pP _, some false => some (.pS, P0)
    | .pP _, none => some (.dr 0, P0)
    | .pV false, some c => some (.pP c, P0)
    | .pV true, some c => some (.pP false, P 1 [c])
    | .pV _, none => some (.dr 0, P0)
    | .pS, some _ => some (.gA, P0)
    | .pS, none => some (.dr 0, P0)
    | .gA, some true => some (.gB, P 7 [true])
    | .gA, some false => some (.qA, P 7 [false])
    | .gA, none => some (.dr 0, P0)
    | .gB, some d => some (.gA, P2 7 [d] 3 [d])
    | .gB, none => some (.dr 0, P0)
    | .qA, some true => some (.qB, P 7 [true])
    | .qA, some false => some (.tb, P 7 [false])
    | .qA, none => some (.dr 0, P0)
    | .qB, some b => some (.qA, P 7 [b])
    | .qB, none => some (.dr 0, P0)
    | .tb, some b => some (.tb, P2 7 [b] 6 [true])
    | .tb, none => some (.hR, P0)
    | .hR, some d => some (.db d, P0)
    | .hR, none => some (.rv, P0)
    | .db d, some _ => some (.p1 d, P0)
    | .db d, none => some (.ad d, P0)
    | .p1 d, some _ => some (.p2 d, P 5 [true])
    | .p1 _, none => some (.dr 0, P0)
    | .p2 d, some _ => some (.db d, P 5 [true])
    | .p2 _, none => some (.dr 0, P0)
    | .ad true, some _ => some (.cb, P 5 [true])
    | .ad true, none => some (.dr 0, P0)
    | .ad false, _ => some (.cb, P0)
    | .cb, some _ => some (.cb, P 4 [true])
    | .cb, none => some (.hR, P0)
    | .rv, some c => some (.rv, P 2 [c])
    | .rv, none => some (.sg, P0)
    | .sg, some _ => some (.sl, P0)
    | .sg, none => some (.ox, P0)
    | .sl, some c => some (.sg, P 8 [c])
    | .sl, none => some (.sg, P 8 [false])
    | .ox, some b => some (.ox, P 9 [b])
    | .ox, none => some (.ff, P0)
    | .ff, _ => some (.oy, P 9 [false, false])
    | .oy, some c => some (.oy, P 9 [true, c])
    | .oy, none => some (.dr 0, P0)
    | .dr j, some _ => some (.dr j, P0)
    | .dr j, none => nextDr j

/-! ## The potential -/

def wt : Fin 10 → ℕ := ![12, 2, 1, 4, 3, 4, 10, 1, 1, 0]

def off : NQ → ℕ
  | .pP _ | .pV _ | .pS => 80
  | .gA | .gB | .qA | .qB | .tb => 70
  | .db _ | .p1 _ | .p2 _ => 23
  | .ad _ => 22
  | .cb => 21
  | .hR => 20
  | .rv => 18
  | .sl => 15
  | .sg => 13
  | .ox => 12
  | .ff => 11
  | .oy => 10
  | .dr j => 9 - j.val

def cost (S : Fin 10 → List Bool) : ℕ := ∑ k, wt k * (S k).length

def Φ (q : NQ) (S : Fin 10 → List Bool) : ℕ := cost S + off q

theorem cost_push (pu S : Fin 10 → List Bool) : cost (fun k => pu k ++ S k) = cost pu + cost S := by
  simp only [cost, List.length_append, Nat.mul_add, Finset.sum_add_distrib]

theorem cost_pop (S : Fin 10 → List Bool) (k : Fin 10) (b : Bool) (l : List Bool) (h : S k = b :: l) :
    cost (Function.update S k l) + wt k = cost S := by
  simp only [cost]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [Function.update_self, h]
  have : ∑ x ∈ Finset.univ.erase k, wt x * (Function.update S k l x).length =
      ∑ x ∈ Finset.univ.erase k, wt x * (S x).length :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; simp; ring

set_option maxHeartbeats 4000000 in
theorem trans_ok : ∀ (q : NQ) (o : Option Bool) (q' : NQ) (pu : Fin 10 → List Bool),
    spec.δ q o = some (q', pu) →
      cost pu + off q' < off q + (match o, spec.rd q with | some _, some k => wt k | _, _ => 0) := by
  intro q o q' pu h
  rcases q with (_|_)|(_|_)|_|_|_|_|_|_|_|(_|_)|(_|_)|(_|_)|(_|_)|_|_|_|_|_|_|_|j <;>
    rcases o with _ | ⟨_ | _⟩ <;>
    simp [spec, nextDr] at h <;> (try (obtain ⟨rfl, rfl⟩ := h)) <;>
    simp [cost, Fin.sum_univ_succ, P, P2, P0, wt, off, spec] <;>
    (try split_ifs at h) <;> (try (obtain ⟨rfl, rfl⟩ := h)) <;> (try simp [off, P0, cost]) <;> (try omega)
  all_goals (first
    | (obtain ⟨⟨hj, rfl⟩, rfl⟩ := h; simp [P0, off]; omega)
    | (fin_cases j <;> decide))

theorem dec (q : NQ) (S : Fin 10 → List Bool) (q' : NQ) (S' : Fin 10 → List Bool)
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

def Inv : Cfg (Fin 10) NQ → Prop
  | .run (.dr j) S => ∀ k : Fin 10, k.val < j.val → S k = []
  | .run _ _ => True
  | .done S => ∀ k : Fin 10, k ≠ 9 → S k = []

theorem halt_dr (q : NQ) (o : Option Bool) (h : spec.δ q o = none) : q = .dr 8 ∧ o = none := by
  rcases q with (_|_)|(_|_)|_|_|_|_|_|_|_|(_|_)|(_|_)|(_|_)|(_|_)|_|_|_|_|_|_|_|j <;>
    rcases o with _ | ⟨_ | _⟩ <;> simp [spec] at h ⊢
  unfold nextDr at h; split_ifs at h with hh
  exact Fin.ext (by omega)

theorem into_dr (q : NQ) (o : Option Bool) (j : Fin 9) (pu : Fin 10 → List Bool)
    (h : spec.δ q o = some (.dr j, pu)) :
    pu = P0 ∧ (j.val = 0 ∨ (q = .dr j ∧ o.isSome) ∨
      (∃ j' : Fin 9, q = .dr j' ∧ o = none ∧ j.val = j'.val + 1)) := by
  rcases q with (_|_)|(_|_)|_|_|_|_|_|_|_|(_|_)|(_|_)|(_|_)|(_|_)|_|_|_|_|_|_|_|j' <;>
    rcases o with _ | ⟨_ | _⟩ <;> simp [spec] at h <;> (try (obtain ⟨rfl, rfl⟩ := h)) <;> (try simp)
  unfold nextDr at h; split_ifs at h with hh
  simp only [Option.some.injEq, Prod.mk.injEq, NQ.dr.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  first | rfl | exact ⟨rfl, Or.inr (Or.inr ⟨j', rfl, rfl, rfl⟩)⟩ | simp

theorem inv_step (c c' : Cfg (Fin 10) NQ) (hc : Inv c) (hs : step spec c = some c') : Inv c' := by
  rcases c with ⟨q, S⟩ | S
  · rcases hδ : spec.δ q (popS spec q S).1 with _ | ⟨q2, pu⟩
    · simp only [step, hδ, Option.some.injEq] at hs
      subst hs
      obtain ⟨rfl, ho⟩ := halt_dr _ _ hδ
      simp only [popS, spec] at ho ⊢
      simp only [List.head?_eq_none_iff] at ho
      have e8 : ∀ h, (⟨((8 : Fin 9) : ℕ), h⟩ : Fin 10) = 8 := fun _ => rfl
      simp only [e8] at ho ⊢
      intro k hk
      by_cases h8 : k = 8
      · subst h8; simp [ho]
      · rw [Function.update_of_ne h8]
        exact hc k (by fin_cases k <;> simp_all)
    · simp only [step, hδ, Option.some.injEq] at hs
      subst hs
      rcases q2 with (_|_)|(_|_)|_|_|_|_|_|_|_|(_|_)|(_|_)|(_|_)|(_|_)|_|_|_|_|_|_|_|j
      all_goals (try trivial)
      obtain ⟨rfl, hj⟩ := into_dr _ _ _ _ hδ
      simp only [Inv, P0, List.nil_append]
      rcases hj with hj | ⟨rfl, ho⟩ | ⟨j', rfl, ho, hj⟩
      · intro k hk; omega
      · intro k hk
        simp only [popS, spec]
        rw [Function.update_of_ne (by intro e; rw [e] at hk; simp at hk)]
        exact hc k hk
      · intro k hk
        simp only [popS, spec, List.head?_eq_none_iff] at ho ⊢
        by_cases hkj : k.val = j'.val
        · rw [show k = ⟨j'.val, by omega⟩ from Fin.ext hkj]; simp [ho]
        · rw [Function.update_of_ne (fun e => hkj (by rw [e]))]
          exact hc k (by omega)
  · simp [step] at hs

/-! ## The function computed, and polynomial time on every word -/

def init (w : List Bool) : Cfg (Fin 10) NQ := .run (.pP false) (Function.update (fun _ => []) 0 w)

theorem cost_init (w : List Bool) : cost (Function.update (fun _ => []) 0 w) = 12 * w.length := by
  simp [cost, Fin.sum_univ_succ, Function.update, wt]

theorem halts (w : List Bool) : ∃ S' : Fin 10 → List Bool, ∃ t ≤ 12 * w.length + 81,
    Runs spec (init w) (.done S') t ∧ ∀ k, k ≠ 9 → S' k = [] := by
  obtain ⟨t, ht, S', hr⟩ := halts_of_potential spec Φ dec (.pP false) (Function.update (fun _ => []) 0 w)
  refine ⟨S', t, by simp only [Φ, cost_init, off] at ht; omega, hr, ?_⟩
  exact runs_inv spec Inv inv_step t (init w) (.done S') (by simp [init, Inv]) hr

/-- **The function computed by the machine** (its output, which exists on every word). -/
noncomputable def outF (w : List Bool) : List Bool := (Classical.choose (halts w)) 9

theorem outF_spec (w : List Bool) : ∃ t ≤ 12 * w.length + 81,
    Runs spec (init w) (.done (Function.update (fun _ => []) 9 (outF w))) t := by
  obtain ⟨t, ht, hr, h0⟩ := Classical.choose_spec (halts w)
  refine ⟨t, ht, ?_⟩
  have e : Classical.choose (halts w) = Function.update (fun _ => []) 9 (outF w) := by
    funext k; by_cases hk : k = 9
    · subst hk; simp [outF]
    · rw [Function.update_of_ne hk, h0 k hk]
  rw [← e]; exact hr

theorem outF_eq (w y : List Bool) (t : ℕ)
    (h : Runs spec (init w) (.done (Function.update (fun _ => []) 9 y)) t) : outF w = y := by
  obtain ⟨t', -, h'⟩ := outF_spec w
  have := congrFun (done_unique spec h' h) 9
  simpa using this

/-- **`outF` is a polynomial-time TM2 computation** (time `12 |w| + 81`, every word). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) outF :=
  StackMachine.computable spec (.pP false) 0 9 outF (Polynomial.C 12 * Polynomial.X + Polynomial.C 81)
    fun w => by
    obtain ⟨t, ht, hr⟩ := outF_spec w
    exact ⟨t, by simpa using ht, hr⟩

theorem computable_finite : ∀ k, Finite (computable.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end MaxCutANorm

#print axioms MaxCutANorm.computable
