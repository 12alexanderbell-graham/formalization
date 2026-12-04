import Closure.MaxCutBConvMachine

/-!
# O155 reader A, pass 1 of the edge-list converter: `MaxCutBConv`'s machine with constant tokens

The machine of `runs/2026-12-04T1428Z/O/maxcutB/ConvMachine.lean` (its general tools are imported from there), with
three changes: the frame of `n` is copied verbatim (reader A's `encNat` is the frozen `nameBits`), each row starts
with a marker `false`, and every entry `x` with `j ≥ i` is written as the token `[true, x]` (constant size, so the
linear potential still bounds the time on every word: `40 |w| + 31`).
-/
open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


namespace MaxCutAP1

/-- The token of one table entry. -/
def eqw (x : Bool) : List Bool := [true, x]

inductive CQ
  | fA | fB | qA | qB | fl0 | hR | db (d : Bool) | p1 (d : Bool) | p2 (d : Bool) | ad (d : Bool) | cb | mv
  | rs | e | e2 | e3 (x : Bool) | rb | ri | dr (j : Fin 8) | fl
  deriving DecidableEq, Fintype

/-- `l` pushed on stack `k`. -/
def P (k : Fin 10) (l : List Bool) : Fin 10 → List Bool := fun j => if j = k then l else []
/-- `l` on `k`, `m` on `k'`. -/
def P2 (k : Fin 10) (l : List Bool) (k' : Fin 10) (m : List Bool) : Fin 10 → List Bool :=
  fun j => if j = k then l else if j = k' then m else []
def P0 : Fin 10 → List Bool := fun _ => []

def nextDr (j : Fin 8) : CQ := if h : j.val + 1 < 8 then .dr ⟨j.val + 1, h⟩ else .fl

def spec : Spec (Fin 10) CQ where
  rd q := match q with
    | .fA | .fB | .qA | .qB | .fl0 => some 0
    | .hR => some 1
    | .db _ => some 2
    | .p1 _ | .p2 _ | .ad true | .mv => some 4
    | .ad false => none
    | .cb | .rb => some 3
    | .rs | .e => some 2
    | .e2 => some 5
    | .e3 _ => some 6
    | .ri => some 7
    | .dr j => some ⟨j.val, by omega⟩
    | .fl => some 8
  δ q o := match q, o with
    | .fA, some true => some (.fB, P0)
    | .fA, some false => some (.qA, P 8 [false])
    | .fA, none => some (.dr 0, P0)
    | .fB, some b => some (.fA, P2 1 [b] 8 [b, true])
    | .fB, none => some (.dr 0, P0)
    | .qA, some true => some (.qB, P0)
    | .qA, some false => some (.fl0, P0)
    | .qA, none => some (.dr 0, P0)
    | .qB, some _ => some (.qA, P0)
    | .qB, none => some (.dr 0, P0)
    | .fl0, some b => some (.fl0, P 4 [b])
    | .fl0, none => some (.hR, P0)
    | .hR, some d => some (.db d, P0)
    | .hR, none => some (.mv, P0)
    | .db d, some _ => some (.p1 d, P0)
    | .db d, none => some (.ad d, P0)
    | .p1 d, some x => some (.p2 d, P2 5 [x] 3 [true])
    | .p1 _, none => some (.dr 0, P0)
    | .p2 d, some x => some (.db d, P2 5 [x] 3 [true])
    | .p2 _, none => some (.dr 0, P0)
    | .ad true, some x => some (.cb, P2 5 [x] 3 [true])
    | .ad true, none => some (.dr 0, P0)
    | .ad false, _ => some (.cb, P0)
    | .cb, some _ => some (.cb, P 2 [true])
    | .cb, none => some (.hR, P0)
    | .mv, some x => some (.mv, P 5 [x])
    | .mv, none => some (.rs, P0)
    | .rs, some _ => some (.e2, P2 3 [true] 8 [false])
    | .rs, none => some (.dr 0, P0)
    | .e, some _ => some (.e2, P 3 [true])
    | .e, none => some (.rb, P0)
    | .e2, some x => some (.e3 x, P0)
    | .e2, none => some (.dr 0, P0)
    | .e3 _, some _ => some (.e, P 7 [true])
    | .e3 x, none => some (.e, P 8 (eqw x).reverse)
    | .rb, some _ => some (.rb, P 2 [true])
    | .rb, none => some (.ri, P0)
    | .ri, some _ => some (.ri, P 6 [true])
    | .ri, none => some (.rs, P 6 [true])
    | .dr j, some _ => some (.dr j, P0)
    | .dr j, none => some (nextDr j, P0)
    | .fl, some b => some (.fl, P 9 [b])
    | .fl, none => none

/-! ## The potential -/

def wt : Fin 10 → ℕ := ![40, 4, 1, 2, 27, 24, 1, 2, 2, 1]

def off : CQ → ℕ
  | .fA | .fB | .qA | .qB => 30
  | .fl0 => 24
  | .db _ | .p1 _ | .p2 _ => 23
  | .ad _ => 22
  | .cb => 21
  | .hR => 20
  | .mv => 19
  | .rs => 14
  | .e => 19
  | .e2 => 10
  | .e3 _ => 33
  | .rb => 18
  | .ri => 17
  | .dr j => 9 - j.val
  | .fl => 1

def cost (S : Fin 10 → List Bool) : ℕ := ∑ k, wt k * (S k).length

def Φ (q : CQ) (S : Fin 10 → List Bool) : ℕ := cost S + off q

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

/-- Per transition: what is pushed plus the new offset is below the offset plus the weight popped. -/
theorem trans_ok : ∀ (q : CQ) (o : Option Bool) (q' : CQ) (pu : Fin 10 → List Bool),
    spec.δ q o = some (q', pu) →
      cost pu + off q' < off q + (match o, spec.rd q with | some _, some k => wt k | _, _ => 0) := by
  intro q o q' pu h
  rcases q with _|_|_|_|_|_|(_|_)|(_|_)|(_|_)|(_|_)|_|_|_|_|_|(_|_)|_|_|j|_ <;>
    rcases o with _ | ⟨_ | _⟩ <;>
    simp [spec] at h <;> (try (obtain ⟨rfl, rfl⟩ := h)) <;>
    simp [cost, Fin.sum_univ_succ, P, P2, P0, wt, off, spec, eqw, nextDr] <;>
    (try split_ifs) <;> (try simp [off]) <;> (try omega) <;> (try (fin_cases j <;> decide))

theorem dec (q : CQ) (S : Fin 10 → List Bool) (q' : CQ) (S' : Fin 10 → List Bool)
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

end MaxCutAP1

namespace MaxCutAP1

/-! ## Halting with every stack but the output empty -/

def Inv : Cfg (Fin 10) CQ → Prop
  | .run (.dr j) S => ∀ k : Fin 10, k.val < j.val → S k = []
  | .run .fl S => ∀ k : Fin 10, k.val < 8 → S k = []
  | .run _ _ => True
  | .done S => ∀ k : Fin 10, k ≠ 9 → S k = []

theorem halt_fl (q : CQ) (o : Option Bool) (h : spec.δ q o = none) : q = .fl ∧ o = none := by
  rcases q with _|_|_|_|_|_|(_|_)|(_|_)|(_|_)|(_|_)|_|_|_|_|_|(_|_)|_|_|j|_ <;>
    rcases o with _ | ⟨_ | _⟩ <;> simp [spec] at h ⊢

theorem into_dr (q : CQ) (o : Option Bool) (j : Fin 8) (pu : Fin 10 → List Bool)
    (h : spec.δ q o = some (.dr j, pu)) :
    pu = P0 ∧ (j.val = 0 ∨ (q = .dr j ∧ o.isSome) ∨ (∃ j' : Fin 8, q = .dr j' ∧ o = none ∧ j.val = j'.val + 1)) := by
  rcases q with _|_|_|_|_|_|(_|_)|(_|_)|(_|_)|(_|_)|_|_|_|_|_|(_|_)|_|_|j'|_ <;>
    rcases o with _ | ⟨_ | _⟩ <;> simp [spec] at h <;> (try (obtain ⟨rfl, rfl⟩ := h)) <;>
    (try simp) <;> (try (obtain ⟨h1, rfl⟩ := h))
  all_goals (refine ⟨rfl, Or.inr ?_⟩; unfold nextDr at h1; split_ifs at h1 with hh <;> cases h1; rfl)

theorem into_fl (q : CQ) (o : Option Bool) (pu : Fin 10 → List Bool)
    (h : spec.δ q o = some (.fl, pu)) :
    (q = .fl ∧ ∃ b, o = some b ∧ pu = P 9 [b]) ∨ (q = .dr 7 ∧ o = none ∧ pu = P0) := by
  rcases q with _|_|_|_|_|_|(_|_)|(_|_)|(_|_)|(_|_)|_|_|_|_|_|(_|_)|_|_|j'|_ <;>
    rcases o with _ | ⟨_ | _⟩ <;> simp [spec] at h <;> (try (obtain ⟨rfl, rfl⟩ := h)) <;> (try simp)
  all_goals (obtain ⟨h1, rfl⟩ := h; unfold nextDr at h1; split_ifs at h1 with hh
             refine ⟨?_, rfl⟩; ext; simp; omega)

theorem inv_step (c c' : Cfg (Fin 10) CQ) (hc : Inv c) (hs : step spec c = some c') : Inv c' := by
  rcases c with ⟨q, S⟩ | S
  · rcases hδ : spec.δ q (popS spec q S).1 with _ | ⟨q2, pu⟩
    · simp only [step, hδ, Option.some.injEq] at hs
      subst hs
      obtain ⟨rfl, ho⟩ := halt_fl _ _ hδ
      simp only [popS, spec] at ho ⊢
      simp only [List.head?_eq_none_iff] at ho
      intro k hk
      by_cases h8 : k = 8
      · subst h8; simp [ho]
      · rw [Function.update_of_ne h8]
        exact hc k (by fin_cases k <;> simp_all)
    · simp only [step, hδ, Option.some.injEq] at hs
      subst hs
      rcases q2 with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j|_
      all_goals (try trivial)
      · -- into `dr j`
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
      · -- into `fl`
        rcases into_fl _ _ _ hδ with ⟨rfl, b, ho, rfl⟩ | ⟨rfl, ho, rfl⟩
        · simp only [Inv]
          intro k hk
          have h9 : k ≠ 9 := by intro e; subst e; simp at hk
          have h8 : k ≠ 8 := by intro e; subst e; simp at hk
          simp [P, h9, popS, spec, Function.update_of_ne h8, hc k hk]
        · simp only [Inv, P0, List.nil_append]
          intro k hk
          simp only [popS, spec, List.head?_eq_none_iff] at ho ⊢
          by_cases hkj : k.val = ((7 : Fin 8) : ℕ)
          · rw [show k = ⟨((7 : Fin 8) : ℕ), by omega⟩ from Fin.ext hkj]; simp at ho ⊢; simp [ho]
          · rw [Function.update_of_ne (fun e => hkj (by rw [e]))]
            exact hc k (by simp at hkj ⊢; omega)
  · simp [step] at hs

/-! ## The function computed, and polynomial time on every word -/

def init (w : List Bool) : Cfg (Fin 10) CQ := .run .fA (Function.update (fun _ => []) 0 w)

theorem cost_init (w : List Bool) : cost (Function.update (fun _ => []) 0 w) = 40 * w.length := by
  simp [cost, Fin.sum_univ_succ, Function.update, wt]

theorem halts (w : List Bool) : ∃ S' : Fin 10 → List Bool, ∃ t ≤ 40 * w.length + 31,
    Runs spec (init w) (.done S') t ∧ ∀ k, k ≠ 9 → S' k = [] := by
  obtain ⟨t, ht, S', hr⟩ := halts_of_potential spec Φ dec .fA (Function.update (fun _ => []) 0 w)
  refine ⟨S', t, by simp only [Φ, cost_init, off] at ht; omega, hr, ?_⟩
  exact runs_inv spec Inv inv_step t (init w) (.done S') (by simp [init, Inv]) hr

/-- **The function computed by the machine** (its output, which exists on every word). -/
noncomputable def outF (w : List Bool) : List Bool := (Classical.choose (halts w)) 9

theorem outF_spec (w : List Bool) : ∃ t ≤ 40 * w.length + 31,
    Runs spec (init w) (.done (Function.update (fun _ => []) 9 (outF w))) t := by
  obtain ⟨t, ht, hr, h0⟩ := Classical.choose_spec (halts w)
  refine ⟨t, ht, ?_⟩
  have e : Classical.choose (halts w) = Function.update (fun _ => []) 9 (outF w) := by
    funext k; by_cases hk : k = 9
    · subst hk; simp [outF]
    · rw [Function.update_of_ne hk, h0 k hk]
  rw [← e]; exact hr

/-- A run reaching the halting configuration with output `y` determines `outF`. -/
theorem outF_eq (w y : List Bool) (t : ℕ)
    (h : Runs spec (init w) (.done (Function.update (fun _ => []) 9 y)) t) : outF w = y := by
  obtain ⟨t', -, h'⟩ := outF_spec w
  have := congrFun (done_unique spec h' h) 9
  simpa using this

/-- **`outF` is a polynomial-time TM2 computation** (time `40 |w| + 31`, every word). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) outF :=
  StackMachine.computable spec .fA 0 9 outF (Polynomial.C 40 * Polynomial.X + Polynomial.C 31) fun w => by
    obtain ⟨t, ht, hr⟩ := outF_spec w
    exact ⟨t, by simpa using ht, hr⟩

theorem computable_finite : ∀ k, Finite (computable.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end MaxCutAP1

#print axioms MaxCutAP1.computable
