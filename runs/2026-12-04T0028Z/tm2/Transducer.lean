import Mathlib

/-!
# Finite-state transducers are polynomial-time TM2 computations (general tool for target O)

Encoding translators between a reader's code and a frozen code are often finite-state: they read
the input once, left to right, and write at most one bit per bit read (strip a header, rewrite
2-bit symbols, drop separators). This file proves, for every such transducer `δ : Q → Bool → Q × Option Bool`
on a finite state set `Q`:

* `TM2Transducer.computable`: `TM2ComputableInPolyTime id id (run δ q₀)` with time `2 |w| + 2`;
* `TM2Transducer.ofWord`: a word-level machine computing `F` with `F (ea a) = eb (f a)` is a
  machine for `f` with the encodings `ea`, `eb`.

Machine: three stacks (input, buffer, output) over `Bool`, labels `read`/`flush`, local state
`Q × Option Bool`. `read` pops one input bit, steps `δ`, pushes the output bit (if any) on the
buffer; `flush` pops the buffer onto the output stack (restoring the order), resets the state, halts.
-/

open Turing Computability StateTransition

namespace TM2Transducer

open TM2 TM2.Stmt

variable {Q : Type} [Fintype Q] (δ : Q → Bool → Q × Option Bool) (q₀ : Q)

/-- The transduction. -/
def run : Q → List Bool → List Bool
  | _, [] => []
  | q, b :: bs => (δ q b).2.toList ++ run (δ q b).1 bs

omit [Fintype Q] in
theorem run_length_le : ∀ (q : Q) (w : List Bool), (run δ q w).length ≤ w.length
  | _, [] => by simp [run]
  | q, b :: bs => by
    have := run_length_le (δ q b).1 bs
    cases h : (δ q b).2 <;> simp [run, h] <;> omega

abbrev Γ : Fin 3 → Type := fun _ => Bool

/-- `read` (false) and `flush` (true). -/
def prog : Bool → TM2.Stmt Γ Bool (Q × Option Bool)
  | false =>
    pop 0 (fun s o => (s.1, o))
      (branch (fun s => s.2.isSome)
        (load (fun s => δ s.1 (s.2.getD false))
          (branch (fun s => s.2.isSome)
            (push 1 (fun s => s.2.getD false) (goto fun _ => false))
            (goto fun _ => false)))
        (goto fun _ => true))
  | true =>
    pop 1 (fun s o => (s.1, o))
      (branch (fun s => s.2.isSome)
        (push 2 (fun s => s.2.getD false) (goto fun _ => true))
        (load (fun _ => (q₀, none)) halt))

/-- The bundled machine. -/
abbrev tm : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := Γ
  Λ := Bool
  main := false
  σ := Q × Option Bool
  initialState := (q₀, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog δ q₀

abbrev Cfg := TM2.Cfg Γ Bool (Q × Option Bool)

theorem iter_succ_some {α : Type} (f : α → Option α) (n : ℕ) (a : α) :
    (flip bind f)^[n + 1] (some a) = (flip bind f)^[n] (f a) := by
  rw [Function.iterate_succ_apply]; rfl

theorem readLoop : ∀ (bs : List Bool) (q : Q) (o : Option Bool) (S : Fin 3 → List Bool),
    S 0 = bs →
    (flip bind (tm δ q₀).step)^[bs.length + 1] (some (⟨some false, (q, o), S⟩ : (tm δ q₀).Cfg)) =
      some ⟨some true, ((bs.foldl (fun q b => (δ q b).1) q), none),
        Function.update (Function.update S 0 []) 1 ((run δ q bs).reverse ++ S 1)⟩
  | [], q, o, S, h => by
    refine (iter_succ_some _ _ _).trans ?_
    simp only [FinTM2.step, tm, TM2.step, prog, TM2.stepAux, h, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, List.length_nil, Function.iterate_zero, id, List.foldl_nil,
      run, List.reverse_nil, List.nil_append]
    congr 2
    funext k
    fin_cases k <;> simp [h]
  | b :: bs, q, o, S, h => by
    rw [List.length_cons]; refine (iter_succ_some _ _ _).trans ?_
    have step : (tm δ q₀).step (⟨some false, (q, o), S⟩ : (tm δ q₀).Cfg) =
        some ⟨some false, δ q b, Function.update (Function.update S 0 bs) 1
          ((δ q b).2.toList ++ S 1)⟩ := by
      cases hd : (δ q b).2 <;>
        simp [FinTM2.step, tm, TM2.step, prog, TM2.stepAux, h, hd] <;>
        first | rfl | (congr 2; funext k; fin_cases k <;> simp)
    rw [step, readLoop bs (δ q b).1 (δ q b).2 _ (by simp)]
    simp only [List.foldl_cons, run]
    congr 2
    funext k
    cases hd : (δ q b).2 <;> fin_cases k <;> simp [hd]

theorem flushLoop : ∀ (z : List Bool) (q : Q) (o : Option Bool) (S : Fin 3 → List Bool),
    S 1 = z →
    (flip bind (tm δ q₀).step)^[z.length + 1] (some (⟨some true, (q, o), S⟩ : (tm δ q₀).Cfg)) =
      some ⟨none, (q₀, none), Function.update (Function.update S 1 []) 2 (z.reverse ++ S 2)⟩
  | [], q, o, S, h => by
    refine (iter_succ_some _ _ _).trans ?_
    simp only [FinTM2.step, tm, TM2.step, prog, TM2.stepAux, h, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, List.length_nil, Function.iterate_zero, id,
      List.reverse_nil, List.nil_append]
    congr 2
    funext k
    fin_cases k <;> simp [h]
  | b :: z, q, o, S, h => by
    rw [List.length_cons]; refine (iter_succ_some _ _ _).trans ?_
    have step : (tm δ q₀).step (⟨some true, (q, o), S⟩ : (tm δ q₀).Cfg) =
        some ⟨some true, (q, some b), Function.update (Function.update S 1 z) 2 (b :: S 2)⟩ := by
      simp [FinTM2.step, tm, TM2.step, prog, TM2.stepAux, h] <;>
        first | rfl | (congr 2; funext k; fin_cases k <;> simp)
    rw [step, flushLoop z q (some b) _ (by simp)]
    congr 2
    funext k
    fin_cases k <;> simp

theorem init_eq (w : List Bool) :
    (initList (tm δ q₀) w : (tm δ q₀).Cfg) = ⟨some false, (q₀, none), Function.update (fun _ => []) 0 w⟩ := by
  simp only [initList]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [tm, eq_mpr_eq_cast]
  · simp [tm, hk]

theorem halt_eq (w : List Bool) :
    (haltList (tm δ q₀) w : (tm δ q₀).Cfg) = ⟨none, (q₀, none), Function.update (fun _ => []) 2 w⟩ := by
  simp only [haltList]
  congr 1
  funext k
  by_cases hk : k = 2
  · subst hk; simp [tm, eq_mpr_eq_cast]
  · simp [tm, hk]

theorem evals (w : List Bool) :
    (flip bind (tm δ q₀).step)^[(run δ q₀ w).length + 1 + (w.length + 1)]
      (some (initList (tm δ q₀) w)) = some (haltList (tm δ q₀) (run δ q₀ w)) := by
  have h1 := readLoop δ q₀ w q₀ none (Function.update (fun _ => []) 0 w) (by simp)
  have h2 := flushLoop δ q₀ (run δ q₀ w).reverse (w.foldl (fun q b => (δ q b).1) q₀) none
    (Function.update (Function.update (Function.update (fun _ => []) 0 w) 0 []) 1
      ((run δ q₀ w).reverse ++ Function.update (fun _ => ([] : List Bool)) 0 w 1)) (by simp)
  have e : (initList (tm δ q₀) w : (tm δ q₀).Cfg) = _ := init_eq δ q₀ w
  have e2 : (haltList (tm δ q₀) (run δ q₀ w) : (tm δ q₀).Cfg) = _ := halt_eq δ q₀ (run δ q₀ w)
  have hlen : (run δ q₀ w).length = (run δ q₀ w).reverse.length := by simp
  calc (flip bind (tm δ q₀).step)^[(run δ q₀ w).length + 1 + (w.length + 1)]
        (some (initList (tm δ q₀) w))
      = (flip bind (tm δ q₀).step)^[(run δ q₀ w).reverse.length + 1]
          ((flip bind (tm δ q₀).step)^[w.length + 1]
            (some (⟨some false, (q₀, none), Function.update (fun _ => []) 0 w⟩ : (tm δ q₀).Cfg))) := by
        rw [Function.iterate_add_apply, ← hlen, e]
    _ = some (haltList (tm δ q₀) (run δ q₀ w)) := by
        rw [h1]
        refine h2.trans ?_
        rw [e2]
        first | rfl | (congr 2; funext k; fin_cases k <;> simp)

/-- **A finite-state transducer is a polynomial-time TM2 computation.** -/
noncomputable def computable : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (run δ q₀) where
  tm := tm δ q₀
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2 * Polynomial.X + 2
  outputsFun w := by
    refine ⟨⟨(run δ q₀ w).length + 1 + (w.length + 1), ?_⟩, ?_⟩
    · have hm : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => by simp
      simp only [id, hm, Option.map_some]
      exact evals δ q₀ w
    · have := run_length_le δ q₀ w
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
        id, List.length_map]
      omega

/-- A word-level machine with matching encodings is a machine for the encoded function. -/
noncomputable def ofWord {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {F : List Bool → List Bool}
    (h : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F)
    (hF : ∀ a, F (ea a) = eb (f a)) : TM2ComputableInPolyTime ea eb f where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun a := by
    have := h.outputsFun (ea a)
    simp only [id] at this
    rw [hF] at this
    exact this

end TM2Transducer

#print axioms TM2Transducer.computable
#print axioms TM2Transducer.ofWord
