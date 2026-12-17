import Mathlib

/-!
# Stack machines over arbitrary finite alphabets, and letter transducers between two alphabets
(general tool for target O, run 2026-12-17T2227Z)

Run 2026-12-04T0228Z's `StackMachine` compiles pure-step stack machines to Mathlib's `FinTM2`, but
every stack holds `Bool`. A reading that states a machine's input or output alphabet as something
else (O51: reader A's `EncSym`, reader B's Mathlib `Γ'`) needs a machine whose input stack *is*
that alphabet, because `TM2ComputableInPolyTime` asks for an equivalence `tm.Γ tm.k₀ ≃ αΓ`.

* `StackMachineD.Spec K Γ Q`: the same model with a dependent stack alphabet `Γ : K → Type`
  (each finite, decidable equality); a popped symbol is a `Σ k, Γ k`. `StackMachineD.computable`
  turns a polynomial step bound into `TM2ComputableInPolyTime id id f`, one TM2 step per machine
  step (the branch on the popped symbol is a decision chain over the finite symbol set).
* `LetterTransducer.machine`: a finite-state transducer `δ : Q → α → Q × List β` with final
  output `fin : Q → List β`, for any finite `α`, `β`, as
  `TM2ComputableInPolyTime (id : List α → _) (id : List β → _) (runT δ fin q₀)`, time linear.
* `reencode`: a machine for `g` on codes, with `g (ea a) = eb (f a)`, is a machine for `f`
  under the encodings `ea`, `eb` (same machine, same time bound).

**Overlap, found after this file was written:** run 2026-12-10T2028Z's `StackMachineG` (one finite alphabet for every
stack) with `ETHABCompose.pre` (`idTM α` in front, mapping the reader's letters into a larger alphabet) already gave
machines whose input alphabet is a reader's; it had closed A3 readers A and B. This file's dependent alphabets let input
and output alphabets differ without a common superset, and `machine`/`reencode` package the letter-to-letter case;
either route closes O51 A and B. `scripts/external/tool_index.py` now lists every general tool so this is not repeated.
-/

open Turing

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace StackMachineD

variable {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} [∀ k, DecidableEq (Γ k)]
  [∀ k, Fintype (Γ k)] {Q : Type}

/-- A stack machine with stack alphabets `Γ k`. -/
structure Spec (K : Type) (Γ : K → Type) (Q : Type) where
  rd : Q → Option K
  δ : Q → Option (Σ k, Γ k) → Option (Q × ((k : K) → List (Γ k)))

/-- Configurations: running in a state, or halted. -/
inductive Cfg (K : Type) (Γ : K → Type) (Q : Type)
  | run (q : Q) (S : (k : K) → List (Γ k))
  | done (S : (k : K) → List (Γ k))

/-- Pop from the stack the state reads (if any). -/
def popS (M : Spec K Γ Q) (q : Q) (S : (k : K) → List (Γ k)) :
    Option (Σ k, Γ k) × ((k : K) → List (Γ k)) :=
  match M.rd q with
  | none => (none, S)
  | some k => ((S k).head?.map (Sigma.mk k), Function.update S k (S k).tail)

/-- One step. -/
def step (M : Spec K Γ Q) : Cfg K Γ Q → Option (Cfg K Γ Q)
  | .run q S =>
    some (match M.δ q (popS M q S).1 with
      | none => .done (popS M q S).2
      | some (q', pu) => .run q' (fun k => pu k ++ (popS M q S).2 k))
  | .done _ => none

/-- `t` steps lead from `c` to `c'`. -/
def Runs (M : Spec K Γ Q) (c c' : Cfg K Γ Q) (t : ℕ) : Prop :=
  (flip bind (step M))^[t] (some c) = some c'

theorem Runs.trans {M : Spec K Γ Q} {c c' c'' : Cfg K Γ Q} {a b : ℕ} (h₁ : Runs M c c' a)
    (h₂ : Runs M c' c'' b) : Runs M c c'' (a + b) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem Runs.single {M : Spec K Γ Q} {c c' : Cfg K Γ Q} (h : step M c = some c') : Runs M c c' 1 := by
  simp only [Runs, Function.iterate_one, flip]
  exact h

/-! ## Compilation to TM2 -/

open TM2 TM2.Stmt

abbrev TStmt (Γ : K → Type) (Q : Type) := TM2.Stmt Γ Q (Option (Σ k, Γ k))

/-- Push a constant list so that the stack becomes `l ++ S k`. -/
def pushList (k : K) : List (Γ k) → TStmt Γ Q → TStmt Γ Q
  | [], c => c
  | a :: l, c => pushList k l (push k (fun _ => a) c)

/-- Push `pu k` on every stack of `ks`. -/
def pushAll (ks : List K) (pu : (k : K) → List (Γ k)) (c : TStmt Γ Q) : TStmt Γ Q :=
  ks.foldr (fun k c => pushList k (pu k) c) c

theorem stepAux_pushList (k : K) (l : List (Γ k)) (c : TStmt Γ Q) (v : Option (Σ k, Γ k))
    (S : ∀ k : K, List (Γ k)) :
    stepAux (pushList k l c) v S = stepAux c v (Function.update S k (l ++ S k)) := by
  induction l generalizing c S with
  | nil => simp [pushList]
  | cons a l ih =>
    simp only [pushList, ih, stepAux, Function.update_self, Function.update_idem, List.cons_append]

theorem stepAux_pushAll (ks : List K) (hks : ks.Nodup) (pu : (k : K) → List (Γ k)) (c : TStmt Γ Q)
    (v : Option (Σ k, Γ k)) (S : ∀ k : K, List (Γ k)) :
    stepAux (pushAll ks pu c) v S =
      stepAux c v (fun k => if k ∈ ks then pu k ++ S k else S k) := by
  induction ks generalizing S with
  | nil => simp [pushAll]
  | cons k ks ih =>
    have hk : k ∉ ks := (List.nodup_cons.1 hks).1
    simp only [pushAll, List.foldr_cons] at ih ⊢
    rw [stepAux_pushList, ih (List.nodup_cons.1 hks).2]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj; simp [hk]
    · simp [hj, Function.update_of_ne hj]

/-- The statement executing `δ q o` for a known `o`. -/
noncomputable def body (M : Spec K Γ Q) (q : Q) (o : Option (Σ k, Γ k)) : TStmt Γ Q :=
  match M.δ q o with
  | none => load (fun _ => none) halt
  | some (q', pu) => pushAll (Finset.univ : Finset K).toList pu (load (fun _ => none) (goto fun _ => q'))

/-- Branch on the popped symbol: a decision chain over a list of symbols. -/
noncomputable def chain (M : Spec K Γ Q) (q : Q) : List (Σ k, Γ k) → TStmt Γ Q
  | [] => body M q none
  | x :: l => branch (fun s => decide (s = some x)) (body M q (some x)) (chain M q l)

theorem stepAux_chain_some (M : Spec K Γ Q) (q : Q) (x : Σ k, Γ k) (S : ∀ k : K, List (Γ k)) :
    ∀ l : List (Σ k, Γ k), x ∈ l →
      stepAux (chain M q l) (some x) S = stepAux (body M q (some x)) (some x) S
  | [], h => absurd h List.not_mem_nil
  | y :: l, h => by
    by_cases hxy : x = y
    · subst hxy; simp [chain, stepAux]
    · have hl : x ∈ l := (List.mem_cons.1 h).resolve_left hxy
      simp only [chain, stepAux, Option.some.injEq, hxy, decide_false, Bool.cond_false]
      exact stepAux_chain_some M q x S l hl

theorem stepAux_chain_none (M : Spec K Γ Q) (q : Q) (S : ∀ k : K, List (Γ k)) :
    ∀ l : List (Σ k, Γ k), stepAux (chain M q l) none S = stepAux (body M q none) none S
  | [] => rfl
  | y :: l => by
    simp only [chain, stepAux, reduceCtorEq, decide_false, Bool.cond_false]
    exact stepAux_chain_none M q S l

/-- The TM2 program: label `q` pops (if `rd q`), branches on the symbol, runs `body`. -/
noncomputable def prog (M : Spec K Γ Q) (q : Q) : TStmt Γ Q :=
  match M.rd q with
  | none => body M q none
  | some k => pop k (fun _ o => o.map (Sigma.mk k)) (chain M q (Finset.univ : Finset (Σ k, Γ k)).toList)

/-- Embedding of configurations. -/
def emb : Cfg K Γ Q → TM2.Cfg Γ Q (Option (Σ k, Γ k))
  | .run q S => ⟨some q, none, S⟩
  | .done S => ⟨none, none, S⟩

theorem stepAux_body (M : Spec K Γ Q) (q : Q) (o v : Option (Σ k, Γ k)) (S : ∀ k : K, List (Γ k)) :
    stepAux (body M q o) v S =
      emb (match M.δ q o with
        | none => .done S
        | some (q', pu) => .run q' (fun k => pu k ++ S k)) := by
  unfold body
  rcases h : M.δ q o with _ | ⟨q', pu⟩
  · simp [stepAux, emb]
  · simp only
    rw [stepAux_pushAll _ (Finset.nodup_toList _)]
    simp [stepAux, emb]

theorem tm2_step (M : Spec K Γ Q) (c : Cfg K Γ Q) :
    TM2.step (prog M) (emb c) = (step M c).map emb := by
  cases c with
  | done S => rfl
  | run q S =>
    simp only [emb, TM2.step, step, Option.map_some]
    congr 1
    unfold prog popS
    rcases hr : M.rd q with _ | k
    · simp only
      rw [stepAux_body]; rfl
    · simp only [stepAux]
      rcases ho : (S k).head? with _ | a
      · simp only [Option.map_none]
        rw [stepAux_chain_none, stepAux_body]
        rcases M.δ q none with _ | ⟨q', pu⟩ <;> rfl
      · simp only [Option.map_some]
        rw [stepAux_chain_some M q ⟨k, a⟩ _ _ (Finset.mem_toList.2 (Finset.mem_univ _)), stepAux_body]
        rcases M.δ q (some ⟨k, a⟩) with _ | ⟨q', pu⟩ <;> rfl

theorem iter_none {α : Type} (f : α → Option α) : ∀ t : ℕ, (flip bind f)^[t] none = none
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply]; exact iter_none f t

theorem tm2_iter (M : Spec K Γ Q) : ∀ (t : ℕ) (c : Cfg K Γ Q),
    (flip bind (TM2.step (prog M)))^[t] (some (emb c)) =
      ((flip bind (step M))^[t] (some c)).map emb
  | 0, c => rfl
  | t + 1, c => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e1 : flip bind (TM2.step (prog M)) (some (emb c)) = (step M c).map emb := tm2_step M c
    have e2 : flip bind (step M) (some c) = step M c := rfl
    rw [e1, e2]
    rcases step M c with _ | c'
    · rw [Option.map_none, iter_none, iter_none]; rfl
    · exact tm2_iter M t c'

variable [Fintype Q]

/-- The bundled TM2 machine. -/
noncomputable def tm (M : Spec K Γ Q) (q₀ : Q) (k₀ k₁ : K) : FinTM2 where
  K := K
  k₀ := k₀
  k₁ := k₁
  Γ := Γ
  Λ := Q
  main := q₀
  σ := Option (Σ k, Γ k)
  initialState := none
  Γk₀Fin := inferInstance
  m := prog M

theorem init_eq (M : Spec K Γ Q) (q₀ : Q) (k₀ k₁ : K) (w : List (Γ k₀)) :
    (initList (tm M q₀ k₀ k₁) w : (tm M q₀ k₀ k₁).Cfg) =
      emb (.run q₀ (Function.update (fun _ => []) k₀ w)) := by
  simp only [initList, emb]
  congr 1
  funext k
  by_cases hk : k = k₀
  · subst k
    rw [Function.update_self]
    exact (dif_pos rfl).trans rfl
  · exact (dif_neg hk).trans (Function.update_of_ne hk w (fun _ => [])).symm

theorem halt_eq (M : Spec K Γ Q) (q₀ : Q) (k₀ k₁ : K) (w : List (Γ k₁)) :
    (haltList (tm M q₀ k₀ k₁) w : (tm M q₀ k₀ k₁).Cfg) =
      emb (.done (Function.update (fun _ => []) k₁ w)) := by
  simp only [haltList, emb]
  congr 1
  funext k
  by_cases hk : k = k₁
  · subst k
    rw [Function.update_self]
    exact (dif_pos rfl).trans rfl
  · exact (dif_neg hk).trans (Function.update_of_ne hk w (fun _ => [])).symm

/-- **A stack machine over finite alphabets that computes `f` within a polynomial number of steps
is a polynomial-time TM2 computation** (input alphabet `Γ k₀`, output alphabet `Γ k₁`). -/
noncomputable def computable (M : Spec K Γ Q) (q₀ : Q) (k₀ k₁ : K) (f : List (Γ k₀) → List (Γ k₁))
    (p : Polynomial ℕ)
    (h : ∀ w, ∃ t ≤ p.eval w.length, Runs M (.run q₀ (Function.update (fun _ => []) k₀ w))
      (.done (Function.update (fun _ => []) k₁ (f w))) t) :
    TM2ComputableInPolyTime (id : List (Γ k₀) → List (Γ k₀)) (id : List (Γ k₁) → List (Γ k₁)) f where
  tm := tm M q₀ k₀ k₁
  inputAlphabet := Equiv.refl (Γ k₀)
  outputAlphabet := Equiv.refl (Γ k₁)
  time := p
  outputsFun w := by
    refine ⟨⟨Classical.choose (h w), ?_⟩, ?_⟩
    · simp only [id, Option.map_some]
      have e1 : (List.map (Equiv.refl (Γ k₀)).invFun w :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₀)) = w := List.map_id w
      have e2 : (List.map (Equiv.refl (Γ k₁)).invFun (f w) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₁)) = f w := List.map_id (f w)
      rw [e1, e2, init_eq, halt_eq]
      have := (Classical.choose_spec (h w)).2
      unfold Runs at this
      exact (tm2_iter M _ _).trans (congrArg (Option.map emb) this)
    · have hm : ∀ l : List (Γ k₀), l.map (Equiv.refl (Γ k₀)).invFun = l := fun l => List.map_id l
      simpa only [id, hm] using (Classical.choose_spec (h w)).1

end StackMachineD

/-- **Change of encodings**: a machine computing `g` on codes, with `g (ea a) = eb (f a)` for every
`a`, computes `f` under the encodings `ea` and `eb` (same machine, same time bound). -/
noncomputable def TM2Reencode.reencode {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (M : TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (h : ∀ a, g (ea a) = eb (f a)) : TM2ComputableInPolyTime ea eb f where
  toTM2ComputableAux := M.toTM2ComputableAux
  time := M.time
  outputsFun a := by
    have := M.outputsFun (ea a)
    simp only [id] at this
    rwa [h a] at this

namespace LetterTransducer

open StackMachineD

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {Qt : Type}
  (δt : Qt → α → Qt × List β) (fin : Qt → List β)

/-- The transduction: `δt` per input letter, `fin` at the end. -/
@[simp] def runT : Qt → List α → List β
  | q, [] => fin q
  | q, a :: as => (δt q a).2 ++ runT (δt q a).1 as

theorem runT_length_le (c : ℕ) (hc : ∀ q a, (δt q a).2.length ≤ c) (hf : ∀ q, (fin q).length ≤ c) :
    ∀ (q : Qt) (w : List α), (runT δt fin q w).length ≤ c * w.length + c
  | q, [] => by simpa [runT] using hf q
  | q, a :: as => by
    have := runT_length_le c hc hf (δt q a).1 as
    have := hc q a
    simp only [runT, List.length_append, List.length_cons]
    nlinarith

/-- Three stacks: input (alphabet `α`), buffer and output (alphabet `β`). -/
inductive Stk | inp | buf | out
  deriving DecidableEq

instance : Fintype Stk := ⟨{.inp, .buf, .out}, fun k => by cases k <;> simp⟩

/-- The stack alphabets. -/
def SΓ (α β : Type) : Stk → Type
  | .inp => α
  | .buf => β
  | .out => β

instance instDecEqSΓ (k : Stk) : DecidableEq (SΓ α β k) :=
  match k with
  | .inp => (inferInstance : DecidableEq α)
  | .buf => (inferInstance : DecidableEq β)
  | .out => (inferInstance : DecidableEq β)

instance instFintypeSΓ (k : Stk) : Fintype (SΓ α β k) :=
  match k with
  | .inp => (inferInstance : Fintype α)
  | .buf => (inferInstance : Fintype β)
  | .out => (inferInstance : Fintype β)

/-- Stack contents from three lists. -/
def stks (i : List α) (b o : List β) : (k : Stk) → List (SΓ α β k)
  | .inp => i
  | .buf => b
  | .out => o

/-- Pushes onto the buffer only. -/
def onBuf (l : List β) : (k : Stk) → List (SΓ α β k)
  | .inp => []
  | .buf => l
  | .out => []

/-- Pushes onto the output only. -/
def onOut (l : List β) : (k : Stk) → List (SΓ α β k)
  | .inp => []
  | .buf => []
  | .out => l

/-- States: `some q` = reading in state `q`; `none` = flushing the buffer onto the output. -/
def spec : Spec Stk (SΓ α β) (Option Qt) where
  rd q := match q with
    | some _ => some .inp
    | none => some .buf
  δ q o := match q, o with
    | some q, some ⟨.inp, a⟩ => some (some (δt q a).1, onBuf (α := α) (δt q a).2.reverse)
    | some q, none => some (none, onBuf (α := α) (fin q).reverse)
    | none, some ⟨.buf, b⟩ => some (none, onOut (α := α) [b])
    | _, _ => none

theorem upd_inp (i : List α) (b o : List β) (x : List α) :
    Function.update (stks i b o) Stk.inp x = stks x b o := by
  funext k; cases k <;> rfl

theorem upd_buf (i : List α) (b o : List β) (x : List β) :
    Function.update (stks i b o) Stk.buf x = stks i x o := by
  funext k; cases k <;> rfl

theorem step_read (q : Qt) (a : α) (w : List α) (b o : List β) :
    step (spec δt fin) (.run (some q) (stks (a :: w) b o)) =
      some (.run (some (δt q a).1) (stks w ((δt q a).2.reverse ++ b) o)) := by
  simp only [step, popS, spec]
  have h1 : (stks (a :: w) b o Stk.inp).head?.map (Sigma.mk Stk.inp) =
      some (⟨Stk.inp, a⟩ : Σ k, SΓ α β k) := rfl
  rw [h1]
  simp only [upd_inp]
  congr 2
  funext k; cases k <;> rfl

theorem step_end (q : Qt) (b o : List β) :
    step (spec δt fin) (.run (some q) (stks [] b o)) =
      some (.run none (stks [] ((fin q).reverse ++ b) o)) := by
  simp only [step, popS, spec]
  have h1 : (stks (α := α) [] b o Stk.inp).head?.map (Sigma.mk Stk.inp) = none := rfl
  rw [h1]
  simp only [upd_inp]
  congr 2
  funext k; cases k <;> rfl

theorem step_flush (x : β) (z o : List β) :
    step (spec δt fin) (.run none (stks [] (x :: z) o)) =
      some (.run none (stks (α := α) [] z (x :: o))) := by
  simp only [step, popS, spec]
  have h1 : (stks (α := α) [] (x :: z) o Stk.buf).head?.map (Sigma.mk Stk.buf) =
      some (⟨Stk.buf, x⟩ : Σ k, SΓ α β k) := rfl
  rw [h1]
  simp only [upd_buf]
  congr 2
  funext k; cases k <;> rfl

theorem step_stop (o : List β) :
    step (spec δt fin) (.run none (stks (α := α) [] [] o)) = some (.done (stks [] [] o)) := by
  simp only [step, popS, spec]
  have h1 : (stks (α := α) [] [] o Stk.buf).head?.map (Sigma.mk Stk.buf) = none := rfl
  rw [h1]
  simp only [upd_buf]
  congr 2
  funext k; cases k <;> rfl

theorem read_runs : ∀ (w : List α) (q : Qt) (b : List β),
    Runs (spec δt fin) (.run (some q) (stks w b []))
      (.run none (stks [] ((runT δt fin q w).reverse ++ b) [])) (w.length + 1)
  | [], q, b => by
    simpa using Runs.single (step_end δt fin q b [])
  | a :: w, q, b => by
    have h := (Runs.single (step_read δt fin q a w b [])).trans
      (read_runs w (δt q a).1 ((δt q a).2.reverse ++ b))
    simpa [runT, Nat.add_comm, List.reverse_append, List.append_assoc] using h

theorem flush_runs : ∀ (z o : List β),
    Runs (spec δt fin) (.run none (stks (α := α) [] z o)) (.done (stks [] [] (z.reverse ++ o)))
      (z.length + 1)
  | [], o => by simpa using Runs.single (step_stop δt fin o)
  | x :: z, o => by
    have h := (Runs.single (step_flush δt fin x z o)).trans (flush_runs z (x :: o))
    simpa [Nat.add_comm] using h

theorem init_stks (w : List α) :
    Function.update (fun k => ([] : List (SΓ α β k))) Stk.inp w = stks w [] [] := by
  funext k; cases k <;> rfl

theorem halt_stks (z : List β) :
    Function.update (fun k => ([] : List (SΓ α β k))) Stk.out z = stks (α := α) [] [] z := by
  funext k; cases k <;> rfl

variable [Fintype Qt]

/-- **A finite-state transducer from a finite alphabet `α` to a finite alphabet `β`, with bounded
list outputs, is a polynomial-time TM2 computation** with input alphabet `α` and output alphabet
`β`; time `(c+1)|w| + c + 2`. -/
noncomputable def machine (q₀ : Qt) (c : ℕ) (hc : ∀ q a, (δt q a).2.length ≤ c)
    (hf : ∀ q, (fin q).length ≤ c) :
    TM2ComputableInPolyTime (id : List α → List α) (id : List β → List β) (runT δt fin q₀) :=
  computable (spec δt fin) (some q₀) Stk.inp Stk.out (runT (α := α) (β := β) δt fin q₀ : List α → List β)
    (Polynomial.C (c + 1) * Polynomial.X + Polynomial.C (c + 2)) fun (w : List α) => by
    refine ⟨w.length + 1 + ((runT δt fin q₀ w).length + 1), ?_, ?_⟩
    · have h0 := runT_length_le δt fin c hc hf q₀ w
      have e : Polynomial.eval (List.length w)
          (Polynomial.C (c + 1) * Polynomial.X + Polynomial.C (c + 2) : Polynomial ℕ) =
            (c + 1) * w.length + (c + 2) := by simp
      show w.length + 1 + ((runT δt fin q₀ w).length + 1) ≤ Polynomial.eval (List.length w)
        (Polynomial.C (c + 1) * Polynomial.X + Polynomial.C (c + 2) : Polynomial ℕ)
      rw [e]; nlinarith
    · erw [init_stks, halt_stks]
      have h1 := read_runs δt fin w q₀ []
      rw [List.append_nil] at h1
      have := h1.trans (flush_runs δt fin (runT δt fin q₀ w).reverse [])
      simpa using this

end LetterTransducer

#print axioms LetterTransducer.machine
#print axioms TM2Reencode.reencode
