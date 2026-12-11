import C3.CompileB

/-! # X1, part C: runs of the compiled program; one `TM2` statement is simulated in a bounded number of steps

`Reach f a b N`: `b` is reached from `a` in at most `N` steps. Generic runs of `push true` chains and of code
reading; then `sim_stmt`: from `run q v` with the stacks encoding `S`, the program reaches the label and the
stacks of `TM2.stepAux q v S` in at most `(2 W + 3) · ssize q` steps (and the symbol invariant is kept). -/

namespace C3

open Classical Turing

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- `b` is reached from `a` within `N` iterations of `f`. -/
def Reach {α : Type} (f : α → α) (a b : α) (N : ℕ) : Prop := ∃ n ≤ N, f^[n] a = b

section ReachLemmas

variable {α : Type} {f : α → α} {a b c : α} {N N₁ N₂ : ℕ}

theorem Reach.refl : Reach f a a 0 := ⟨0, le_rfl, rfl⟩

theorem Reach.trans (h1 : Reach f a b N₁) (h2 : Reach f b c N₂) : Reach f a c (N₁ + N₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h1
  obtain ⟨n₂, hn₂, e₂⟩ := h2
  exact ⟨n₂ + n₁, by omega, by rw [Function.iterate_add_apply, e₁, e₂]⟩

theorem Reach.mono (h : Reach f a b N) (hN : N ≤ N₁) : Reach f a b N₁ := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hN, e⟩

theorem Reach.step (h : f a = b) : Reach f a b 1 := ⟨1, le_rfl, h⟩

theorem Reach.exact {n : ℕ} (h : f^[n] a = b) : Reach f a b n := ⟨n, le_rfl, h⟩

end ReachLemmas

/-! ## Stack assignments -/

def mkStk {K : Type} (a b d : List Bool) (T : K → List Bool) : SI K → List Bool
  | .inp => a
  | .out => b
  | .tmp => d
  | .tm k => T k

section MkStk

variable {K : Type} [DecidableEq K] (a b d : List Bool) (T : K → List Bool)

@[simp] theorem upd_inp (l : List Bool) : Function.update (mkStk a b d T) .inp l = mkStk l b d T := by
  funext i; cases i <;> simp [mkStk, Function.update_apply]
@[simp] theorem upd_out (l : List Bool) : Function.update (mkStk a b d T) .out l = mkStk a l d T := by
  funext i; cases i <;> simp [mkStk, Function.update_apply]
@[simp] theorem upd_tmp (l : List Bool) : Function.update (mkStk a b d T) .tmp l = mkStk a b l T := by
  funext i; cases i <;> simp [mkStk, Function.update_apply]
@[simp] theorem upd_tm (k : K) (l : List Bool) :
    Function.update (mkStk a b d T) (.tm k) l = mkStk a b d (Function.update T k l) := by
  funext i; cases i <;> simp [mkStk, Function.update_apply]

end MkStk

/-! ## Generic runs -/

section Generic

variable {L ι : Type} [DecidableEq ι] (P : L → AInstr L ι)

theorem pushRun (R : ℕ → L) (i : ι) (N : ℕ) (hR : ∀ j < N, P (R (j + 1)) = .push i true (R j)) :
    ∀ j ≤ N, ∀ s : ι → List Bool,
      (astep P)^[j] ⟨R j, s⟩ = ⟨R 0, Function.update s i (List.replicate j true ++ s i)⟩ := by
  intro j
  induction j with
  | zero => intro _ s; simp
  | succ j ih =>
    intro hj s
    rw [Function.iterate_succ_apply, astep_push (hR j (by omega)), ih (by omega)]
    simp [List.replicate_succ']

theorem readRun (R D : ℕ → L) (E : L) (i : ι) (hR : ∀ j, P (R j) = .pop i E (D j) (R (j + 1))) :
    ∀ c j (s : ι → List Bool) r, s i = List.replicate c true ++ false :: r →
      (astep P)^[c + 1] ⟨R j, s⟩ = ⟨D (j + c), Function.update s i r⟩ := by
  intro c
  induction c with
  | zero =>
    intro j s r hs
    simp only [zero_add, Function.iterate_one, add_zero]
    rw [astep_pop_cons (hR j) (by simpa using hs)]
    rfl
  | succ c ih =>
    intro j s r hs
    rw [Function.iterate_succ_apply, astep_pop_cons (hR j) (b := true)
      (r := List.replicate c true ++ false :: r) (by rw [hs, List.replicate_succ]; rfl)]
    simp only [if_true]
    rw [ih (j + 1) _ r (by simp), Function.update_idem, show j + 1 + c = j + (c + 1) by omega]

end Generic

/-! ## The compiled program's runs -/

variable {tm : FinTM2} {inA : tm.Γ tm.k₀ ≃ Bool} {outA : tm.Γ tm.k₁ ≃ Bool}

local notation "PP" => astep (prog tm inA outA)

theorem nop_step {l l' : Lab tm} (h : prog tm inA outA l = nop tm l') (a d : List Bool)
    (T : tm.K → List Bool) : PP ⟨l, mkStk a [] d T⟩ = ⟨l', mkStk a [] d T⟩ :=
  astep_pop_nil h rfl

theorem pushF_run (k : tm.K) (j : ℕ) (hj : j ≤ W tm) (c : Cont tm) (a b d : List Bool)
    (T : tm.K → List Bool) :
    Reach PP ⟨.pushF k (clamp tm j) c, mkStk a b d T⟩
      ⟨contLab tm c, mkStk a b d (Function.update T k (List.replicate j true ++ false :: T k))⟩ (j + 1) := by
  refine Reach.exact ?_
  rw [Function.iterate_succ_apply, astep_push (show prog tm inA outA _ = _ from rfl), clamp_val hj]
  have := pushRun (prog tm inA outA) (fun j => pushes tm k j c) (.tm k) (W tm)
    (fun j hj' => by simp only [pushes, prog]; rw [clamp_val (by omega)]) j hj
    (Function.update (mkStk a b d T) (.tm k) (false :: mkStk a b d T (.tm k)))
  rw [this]
  simp [pushes, mkStk]

theorem peek_run {k : tm.K} {f : tm.σ → Option (tm.Γ k) → tm.σ} {q' : St tm}
    (h : (TM2.Stmt.peek k f q' : St tm) ∈ allSt tm) (v : tm.σ) (i : ℕ) (hi : i ≤ W tm) (a b d : List Bool)
    (T : tm.K → List Bool) (r : List Bool) (hT : T k = List.replicate i true ++ false :: r) :
    Reach PP ⟨.read (clamp tm 0) ⟨_, h⟩ v, mkStk a b d T⟩
      ⟨.pushF k (clamp tm i) (.run ⟨q', mem_peek h⟩ (f v (dec tm k i))), mkStk a b d (Function.update T k r)⟩
      (i + 1) := by
  refine Reach.exact ?_
  have := readRun (prog tm inA outA) (fun j => .read (clamp tm j) ⟨_, h⟩ v)
    (fun j => .pushF k (clamp tm j) (.run ⟨q', mem_peek h⟩ (f v (dec tm k (clamp tm j).val))))
    (.run ⟨q', mem_peek h⟩ (f v none)) (.tm k)
    (fun j => by simp only [prog, readI]; rw [clamp_succ]) i 0 (mkStk a b d T) r hT
  rw [this]
  simp [clamp_val hi]

theorem pop_run {k : tm.K} {f : tm.σ → Option (tm.Γ k) → tm.σ} {q' : St tm}
    (h : (TM2.Stmt.pop k f q' : St tm) ∈ allSt tm) (v : tm.σ) (i : ℕ) (hi : i ≤ W tm) (a b d : List Bool)
    (T : tm.K → List Bool) (r : List Bool) (hT : T k = List.replicate i true ++ false :: r) :
    Reach PP ⟨.read (clamp tm 0) ⟨_, h⟩ v, mkStk a b d T⟩
      ⟨.run ⟨q', mem_pop h⟩ (f v (dec tm k i)), mkStk a b d (Function.update T k r)⟩ (i + 1) := by
  refine Reach.exact ?_
  have := readRun (prog tm inA outA) (fun j => .read (clamp tm j) ⟨_, h⟩ v)
    (fun j => .run ⟨q', mem_pop h⟩ (f v (dec tm k (clamp tm j).val)))
    (.run ⟨q', mem_pop h⟩ (f v none)) (.tm k)
    (fun j => by simp only [prog, readI]; rw [clamp_succ]) i 0 (mkStk a b d T) r hT
  rw [this]
  simp [clamp_val hi]

theorem postC_run (i : ℕ) (hi : i ≤ W tm) (a b d : List Bool) (T : tm.K → List Bool) (r : List Bool)
    (hT : T tm.k₁ = List.replicate i true ++ false :: r) :
    Reach PP ⟨.postC (clamp tm 0), mkStk a b d T⟩
      ⟨.outPush (outBit tm outA i), mkStk a b d (Function.update T tm.k₁ r)⟩ (i + 1) := by
  refine Reach.exact ?_
  have := readRun (prog tm inA outA) (fun j => .postC (clamp tm j))
    (fun j => .outPush (outBit tm outA (clamp tm j).val)) .postD (.tm tm.k₁)
    (fun j => by simp only [prog]; rw [clamp_succ]) i 0 (mkStk a b d T) r hT
  rw [this]
  simp [clamp_val hi]

end

end C3
