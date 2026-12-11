import C3.CompileA
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

/-! # X1, part B: the compiler of a `FinTM2` into an abstract stack program

Stacks (`SI`): `inp` (reader A's input), `out` (reader A's output), `tmp` (a scratch stack), and one Bool stack
`tm k` per `TM2` stack `k`. A `TM2` symbol `γ` of stack `k` is written as the unary code
`replicate (idx ⟨k, γ⟩) true ++ [false]`, where `idx` numbers the finite set `symP` of all symbols that can ever
be on a stack (all input symbols, and every value a `push` of the program can push).

Labels (`Lab`, a `Fintype`): `run q v` executes the statement `q` (a subtree of the program, `Q`) in local
state `v`; `pushF`/`pushT` write a code; `read` reads a code for a `peek`/`pop`; `preA`, `tmpPush`, `preB` copy the
input onto stack `tm k₀`; `postC`, `outPush`, `postD`, `resPush` copy stack `tm k₁` to `out` at the end. -/

namespace C3

open Classical Turing

noncomputable section

inductive SI (K : Type) where
  | inp | out | tmp | tm (k : K)
  deriving DecidableEq, Fintype

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (tm : FinTM2)

abbrev St : Type := TM2.Stmt tm.Γ tm.Λ tm.σ

/-- All statements of the program (subtrees of the function bodies). -/
def allSt : Finset (St tm) := Finset.univ.biUnion fun l => TM2.stmts₁ (tm.m l)

abbrev Q : Type := {q : St tm // q ∈ allSt tm}

/-- The value a statement pushes in a local state. -/
def pushVals : St tm → tm.σ → Finset (Σ k, tm.Γ k)
  | .push k f _, v => {⟨k, f v⟩}
  | _, _ => ∅

/-- Every symbol that can be on a stack. -/
def symP : Finset (Σ k, tm.Γ k) :=
  (Finset.univ.image fun γ : tm.Γ tm.k₀ => (⟨tm.k₀, γ⟩ : Σ k, tm.Γ k)) ∪
    (allSt tm ×ˢ (Finset.univ : Finset tm.σ)).biUnion fun p => pushVals tm p.1 p.2

def W : ℕ := (symP tm).card

def idx (x : Σ k, tm.Γ k) : ℕ := if h : x ∈ symP tm then ((symP tm).equivFin ⟨x, h⟩).val else 0

def code (k : tm.K) (γ : tm.Γ k) : List Bool := List.replicate (idx tm ⟨k, γ⟩) true ++ [false]

def enc (k : tm.K) (l : List (tm.Γ k)) : List Bool := l.flatMap (code tm k)

def encS (S : ∀ k, List (tm.Γ k)) : tm.K → List Bool := fun k => enc tm k (S k)

def dec (k : tm.K) (j : ℕ) : Option (tm.Γ k) :=
  if h : ∃ γ : tm.Γ k, (⟨k, γ⟩ : Σ k, tm.Γ k) ∈ symP tm ∧ idx tm ⟨k, γ⟩ = j then some h.choose else none

def clamp (n : ℕ) : Fin (W tm + 1) := ⟨min n (W tm), by omega⟩

inductive Cont where
  | run (q : Q tm) (v : tm.σ)
  | preB
  deriving Fintype

inductive Lab where
  | preA
  | tmpPush (b : Bool)
  | preB
  | run (q : Q tm) (v : tm.σ)
  | pushT (k : tm.K) (j : Fin (W tm + 1)) (c : Cont tm)
  | pushF (k : tm.K) (j : Fin (W tm + 1)) (c : Cont tm)
  | read (j : Fin (W tm + 1)) (q : Q tm) (v : tm.σ)
  | postC (j : Fin (W tm + 1))
  | outPush (b : Bool)
  | postD
  | resPush (b : Bool)
  | fin
  deriving Fintype

/-! ## Membership of subtrees -/

section Mem

variable {tm}

theorem mem_m (l : tm.Λ) : tm.m l ∈ allSt tm :=
  Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_self⟩

theorem mem_sub {q q' : St tm} (h : q' ∈ TM2.stmts₁ q) (hq : q ∈ allSt tm) : q' ∈ allSt tm := by
  obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hq
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_trans hl h⟩

theorem mem_push {k f q} (h : (TM2.Stmt.push k f q : St tm) ∈ allSt tm) : q ∈ allSt tm :=
  mem_sub (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem mem_peek {k f q} (h : (TM2.Stmt.peek k f q : St tm) ∈ allSt tm) : q ∈ allSt tm :=
  mem_sub (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem mem_pop {k f q} (h : (TM2.Stmt.pop k f q : St tm) ∈ allSt tm) : q ∈ allSt tm :=
  mem_sub (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem mem_load {a q} (h : (TM2.Stmt.load a q : St tm) ∈ allSt tm) : q ∈ allSt tm :=
  mem_sub (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem mem_br1 {p q₁ q₂} (h : (TM2.Stmt.branch p q₁ q₂ : St tm) ∈ allSt tm) : q₁ ∈ allSt tm :=
  mem_sub (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem mem_br2 {p q₁ q₂} (h : (TM2.Stmt.branch p q₁ q₂ : St tm) ∈ allSt tm) : q₂ ∈ allSt tm :=
  mem_sub (by simp [TM2.stmts₁, TM2.stmts₁_self]) h

end Mem

/-! ## The program -/

def contLab : Cont tm → Lab tm
  | .run q v => .run q v
  | .preB => .preB

/-- Push `j` more `true`s on `tm k`, then continue with `c`. -/
def pushes (k : tm.K) (j : ℕ) (c : Cont tm) : Lab tm :=
  match j with
  | 0 => contLab tm c
  | j + 1 => .pushT k (clamp tm j) c

def nop (l : Lab tm) : AInstr (Lab tm) (SI tm.K) := .pop .out l l l

def runI : (q : St tm) → q ∈ allSt tm → tm.σ → AInstr (Lab tm) (SI tm.K)
  | .push k f q', h, v => nop tm (.pushF k (clamp tm (idx tm ⟨k, f v⟩)) (.run ⟨q', mem_push h⟩ v))
  | .peek k f q', h, v => nop tm (.read (clamp tm 0) ⟨.peek k f q', h⟩ v)
  | .pop k f q', h, v => nop tm (.read (clamp tm 0) ⟨.pop k f q', h⟩ v)
  | .load a q', h, v => nop tm (.run ⟨q', mem_load h⟩ (a v))
  | .branch p q₁ q₂, h, v => nop tm (cond (p v) (.run ⟨q₁, mem_br1 h⟩ v) (.run ⟨q₂, mem_br2 h⟩ v))
  | .goto f, _, v => nop tm (.run ⟨tm.m (f v), mem_m _⟩ v)
  | .halt, _, _ => nop tm (.postC (clamp tm 0))

def readI (j : Fin (W tm + 1)) : (q : St tm) → q ∈ allSt tm → tm.σ → AInstr (Lab tm) (SI tm.K)
  | .peek k f q', h, v => .pop (.tm k) (.run ⟨q', mem_peek h⟩ (f v none))
      (.pushF k j (.run ⟨q', mem_peek h⟩ (f v (dec tm k j.val)))) (.read (clamp tm (j.val + 1)) ⟨.peek k f q', h⟩ v)
  | .pop k f q', h, v => .pop (.tm k) (.run ⟨q', mem_pop h⟩ (f v none))
      (.run ⟨q', mem_pop h⟩ (f v (dec tm k j.val))) (.read (clamp tm (j.val + 1)) ⟨.pop k f q', h⟩ v)
  | _, _, _ => .halt

variable (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)

def outBit (j : ℕ) : Bool :=
  match dec tm tm.k₁ j with
  | some γ => outA γ
  | none => false

def prog : Lab tm → AInstr (Lab tm) (SI tm.K)
  | .preA => .pop .inp .preB (.tmpPush false) (.tmpPush true)
  | .tmpPush b => .push .tmp b .preA
  | .preB => .pop .tmp (.run ⟨tm.m tm.main, mem_m _⟩ tm.initialState)
      (.pushF tm.k₀ (clamp tm (idx tm ⟨tm.k₀, inA.symm false⟩)) .preB)
      (.pushF tm.k₀ (clamp tm (idx tm ⟨tm.k₀, inA.symm true⟩)) .preB)
  | .run q v => runI tm q.1 q.2 v
  | .pushT k j c => .push (.tm k) true (pushes tm k j c)
  | .pushF k j c => .push (.tm k) false (pushes tm k j c)
  | .read j q v => readI tm j q.1 q.2 v
  | .postC j => .pop (.tm tm.k₁) .postD (.outPush (outBit tm outA j.val)) (.postC (clamp tm (j.val + 1)))
  | .outPush b => .push .tmp b (.postC (clamp tm 0))
  | .postD => .pop .tmp .fin (.resPush false) (.resPush true)
  | .resPush b => .push .out b .postD
  | .fin => .halt

/-! ## Facts about the code -/

section Code

variable {tm}

theorem idx_lt {x : Σ k, tm.Γ k} (h : x ∈ symP tm) : idx tm x < W tm := by
  simp only [idx, dif_pos h, W]; exact Fin.isLt _

theorem idx_inj {x y : Σ k, tm.Γ k} (hx : x ∈ symP tm) (hy : y ∈ symP tm) (h : idx tm x = idx tm y) :
    x = y := by
  simp only [idx, dif_pos hx, dif_pos hy] at h
  exact congrArg Subtype.val ((symP tm).equivFin.injective (Fin.ext h))

theorem dec_idx {k : tm.K} {γ : tm.Γ k} (h : (⟨k, γ⟩ : Σ k, tm.Γ k) ∈ symP tm) :
    dec tm k (idx tm ⟨k, γ⟩) = some γ := by
  have hex : ∃ γ' : tm.Γ k, (⟨k, γ'⟩ : Σ k, tm.Γ k) ∈ symP tm ∧ idx tm ⟨k, γ'⟩ = idx tm ⟨k, γ⟩ := ⟨γ, h, rfl⟩
  simp only [dec, dif_pos hex, Option.some.injEq]
  have := idx_inj hex.choose_spec.1 h hex.choose_spec.2
  exact eq_of_heq (Sigma.mk.inj_iff.1 this).2

theorem mem_symP_in (γ : tm.Γ tm.k₀) : (⟨tm.k₀, γ⟩ : Σ k, tm.Γ k) ∈ symP tm :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, Finset.mem_univ _, rfl⟩)

theorem mem_symP_push {k f q} (h : (TM2.Stmt.push k f q : St tm) ∈ allSt tm) (v : tm.σ) :
    (⟨k, f v⟩ : Σ k, tm.Γ k) ∈ symP tm :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(_, v), Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩,
    by simp [pushVals]⟩)

theorem clamp_val {n : ℕ} (h : n ≤ W tm) : (clamp tm n).val = n := by simp [clamp, h]

theorem clamp_succ (n : ℕ) : clamp tm ((clamp tm n).val + 1) = clamp tm (n + 1) := by
  apply Fin.ext; simp only [clamp]; omega

theorem enc_cons (k : tm.K) (γ : tm.Γ k) (l : List (tm.Γ k)) :
    enc tm k (γ :: l) = List.replicate (idx tm ⟨k, γ⟩) true ++ false :: enc tm k l := by
  simp [enc, code]

theorem enc_nil (k : tm.K) : enc tm k [] = [] := rfl

theorem length_le_enc (k : tm.K) (l : List (tm.Γ k)) : l.length ≤ (enc tm k l).length := by
  induction l with
  | nil => simp [enc]
  | cons γ l ih => rw [enc_cons]; simp; omega

theorem encS_update (S : ∀ k, List (tm.Γ k)) (k : tm.K) (l : List (tm.Γ k)) :
    encS tm (Function.update S k l) = Function.update (encS tm S) k (enc tm k l) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [encS]
  · simp [encS, Function.update_of_ne h]

end Code

end

end C3
