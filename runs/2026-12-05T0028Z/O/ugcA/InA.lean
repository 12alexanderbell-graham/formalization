import Closure.UGAIface

/-!
# O155 reader A's input bridge: reader A's 3SAT words to OpenAI's formula words (run 2026-12-05T0028Z)

Reader A's word (`ReaderA.encFormula3`): per clause a flag `true` and three literals `encNat var ++ [neg]`
(`encNat` is OpenAI's `frame` of the binary digits), then `false`. OpenAI's word (`ClosureUGT.encFormula`): per
clause `true` and three literals `positive :: frame name.bits` with `positive = !neg`, then `false`. The polarity
bit moves in front of the name, negated: the name is buffered on a stack.

Stacks `Fin 4`: 0 input, 1 output reversed, 2 buffer, 3 buffer copy and, at the end, the output.
States: `c0` (clause flag or terminator), `nm k`/`nb k` (frame of literal `k`'s name, copied to the buffer),
`sg k` (the polarity bit: `!neg` written), `t1 k` (buffer to stack 3), `t2 k` (stack 3 to the output),
`dr` (drain the input), `fl` (flip the reversed output onto stack 3).

Only reader A's words matter (`InA.comp` is typed), so the step bound is proved on them only, through
`computableT`, a typed copy of `StackMachine.computable`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace UGA

/-! ## A typed `StackMachine.computable` -/

section Typed
variable {K : Type} [Fintype K] [DecidableEq K] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A stack machine that computes `eb (f a)` from `ea a` within a polynomial number of steps, for every `a`, is
a polynomial-time TM2 computation of `f` (encodings `ea`, `eb`).** -/
noncomputable def computableT {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (M : Spec K Q) (q₀ : Q) (k₀ k₁ : K) (p : Polynomial ℕ)
    (h : ∀ a, ∃ t ≤ p.eval (ea a).length, Runs M (.run q₀ (Function.update (fun _ => []) k₀ (ea a)))
      (.done (Function.update (fun _ => []) k₁ (eb (f a)))) t) :
    Turing.TM2ComputableInPolyTime ea eb f where
  tm := tm M q₀ k₀ k₁
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := p
  outputsFun a := by
    refine ⟨⟨Classical.choose (h a), ?_⟩, ?_⟩
    · simp only [Option.map_some]
      have e1 : (List.map (Equiv.refl Bool).invFun (ea a) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₀)) = ea a := List.map_id _
      have e2 : (List.map (Equiv.refl Bool).invFun (eb (f a)) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₁)) = eb (f a) := List.map_id _
      rw [e1, e2, init_eq, halt_eq]
      have := (Classical.choose_spec (h a)).2
      unfold Runs at this
      exact (tm2_iter M _ _).trans (congrArg (Option.map emb) this)
    · have hm : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => List.map_id l
      simpa only [hm] using (Classical.choose_spec (h a)).1

end Typed

/-! ## The machine -/

namespace InAM

inductive AQ
  | c0 | nm (k : Fin 3) | nb (k : Fin 3) | sg (k : Fin 3) | t1 (k : Fin 3) | t2 (k : Fin 3) | dr | fl
  deriving DecidableEq

instance : Fintype AQ := by
  classical
  exact Fintype.ofEquiv (Unit ⊕ (Fin 3 × Fin 5) ⊕ Bool)
    { toFun := fun x => match x with
        | .inl _ => .c0
        | .inr (.inl (k, i)) => match i.val with
          | 0 => .nm k | 1 => .nb k | 2 => .sg k | 3 => .t1 k | _ => .t2 k
        | .inr (.inr b) => if b then .dr else .fl
      invFun := fun q => match q with
        | .c0 => .inl ()
        | .nm k => .inr (.inl (k, 0))
        | .nb k => .inr (.inl (k, 1))
        | .sg k => .inr (.inl (k, 2))
        | .t1 k => .inr (.inl (k, 3))
        | .t2 k => .inr (.inl (k, 4))
        | .dr => .inr (.inr true)
        | .fl => .inr (.inr false)
      left_inv := by
        intro x
        rcases x with _ | ⟨k, i⟩ | b
        · rfl
        · fin_cases i <;> rfl
        · cases b <;> rfl
      right_inv := by intro q; cases q <;> rfl }

/-- `l` pushed on stack `k`. -/
def P (k : Fin 4) (l : List Bool) : Fin 4 → List Bool := fun j => if j = k then l else []
def P0 : Fin 4 → List Bool := fun _ => []

/-- After literal `k`: the next literal, or the next clause. -/
def nextL : Fin 3 → AQ
  | 0 => .nm 1
  | 1 => .nm 2
  | 2 => .c0

def spec : Spec (Fin 4) AQ where
  rd q := match q with
    | .t1 _ => some 2
    | .t2 _ => some 3
    | .fl => some 1
    | _ => some 0
  δ q o := match q, o with
    | .c0, some true => some (.nm 0, P 1 [true])
    | .c0, some false => some (.dr, P 1 [false])
    | .c0, none => some (.dr, P0)
    | .nm k, some true => some (.nb k, P 2 [true])
    | .nm k, some false => some (.sg k, P 2 [false])
    | .nm _, none => some (.dr, P0)
    | .nb k, some b => some (.nm k, P 2 [b])
    | .nb _, none => some (.dr, P0)
    | .sg k, some s => some (.t1 k, P 1 [!s])
    | .sg _, none => some (.dr, P0)
    | .t1 k, some b => some (.t1 k, P 3 [b])
    | .t1 k, none => some (.t2 k, P0)
    | .t2 k, some b => some (.t2 k, P 1 [b])
    | .t2 k, none => some (nextL k, P0)
    | .dr, some _ => some (.dr, P0)
    | .dr, none => some (.fl, P0)
    | .fl, some b => some (.fl, P 3 [b])
    | .fl, none => none

/-! ## Runs with a step bound -/

def Rb (c c' : Cfg (Fin 4) AQ) (n : ℕ) : Prop := ∃ t ≤ n, Runs spec c c' t

theorem Rb.trans {a b c : Cfg (Fin 4) AQ} {m n : ℕ} (h1 : Rb a b m) (h2 : Rb b c n) : Rb a c (m + n) := by
  obtain ⟨t1, ht1, h1⟩ := h1; obtain ⟨t2, ht2, h2⟩ := h2; exact ⟨_, by omega, h1.trans h2⟩

theorem Rb.mono {a b : Cfg (Fin 4) AQ} {m n : ℕ} (h : Rb a b m) (hmn : m ≤ n) : Rb a b n := by
  obtain ⟨t, ht, h⟩ := h; exact ⟨t, by omega, h⟩

theorem Rb.refl (a : Cfg (Fin 4) AQ) : Rb a a 0 := ⟨0, le_rfl, Runs.refl _ _⟩

theorem Rb.single {a b : Cfg (Fin 4) AQ} (h : step spec a = some b) : Rb a b 1 := ⟨1, le_rfl, Runs.single h⟩

macro "cz" : tactic => `(tactic| (
  apply UGA.InAM.Rb.single
  simp [step, popS, spec, P, P0, nextL]
  try (funext k; fin_cases k <;> simp [P, P0])))

/-- Reader A's `encNat` (OpenAI's `frame`) in flat form. -/
def fr (bs : List Bool) : List Bool := (bs.flatMap fun b => [true, b]) ++ [false]

/-- The name's frame read into the buffer. -/
theorem rd_frame (k : Fin 3) (rest O : List Bool) : ∀ (bs B : List Bool),
    Rb (.run (.nm k) ![fr bs ++ rest, O, B, []]) (.run (.sg k) ![rest, O, (fr bs).reverse ++ B, []])
      (fr bs).length
  | [], B => by simp only [fr, List.flatMap_nil, List.nil_append, List.reverse_cons, List.reverse_nil,
      List.singleton_append, List.length_singleton]; cz
  | b :: bs, B => by
    have h1 : Rb (.run (.nm k) ![fr (b :: bs) ++ rest, O, B, []])
        (.run (.nb k) ![b :: (fr bs ++ rest), O, true :: B, []]) 1 := by
      simp only [fr, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]; cz
    have h2 : Rb (.run (.nb k) ![b :: (fr bs ++ rest), O, true :: B, []])
        (.run (.nm k) ![fr bs ++ rest, O, b :: true :: B, []]) 1 := by cz
    have h3 := rd_frame k rest O bs (b :: true :: B)
    have := (h1.trans h2).trans h3
    have hb : 1 + 1 + (fr bs).length ≤ (fr (b :: bs)).length := by simp [fr]; omega
    have h := this.mono hb
    simpa [fr, List.reverse_append, List.append_assoc] using h

theorem t1_loop (k : Fin 3) (r O : List Bool) : ∀ (x y : List Bool),
    Rb (.run (.t1 k) ![r, O, x, y]) (.run (.t2 k) ![r, O, [], x.reverse ++ y]) (x.length + 1)
  | [], y => by simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]; cz
  | b :: x, y => by
    have h1 : Rb (.run (.t1 k) ![r, O, b :: x, y]) (.run (.t1 k) ![r, O, x, b :: y]) 1 := by cz
    have := h1.trans (t1_loop k r O x (b :: y))
    have hb : 1 + (x.length + 1) ≤ (b :: x).length + 1 := by simp; omega
    have h := this.mono hb
    simpa [List.reverse_cons] using h

theorem t2_loop (k : Fin 3) (r : List Bool) : ∀ (y O : List Bool),
    Rb (.run (.t2 k) ![r, O, [], y]) (.run (nextL k) ![r, y.reverse ++ O, [], []]) (y.length + 1)
  | [], O => by simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]; cz
  | b :: y, O => by
    have h1 : Rb (.run (.t2 k) ![r, O, [], b :: y]) (.run (.t2 k) ![r, b :: O, [], y]) 1 := by cz
    have := h1.trans (t2_loop k r y (b :: O))
    have hb : 1 + (y.length + 1) ≤ (b :: y).length + 1 := by simp; omega
    have h := this.mono hb
    simpa [List.reverse_cons] using h

theorem frame_eq (bs : List Bool) : ClosureUGT.frame bs = fr bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ClosureUGT.frame, fr, ih]

theorem encNat_eq (n : ℕ) : ReaderA.encNat n = fr n.bits := rfl

/-- OpenAI's literal of reader A's literal. -/
def litO (l : ReaderA.Lit) : List Bool := (!l.neg) :: fr l.var.bits

/-- One literal. -/
theorem lit_run (k : Fin 3) (l : ReaderA.Lit) (rest O : List Bool) :
    Rb (.run (.nm k) ![ReaderA.encLit l ++ rest, O, [], []])
      (.run (nextL k) ![rest, (litO l).reverse ++ O, [], []]) (4 * (ReaderA.encLit l).length) := by
  have e : ReaderA.encLit l ++ rest = fr l.var.bits ++ (l.neg :: rest) := by
    simp [ReaderA.encLit, ReaderA.encBool, encNat_eq]
  rw [e]
  have h1 := rd_frame k (l.neg :: rest) O l.var.bits []
  have h2 : Rb (.run (.sg k) ![l.neg :: rest, O, (fr l.var.bits).reverse ++ [], []])
      (.run (.t1 k) ![rest, (!l.neg) :: O, (fr l.var.bits).reverse ++ [], []]) 1 := by cz
  have h3 := t1_loop k rest ((!l.neg) :: O) ((fr l.var.bits).reverse ++ []) []
  have h4 := t2_loop k rest (((fr l.var.bits).reverse ++ []).reverse ++ []) ((!l.neg) :: O)
  have := ((h1.trans h2).trans h3).trans h4
  have hl : 1 ≤ (fr l.var.bits).length := by simp [fr]
  have hb : (fr l.var.bits).length + 1 + (((fr l.var.bits).reverse ++ []).length + 1) +
      ((((fr l.var.bits).reverse ++ []).reverse ++ []).length + 1) ≤ 4 * (ReaderA.encLit l).length := by
    simp only [ReaderA.encLit, ReaderA.encBool, encNat_eq, List.length_append, List.length_reverse,
      List.length_nil, List.length_singleton, List.append_nil]
    omega
  have h := this.mono hb
  simpa [litO, List.reverse_cons, List.append_assoc] using h

/-- OpenAI's clause body of reader A's clause. -/
def clO (c : ReaderA.Clause3) : List Bool := true :: (litO c.1 ++ litO c.2.1 ++ litO c.2.2)

theorem clause_run (c : ReaderA.Clause3) (rest O : List Bool) :
    Rb (.run .c0 ![(true :: ReaderA.encClause3 c) ++ rest, O, [], []])
      (.run .c0 ![rest, (clO c).reverse ++ O, [], []]) (4 * (true :: ReaderA.encClause3 c).length) := by
  have h0 : Rb (.run .c0 ![(true :: ReaderA.encClause3 c) ++ rest, O, [], []])
      (.run (.nm 0) ![ReaderA.encLit c.1 ++ (ReaderA.encLit c.2.1 ++ (ReaderA.encLit c.2.2 ++ rest)),
        true :: O, [], []]) 1 := by
    simp only [ReaderA.encClause3, List.cons_append, List.append_assoc]; cz
  have h1 := lit_run 0 c.1 (ReaderA.encLit c.2.1 ++ (ReaderA.encLit c.2.2 ++ rest)) (true :: O)
  have h2 := lit_run 1 c.2.1 (ReaderA.encLit c.2.2 ++ rest) ((litO c.1).reverse ++ true :: O)
  have h3 := lit_run 2 c.2.2 rest ((litO c.2.1).reverse ++ ((litO c.1).reverse ++ true :: O))
  have := ((h0.trans h1).trans h2).trans h3
  have hb : 1 + 4 * (ReaderA.encLit c.1).length + 4 * (ReaderA.encLit c.2.1).length +
      4 * (ReaderA.encLit c.2.2).length ≤ 4 * (true :: ReaderA.encClause3 c).length := by
    simp only [ReaderA.encClause3, List.length_cons, List.length_append]
    omega
  have h := this.mono hb
  simpa [clO, nextL, List.reverse_append, List.append_assoc] using h

/-- OpenAI's word of reader A's formula, without its terminator. -/
def bodyO (φ : ReaderA.Formula3) : List Bool := φ.flatMap clO

theorem clauses_run (rest : List Bool) : ∀ (φ : ReaderA.Formula3) (O : List Bool),
    Rb (.run .c0 ![(φ.flatMap fun c => true :: ReaderA.encClause3 c) ++ rest, O, [], []])
      (.run .c0 ![rest, (bodyO φ).reverse ++ O, [], []])
      (4 * (φ.flatMap fun c => true :: ReaderA.encClause3 c).length)
  | [], O => by simpa [bodyO] using Rb.refl _
  | c :: φ, O => by
    have h1 := clause_run c ((φ.flatMap fun c => true :: ReaderA.encClause3 c) ++ rest) O
    have h2 := clauses_run rest φ ((clO c).reverse ++ O)
    have := h1.trans h2
    have hb : 4 * (true :: ReaderA.encClause3 c).length +
        4 * (φ.flatMap fun c => true :: ReaderA.encClause3 c).length ≤
        4 * ((c :: φ).flatMap fun c => true :: ReaderA.encClause3 c).length := by
      simp only [List.flatMap_cons, List.length_append]
      omega
    have h := this.mono hb
    simpa [bodyO, List.reverse_append, List.append_assoc] using h

theorem flip : ∀ (O out : List Bool),
    Rb (.run .fl ![[], O, [], out]) (.run .fl ![[], [], [], O.reverse ++ out]) O.length
  | [], out => by simpa using Rb.refl _
  | b :: O, out => by
    have h1 : Rb (.run .fl ![[], b :: O, [], out]) (.run .fl ![[], O, [], b :: out]) 1 := by cz
    have := h1.trans (flip O (b :: out))
    exact (by simpa [Nat.add_comm] using this)

/-- The target word. -/
theorem target_eq (φ : ReaderA.Formula3) :
    ClosureUGT.encFormula (ClosureUGT.toFrozenA φ) = bodyO φ ++ [false] := by
  unfold ClosureUGT.encFormula ClosureUGT.toFrozenA bodyO
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.map_cons, List.flatMap_cons, ClosureUGT.encClauses] at ih ⊢
    rw [ih]
    simp [ClosureUGT.encClause, ClosureUGT.encLit, clO, litO, frame_eq]

theorem bodyO_length (φ : ReaderA.Formula3) :
    (bodyO φ).length = (φ.flatMap fun c => true :: ReaderA.encClause3 c).length := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [bodyO, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    simp [clO, litO, ReaderA.encClause3, ReaderA.encLit, ReaderA.encBool, encNat_eq]
    omega

theorem run_valid (φ : ReaderA.Formula3) :
    Rb (.run .c0 (Function.update (fun _ => []) 0 (ReaderA.encFormula3 φ)))
      (.done (Function.update (fun _ => []) 3 (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ))))
      (5 * (ReaderA.encFormula3 φ).length + 3) := by
  set L := (φ.flatMap fun c => true :: ReaderA.encClause3 c) with hL
  have e : Function.update (fun _ => ([] : List Bool)) (0 : Fin 4) (ReaderA.encFormula3 φ) =
      ![L ++ [false], [], [], []] := by
    funext k; fin_cases k <;> rfl
  rw [e]
  have h1 := clauses_run [false] φ []
  have h2 : Rb (.run .c0 ![[false], (bodyO φ).reverse ++ [], [], []])
      (.run .dr ![[], [false] ++ (bodyO φ).reverse ++ [], [], []]) 1 := by cz
  have h3 : Rb (.run .dr ![[], [false] ++ (bodyO φ).reverse ++ [], [], []])
      (.run .fl ![[], [false] ++ (bodyO φ).reverse ++ [], [], []]) 1 := by cz
  have h4 := flip ([false] ++ (bodyO φ).reverse ++ []) []
  have h5 : Rb (.run .fl ![[], [], [], ([false] ++ (bodyO φ).reverse ++ []).reverse ++ []])
      (.done (Function.update (fun _ => []) 3 (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ)))) 1 := by
    apply Rb.single
    simp only [step, popS, spec]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, List.head?_nil, Option.some.injEq, Cfg.done.injEq]
    rw [target_eq]
    funext k; fin_cases k <;> simp
  have := (((h1.trans h2).trans h3).trans h4).trans h5
  refine this.mono ?_
  have hb := bodyO_length φ
  simp only [ReaderA.encFormula3, ReaderA.encList, List.length_append, List.length_reverse,
    List.length_singleton, List.length_nil] at hb ⊢
  rw [← hL] at hb ⊢
  omega

end InAM

open InAM in
/-- **Reader A's input bridge**: a stack machine from reader A's formula words to OpenAI's, within
`5 |w| + 3` steps on reader A's words. -/
noncomputable def inA : InA where
  comp := computableT ReaderA.encFormula3 (id : List Bool → List Bool)
    (fun φ => ClosureUGT.encFormula (ClosureUGT.toFrozenA φ)) spec .c0 0 3
    (Polynomial.C 5 * Polynomial.X + Polynomial.C 3) fun φ => by
      obtain ⟨t, ht, h⟩ := run_valid φ
      exact ⟨t, by simpa using ht, by simpa using h⟩
  fin := fun _ => by change Finite Bool; infer_instance

end UGA

#print axioms UGA.inA
