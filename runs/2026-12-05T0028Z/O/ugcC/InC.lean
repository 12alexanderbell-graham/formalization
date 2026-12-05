import Closure.UGCIface

/-!
# O155 reader C's input bridge: reader C's 3SAT words to OpenAI's formula words (run 2026-12-05T0028Z)

Reader C's word (`ReaderC.encCNF3`): the clause count `encNum m`, then per clause three literals
`neg :: encNum var` (`encNum n = 1^len 0 binDigits n`, big-endian). OpenAI's word (`ClosureUGT.encFormula`): per
clause `true` and three literals `positive :: frame name.bits` with `positive = !neg` (little-endian), then `false`.

Stacks `Fin 4`: 0 input, 1 output reversed, 2 length marks, 3 digit buffer and, at the end, the output.
States: `hT`/`hD`/`hR` skip the header (marks, then one mark per digit); `lit k` reads literal `k`'s sign and
writes `!neg` (preceded by the clause flag `true` when `k = 0`; at the end of the input `lit 0` writes the closing
`false`); `un k` reads the unary length into marks; `dg k`/`dd k` read one digit per mark onto the buffer (least
significant ends on top); `em k` writes `true, b` per buffered digit, then `false`; `dr` drains garbage; `fl` flips
the reversed output onto stack 3. Only reader C's words matter (`InC.comp` is typed): `computableT`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace UGC

/-! ## A typed `StackMachine.computable` (as run 2026-12-05T0028Z's `UGA.computableT`) -/

section Typed
variable {K : Type} [Fintype K] [DecidableEq K] {Q : Type} [Fintype Q] [DecidableEq Q]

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

/-! ## Big-endian digits (as run 2026-12-04T1028Z's `UGamesNPC.binDigits_eq`) -/

theorem bits_ne (n : ℕ) (h : n ≠ 0) : Nat.bits n = decide (n % 2 = 1) :: Nat.bits (n / 2) := by
  have e : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
    rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega
  have := Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) (fun h0 => by
    have : n = 1 := by omega
    subst this; rfl)
  rw [e] at this
  exact this

theorem binDigits_eq : ∀ n : ℕ, ReaderC.binDigits n = (Nat.bits n).reverse
  | n => by
    rw [ReaderC.binDigits]
    split_ifs with h
    · subst h; simp
    · rw [bits_ne n h, List.reverse_cons, binDigits_eq (n / 2)]
termination_by n => n
decreasing_by omega

/-! ## The machine -/

namespace InCM

inductive CQ
  | hT | hD | hR | dr | fl
  | lit (k : Fin 3) | un (k : Fin 3) | dg (k : Fin 3) | dd (k : Fin 3) | em (k : Fin 3)
  deriving DecidableEq

instance : Fintype CQ := by
  classical
  exact Fintype.ofEquiv (Fin 5 ⊕ (Fin 3 × Fin 5))
    { toFun := fun x => match x with
        | .inl i => match i.val with
          | 0 => .hT | 1 => .hD | 2 => .hR | 3 => .dr | _ => .fl
        | .inr (k, i) => match i.val with
          | 0 => .lit k | 1 => .un k | 2 => .dg k | 3 => .dd k | _ => .em k
      invFun := fun q => match q with
        | .hT => .inl 0
        | .hD => .inl 1
        | .hR => .inl 2
        | .dr => .inl 3
        | .fl => .inl 4
        | .lit k => .inr (k, 0)
        | .un k => .inr (k, 1)
        | .dg k => .inr (k, 2)
        | .dd k => .inr (k, 3)
        | .em k => .inr (k, 4)
      left_inv := by
        intro x
        rcases x with i | ⟨k, i⟩
        · fin_cases i <;> rfl
        · fin_cases i <;> rfl
      right_inv := by intro q; cases q <;> rfl }

def P (k : Fin 4) (l : List Bool) : Fin 4 → List Bool := fun j => if j = k then l else []
def P0 : Fin 4 → List Bool := fun _ => []

/-- After literal `k`: the next literal (`lit 0` starts the next clause). -/
def nextL : Fin 3 → CQ
  | 0 => .lit 1
  | 1 => .lit 2
  | 2 => .lit 0

/-- What `lit k` pushes on the reversed output for sign `s`: `!s`, preceded by the clause flag when `k = 0`. -/
def litPush : Fin 3 → Bool → List Bool
  | 0, s => [!s, true]
  | 1, s => [!s]
  | 2, s => [!s]

def spec : Spec (Fin 4) CQ where
  rd q := match q with
    | .hD => some 2
    | .dg _ => some 2
    | .em _ => some 3
    | .fl => some 1
    | _ => some 0
  δ q o := match q, o with
    | .hT, some true => some (.hT, P 2 [true])
    | .hT, some false => some (.hD, P0)
    | .hT, none => some (.dr, P0)
    | .hD, some _ => some (.hR, P0)
    | .hD, none => some (.lit 0, P0)
    | .hR, some _ => some (.hD, P0)
    | .hR, none => some (.dr, P0)
    | .lit k, some s => some (.un k, P 1 (litPush k s))
    | .lit 0, none => some (.fl, P 1 [false])
    | .lit _, none => some (.dr, P0)
    | .un k, some true => some (.un k, P 2 [true])
    | .un k, some false => some (.dg k, P0)
    | .un _, none => some (.dr, P0)
    | .dg k, some _ => some (.dd k, P0)
    | .dg k, none => some (.em k, P0)
    | .dd k, some b => some (.dg k, P 3 [b])
    | .dd _, none => some (.dr, P0)
    | .em k, some b => some (.em k, P 1 [b, true])
    | .em k, none => some (nextL k, P 1 [false])
    | .dr, some _ => some (.dr, P0)
    | .dr, none => some (.fl, P0)
    | .fl, some b => some (.fl, P 3 [b])
    | .fl, none => none

/-! ## Runs with a step bound -/

def Rb (c c' : Cfg (Fin 4) CQ) (n : ℕ) : Prop := ∃ t ≤ n, Runs spec c c' t

theorem Rb.trans {a b c : Cfg (Fin 4) CQ} {m n : ℕ} (h1 : Rb a b m) (h2 : Rb b c n) : Rb a c (m + n) := by
  obtain ⟨t1, ht1, h1⟩ := h1; obtain ⟨t2, ht2, h2⟩ := h2; exact ⟨_, by omega, h1.trans h2⟩

theorem Rb.mono {a b : Cfg (Fin 4) CQ} {m n : ℕ} (h : Rb a b m) (hmn : m ≤ n) : Rb a b n := by
  obtain ⟨t, ht, h⟩ := h; exact ⟨t, by omega, h⟩

theorem Rb.refl (a : Cfg (Fin 4) CQ) : Rb a a 0 := ⟨0, le_rfl, Runs.refl _ _⟩

theorem Rb.single {a b : Cfg (Fin 4) CQ} (h : step spec a = some b) : Rb a b 1 := ⟨1, le_rfl, Runs.single h⟩

macro "cz" : tactic => `(tactic| (
  apply UGC.InCM.Rb.single
  simp [step, popS, spec, P, P0, nextL, litPush]
  try (funext k; fin_cases k <;> simp [P, P0])))

/-- OpenAI's `frame` in flat form. -/
def fr (bs : List Bool) : List Bool := (bs.flatMap fun b => [true, b]) ++ [false]

theorem frame_eq (bs : List Bool) : ClosureUGT.frame bs = fr bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ClosureUGT.frame, fr, ih]

/-! ### Header -/

theorem hT_loop (rest : List Bool) : ∀ (j : ℕ) (M : List Bool),
    Rb (.run .hT ![List.replicate j true ++ false :: rest, [], M, []])
      (.run .hD ![rest, [], List.replicate j true ++ M, []]) (j + 1)
  | 0, M => by simp only [List.replicate_zero, List.nil_append, Nat.zero_add]; cz
  | j + 1, M => by
    have h1 : Rb (.run .hT ![List.replicate (j + 1) true ++ false :: rest, [], M, []])
        (.run .hT ![List.replicate j true ++ false :: rest, [], true :: M, []]) 1 := by
      simp only [List.replicate_succ, List.cons_append]; cz
    have := h1.trans (hT_loop rest j (true :: M))
    have e : List.replicate j true ++ true :: M = List.replicate (j + 1) true ++ M := by
      simp [List.replicate_succ']
    rw [e] at this
    exact this.mono (by omega)

theorem hD_loop (rest : List Bool) : ∀ ds : List Bool,
    Rb (.run .hD ![ds ++ rest, [], List.replicate ds.length true, []])
      (.run (.lit 0) ![rest, [], [], []]) (2 * ds.length + 1)
  | [] => by simp only [List.nil_append, List.length_nil, List.replicate_zero]; cz
  | b :: ds => by
    have h1 : Rb (.run .hD ![(b :: ds) ++ rest, [], List.replicate (b :: ds).length true, []])
        (.run .hR ![b :: (ds ++ rest), [], List.replicate ds.length true, []]) 1 := by
      simp only [List.length_cons, List.replicate_succ, List.cons_append]; cz
    have h2 : Rb (.run .hR ![b :: (ds ++ rest), [], List.replicate ds.length true, []])
        (.run .hD ![ds ++ rest, [], List.replicate ds.length true, []]) 1 := by cz
    have := (h1.trans h2).trans (hD_loop rest ds)
    exact this.mono (by simp; omega)

/-! ### One literal -/

theorem un_loop (k : Fin 3) (rest O : List Bool) : ∀ (j : ℕ) (M : List Bool),
    Rb (.run (.un k) ![List.replicate j true ++ false :: rest, O, M, []])
      (.run (.dg k) ![rest, O, List.replicate j true ++ M, []]) (j + 1)
  | 0, M => by simp only [List.replicate_zero, List.nil_append, Nat.zero_add]; cz
  | j + 1, M => by
    have h1 : Rb (.run (.un k) ![List.replicate (j + 1) true ++ false :: rest, O, M, []])
        (.run (.un k) ![List.replicate j true ++ false :: rest, O, true :: M, []]) 1 := by
      simp only [List.replicate_succ, List.cons_append]; cz
    have := h1.trans (un_loop k rest O j (true :: M))
    have e : List.replicate j true ++ true :: M = List.replicate (j + 1) true ++ M := by
      simp [List.replicate_succ']
    rw [e] at this
    exact this.mono (by omega)

theorem dg_loop (k : Fin 3) (rest O : List Bool) : ∀ (ds D : List Bool),
    Rb (.run (.dg k) ![ds ++ rest, O, List.replicate ds.length true, D])
      (.run (.em k) ![rest, O, [], ds.reverse ++ D]) (2 * ds.length + 1)
  | [], D => by simp only [List.nil_append, List.length_nil, List.replicate_zero, List.reverse_nil]; cz
  | b :: ds, D => by
    have h1 : Rb (.run (.dg k) ![(b :: ds) ++ rest, O, List.replicate (b :: ds).length true, D])
        (.run (.dd k) ![b :: (ds ++ rest), O, List.replicate ds.length true, D]) 1 := by
      simp only [List.length_cons, List.replicate_succ, List.cons_append]; cz
    have h2 : Rb (.run (.dd k) ![b :: (ds ++ rest), O, List.replicate ds.length true, D])
        (.run (.dg k) ![ds ++ rest, O, List.replicate ds.length true, b :: D]) 1 := by cz
    have := (h1.trans h2).trans (dg_loop k rest O ds (b :: D))
    have h := this.mono (show 1 + 1 + (2 * ds.length + 1) ≤ 2 * (b :: ds).length + 1 by simp; omega)
    simpa [List.reverse_cons, List.append_assoc] using h

theorem em_loop (k : Fin 3) (rest : List Bool) : ∀ (bs O : List Bool),
    Rb (.run (.em k) ![rest, O, [], bs]) (.run (nextL k) ![rest, (fr bs).reverse ++ O, [], []])
      (bs.length + 1)
  | [], O => by simp only [fr, List.flatMap_nil, List.nil_append, List.reverse_cons, List.reverse_nil,
      List.length_nil, Nat.zero_add]; cz
  | b :: bs, O => by
    have h1 : Rb (.run (.em k) ![rest, O, [], b :: bs]) (.run (.em k) ![rest, b :: true :: O, [], bs]) 1 := by
      cz
    have := h1.trans (em_loop k rest bs (b :: true :: O))
    have h := this.mono (show 1 + (bs.length + 1) ≤ (b :: bs).length + 1 by simp; omega)
    simpa [fr, List.reverse_append, List.append_assoc] using h

/-- OpenAI's literal (with the clause flag for `k = 0`) of reader C's literal. -/
def litOut (k : Fin 3) (l : ReaderC.PLit) : List Bool := (litPush k l.neg).reverse ++ fr l.var.bits

theorem litPush_len (k : Fin 3) (s : Bool) : (litPush k s).length ≤ 2 := by
  fin_cases k <;> simp [litPush]

theorem lit_run (k : Fin 3) (l : ReaderC.PLit) (rest O : List Bool) :
    Rb (.run (.lit k) ![ReaderC.encLit l ++ rest, O, [], []])
      (.run (nextL k) ![rest, (litOut k l).reverse ++ O, [], []]) (2 * (ReaderC.encLit l).length) := by
  set ds := ReaderC.binDigits l.var with hds
  have e : ReaderC.encLit l ++ rest = l.neg :: (List.replicate ds.length true ++ false :: (ds ++ rest)) := by
    simp [ReaderC.encLit, ReaderC.encNum, hds]
  rw [e]
  have h1 : Rb (.run (.lit k) ![l.neg :: (List.replicate ds.length true ++ false :: (ds ++ rest)), O, [], []])
      (.run (.un k) ![List.replicate ds.length true ++ false :: (ds ++ rest), litPush k l.neg ++ O, [], []]) 1 := by
    apply Rb.single
    simp [step, popS, spec]
    funext j; fin_cases j <;> simp [P]
  have h2 := un_loop k (ds ++ rest) (litPush k l.neg ++ O) ds.length []
  rw [List.append_nil] at h2
  have h3 := dg_loop k rest (litPush k l.neg ++ O) ds []
  have h4 := em_loop k rest (ds.reverse ++ []) (litPush k l.neg ++ O)
  have := ((h1.trans h2).trans h3).trans h4
  have hb : ds.reverse = l.var.bits := by rw [hds, binDigits_eq, List.reverse_reverse]
  rw [List.append_nil, hb] at this
  have hl : (l.var.bits).length = ds.length := by rw [← hb, List.length_reverse]
  have hbd : 1 + (ds.length + 1) + (2 * ds.length + 1) + (l.var.bits.length + 1) ≤
      2 * (ReaderC.encLit l).length := by
    simp only [ReaderC.encLit, ReaderC.encNum, List.length_cons, List.length_append, List.length_replicate, ← hds]
    omega
  have h := this.mono hbd
  simpa [litOut, List.reverse_append, List.append_assoc] using h

/-! ### Clauses -/

def encCl (C : ReaderC.Clause3) : List Bool :=
  ReaderC.encLit C.l1 ++ ReaderC.encLit C.l2 ++ ReaderC.encLit C.l3

def clOut (C : ReaderC.Clause3) : List Bool := litOut 0 C.l1 ++ litOut 1 C.l2 ++ litOut 2 C.l3

theorem clause_run (C : ReaderC.Clause3) (rest O : List Bool) :
    Rb (.run (.lit 0) ![encCl C ++ rest, O, [], []]) (.run (.lit 0) ![rest, (clOut C).reverse ++ O, [], []])
      (2 * (encCl C).length) := by
  have h1 := lit_run 0 C.l1 (ReaderC.encLit C.l2 ++ (ReaderC.encLit C.l3 ++ rest)) O
  have h2 := lit_run 1 C.l2 (ReaderC.encLit C.l3 ++ rest) ((litOut 0 C.l1).reverse ++ O)
  have h3 := lit_run 2 C.l3 rest ((litOut 1 C.l2).reverse ++ ((litOut 0 C.l1).reverse ++ O))
  have := (h1.trans h2).trans h3
  simp only [nextL] at this
  have h := this.mono (show 2 * (ReaderC.encLit C.l1).length + 2 * (ReaderC.encLit C.l2).length +
      2 * (ReaderC.encLit C.l3).length ≤ 2 * (encCl C).length by simp [encCl]; omega)
  simpa [encCl, clOut, List.reverse_append, List.append_assoc] using h

theorem clauses_run (rest : List Bool) : ∀ (φ : ReaderC.CNF3) (O : List Bool),
    Rb (.run (.lit 0) ![φ.flatMap encCl ++ rest, O, [], []])
      (.run (.lit 0) ![rest, (φ.flatMap clOut).reverse ++ O, [], []]) (2 * (φ.flatMap encCl).length)
  | [], O => by simpa using Rb.refl _
  | C :: φ, O => by
    have h1 := clause_run C (φ.flatMap encCl ++ rest) O
    have h2 := clauses_run rest φ ((clOut C).reverse ++ O)
    have := h1.trans h2
    have h := this.mono (show 2 * (encCl C).length + 2 * (φ.flatMap encCl).length ≤
      2 * ((C :: φ).flatMap encCl).length by simp only [List.flatMap_cons, List.length_append]; omega)
    simpa [List.reverse_append, List.append_assoc] using h

theorem flip : ∀ (O out : List Bool),
    Rb (.run .fl ![[], O, [], out]) (.run .fl ![[], [], [], O.reverse ++ out]) O.length
  | [], out => by simpa using Rb.refl _
  | b :: O, out => by
    have h1 : Rb (.run .fl ![[], b :: O, [], out]) (.run .fl ![[], O, [], b :: out]) 1 := by cz
    have := h1.trans (flip O (b :: out))
    exact (by simpa [Nat.add_comm] using this)

/-! ### The whole word -/

theorem target_eq (φ : ReaderC.CNF3) :
    ClosureUGT.encFormula (toFrozenC φ) = φ.flatMap clOut ++ [false] := by
  unfold ClosureUGT.encFormula toFrozenC
  induction φ with
  | nil => rfl
  | cons C φ ih =>
    simp only [List.map_cons, List.flatMap_cons, ClosureUGT.encClauses] at ih ⊢
    rw [ih]
    simp [ClosureUGT.encClause, ClosureUGT.encLit, clC, litC, clOut, litOut, litPush, frame_eq]

theorem clOut_len (C : ReaderC.Clause3) : (clOut C).length ≤ 2 * (encCl C).length := by
  have hl : ∀ (k : Fin 3) (l : ReaderC.PLit), (litOut k l).length ≤ 2 * (ReaderC.encLit l).length := by
    intro k l
    have := litPush_len k l.neg
    have hb : (l.var.bits).length = (ReaderC.binDigits l.var).length := by
      rw [binDigits_eq, List.length_reverse]
    simp only [litOut, fr, ReaderC.encLit, ReaderC.encNum, List.length_append, List.length_reverse,
      List.length_flatMap, List.length_cons, List.length_nil, List.length_replicate]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have := hl 0 C.l1; have := hl 1 C.l2; have := hl 2 C.l3
  simp only [clOut, encCl, List.length_append]; omega

theorem body_len : ∀ φ : ReaderC.CNF3, (φ.flatMap clOut).length ≤ 2 * (φ.flatMap encCl).length
  | [] => by simp
  | C :: φ => by
    have := clOut_len C; have := body_len φ
    simp only [List.flatMap_cons, List.length_append]; omega

theorem run_valid (φ : ReaderC.CNF3) :
    Rb (.run .hT (Function.update (fun _ => []) 0 (ReaderC.encCNF3 φ)))
      (.done (Function.update (fun _ => []) 3 (ClosureUGT.encFormula (toFrozenC φ))))
      (5 * (ReaderC.encCNF3 φ).length + 5) := by
  set ds := ReaderC.binDigits φ.length with hds
  set L := φ.flatMap encCl with hL
  have hf : (φ.flatMap fun C => ReaderC.encLit C.l1 ++ ReaderC.encLit C.l2 ++ ReaderC.encLit C.l3) =
      φ.flatMap encCl := rfl
  have hw : ReaderC.encCNF3 φ = List.replicate ds.length true ++ false :: (ds ++ L) := by
    simp only [ReaderC.encCNF3, ReaderC.encNum]
    rw [hf, ← hds, ← hL]
    simp
  have e : Function.update (fun _ => ([] : List Bool)) (0 : Fin 4) (ReaderC.encCNF3 φ) =
      ![List.replicate ds.length true ++ false :: (ds ++ L), [], [], []] := by
    rw [hw]; funext k; fin_cases k <;> rfl
  rw [e]
  have h1 := hT_loop (ds ++ L) ds.length []
  rw [List.append_nil] at h1
  have h2 := hD_loop L ds
  have h3 := clauses_run [] φ []
  rw [List.append_nil, ← hL] at h3
  have h4 : Rb (.run (.lit 0) ![[], (φ.flatMap clOut).reverse ++ [], [], []])
      (.run .fl ![[], false :: ((φ.flatMap clOut).reverse ++ []), [], []]) 1 := by cz
  have h5 := flip (false :: ((φ.flatMap clOut).reverse ++ [])) []
  have h6 : Rb (.run .fl ![[], [], [], (false :: ((φ.flatMap clOut).reverse ++ [])).reverse ++ []])
      (.done (Function.update (fun _ => []) 3 (ClosureUGT.encFormula (toFrozenC φ)))) 1 := by
    apply Rb.single
    simp only [step, popS, spec]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, List.head?_nil, Option.some.injEq, Cfg.done.injEq]
    rw [target_eq]
    funext k; fin_cases k <;> simp
  have := ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
  refine this.mono ?_
  have hb := body_len φ
  rw [← hL] at hb
  rw [hw]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_reverse,
    List.length_nil] at hb ⊢
  omega

end InCM

open InCM in
/-- **Reader C's input bridge**: a stack machine from reader C's formula words to OpenAI's, within
`5 |w| + 5` steps on reader C's words. -/
noncomputable def inC : InC where
  comp := computableT ReaderC.encCNF3 (id : List Bool → List Bool)
    (fun φ => ClosureUGT.encFormula (toFrozenC φ)) spec .hT 0 3
    (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) fun φ => by
      obtain ⟨t, ht, h⟩ := run_valid φ
      exact ⟨t, by simpa using ht, by simpa using h⟩
  fin := fun _ => by change Finite Bool; infer_instance

end UGC

#print axioms UGC.inC
