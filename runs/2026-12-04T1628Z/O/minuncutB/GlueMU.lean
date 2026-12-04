import Closure.MinUncutBIface
import Closure.MinUncut
import Closure.StackMachines
import Closure.TM2Transducer
import Closure.TM2Compose

/-!
# O155 reader B's `reading_minuncut_main` from the frozen Min-UnCut theorem and the output converter

`MinUncutB.closure_B_minuncut_main R out`: from the frozen `MinUncut.Reduction` `R` and an output converter
`out : MUOutB`, reader B's thm:main of Min-UnCut. The reduction at a fixed `K` is the word function
`out.F ∘ bits ∘ R.reduce K ∘ F1`, composed with `TM2Compose.Poly'.compPoly`, where

* `F1` is the formula read off the output of a **total** finite-state transducer `tr K` (`StackMachines.transducer`):
  on **every** word it writes `nameBits K ++ formulaBits ψ` for some frozen formula `ψ` (`tr_total`), and on reader
  B's word `encCNF3 φ` it writes `nameBits K ++ formulaBits (ren φ)` (`tr_valid`). Why total: reader B's `PolyTime`
  asks for a machine that is polynomial on every word, and the frozen machine is only guaranteed on words
  `inputBits (K, ψ)`. So the transducer never writes anything else: each literal's name is written as the frame of
  `bits ++ [true]` (always the `nameBits` of a number, `val_bits`), and a word that ends early is completed with
  dummy literals and the terminator. `ren` renames variable `n` to the number with bits `n.bits ++ [true]`, an
  injective renaming, so satisfiability is unchanged (`ren_sat`).
* the frozen machine `R.machine` at fixed `K` (`frozenAt`: its time `R.time K` at `|formulaBits ψ| ≤ |inputBits|`);
* `out` (the frozen output to reader B's `encGraph ++ encNat`), and `optUncut (toB G) = G.opt` (`optUncut_toB`).

(This replaces, for this closure, the plan `pre K ∘ InB.T` of `IfaceMU.lean`: `InB.T` is only specified on reader
B's words, and its output on other words is not a formula word.)
-/

open Turing OAI OAI.MinUncutGames.BinaryEncoding OAI.MinUncutGames.BinaryFormula OAI.MinUncut

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MinUncutB

/-! ## 1. The optimum of the translated graph -/

theorem uncut_toB (G : Output) (S : Fin G.vertices → Bool) : (toB G).uncut S = G.uncut S := by
  simp only [ReaderB.Graph.uncut, Output.uncut, toB]
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rfl

theorem optUncut_toB (G : Output) : (toB G).optUncut = G.opt := by
  apply le_antisymm
  · obtain ⟨cut, hc⟩ := ClosureMinUncut.exists_cut_opt G
    rw [← hc]
    simp only [ReaderB.Graph.optUncut]
    rw [← uncut_toB]
    exact Finset.inf'_le _ (Finset.mem_univ _)
  · simp only [ReaderB.Graph.optUncut]
    refine Finset.le_inf' _ _ fun S _ => ?_
    rw [show (toB G).uncut S = G.uncut S from uncut_toB G S]
    exact ClosureMinUncut.opt_le_uncut G S

/-! ## 2. Names `bits ++ [true]` -/

/-- The number whose bits are `bs ++ [true]`. -/
def val (bs : List Bool) : ℕ := ClosureMinUncut.bitsValue (bs ++ [true])

theorem val_bits : ∀ bs : List Bool, (val bs).bits = bs ++ [true]
  | [] => by simp [val, ClosureMinUncut.bitsValue]
  | b :: bs => by
    have ih := val_bits bs
    have hne : ClosureMinUncut.bitsValue (bs ++ [true]) ≠ 0 := by
      intro h; simp [val, h] at ih
    simp only [val, List.cons_append, ClosureMinUncut.bitsValue] at ih ⊢
    rw [Nat.bits_append_bit _ _ (fun h => absurd h hne), ih]

theorem frame_append_true : ∀ bs : List Bool,
    frame (bs ++ [true]) = bs.flatMap (fun b => [true, b]) ++ [true, true, false]
  | [] => rfl
  | b :: bs => by simp [frame, frame_append_true bs]

theorem nameBits_val (bs : List Bool) :
    nameBits (val bs) = bs.flatMap (fun b => [true, b]) ++ [true, true, false] := by
  rw [nameBits, val_bits, frame_append_true]

/-! ## 3. The total transducer -/

inductive TQ
  | pre | c | s (k : Fin 3) | n (k : Fin 3) | h (k : Fin 3) (x : Bool)
  deriving DecidableEq, Fintype

/-- After literal `k`: the next literal's sign, or the next clause. -/
def nextS : Fin 3 → TQ
  | 0 => .s 1
  | 1 => .s 2
  | 2 => .c

/-- The dummy literal (variable 1, negative) used to complete a clause on a word that ends early. -/
def dlit : Literal := ⟨1, false⟩

def dums (m : ℕ) : List Bool := (List.replicate m dlit).flatMap literalBits

def δt (K : ℕ) : TQ → Bool → TQ × List Bool
  | .pre, b => (.n 0, nameBits K ++ [true, b])
  | .c, b => (.n 0, [true, b])
  | .s k, b => (.n k, [b])
  | .n k, x => (.h k x, [])
  | .h k x, y => if x = y then (.n k, [true, x]) else (nextS k, [true, true, false])

def fin (K : ℕ) : TQ → List Bool
  | .pre => nameBits K ++ [false]
  | .c => [false]
  | .s k => dums (3 - k.val) ++ [false]
  | .n k => [true, true, false] ++ dums (2 - k.val) ++ [false]
  | .h k _ => [true, true, false] ++ dums (2 - k.val) ++ [false]

abbrev tr (K : ℕ) : List Bool → List Bool := StackMachines.runT (δt K) (fin K) .pre

theorem dums_len (m : ℕ) : (dums m).length = 4 * m := by
  induction m with
  | zero => simp [dums]
  | succ m ih =>
    simp only [dums, List.replicate_succ, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp [dlit, literalBits, nameBits, frame]; ring

theorem δt_len (K : ℕ) (q : TQ) (b : Bool) : (δt K q b).2.length ≤ (nameBits K).length + 20 := by
  cases q <;> simp [δt] <;> try omega
  split_ifs <;> simp

theorem fin_len (K : ℕ) (q : TQ) : (fin K q).length ≤ (nameBits K).length + 20 := by
  cases q <;> simp [fin, dums_len] <;> omega

noncomputable def trComp (K : ℕ) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (tr K) :=
  StackMachines.transducer (δt K) (fin K) .pre _ (δt_len K) (fin_len K)

theorem trComp_finite (K : ℕ) : ∀ k, Finite ((trComp K).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

/-! ## 4. On every word the transducer writes a frozen formula word -/

/-- Words made of `m` literals and then a list of clauses. -/
def Lrem (m : ℕ) (o : List Bool) : Prop :=
  ∃ ls : List Literal, ls.length = m ∧ ∃ cs : List Clause, o = ls.flatMap literalBits ++ clausesBits cs

/-- The rest of literal `k`'s name, then the rest of the clause and the formula. -/
def LN (k : Fin 3) (o : List Bool) : Prop :=
  ∃ (bs r : List Bool), o = bs.flatMap (fun b => [true, b]) ++ [true, true, false] ++ r ∧ Lrem (2 - k.val) r

def Lang : TQ → List Bool → Prop
  | .pre => fun _ => True
  | .c => Lrem 0
  | .s k => Lrem (3 - k.val)
  | .n k => LN k
  | .h k _ => LN k

theorem lit_of (s : Bool) (bs : List Bool) :
    s :: (bs.flatMap (fun b => [true, b]) ++ [true, true, false]) = literalBits ⟨val bs, s⟩ := by
  simp [literalBits, nameBits_val]

theorem lit_val (s : Bool) (bs : List Bool) :
    literalBits ⟨val bs, s⟩ = s :: (bs.flatMap (fun b => [true, b]) ++ [true, true, false]) :=
  (lit_of s bs).symm

theorem lang_next (k : Fin 3) (o : List Bool) (h : Lang (nextS k) o) : Lrem (2 - k.val) o := by
  fin_cases k <;> simpa [nextS, Lang] using h

theorem lang_all (K : ℕ) : ∀ (w : List Bool) (q : TQ), q ≠ .pre →
    Lang q (StackMachines.runT (δt K) (fin K) q w)
  | [], q, hq => by
    cases q with
    | pre => exact absurd rfl hq
    | c => exact ⟨[], rfl, [], by simp [fin, clausesBits]⟩
    | s k => exact ⟨List.replicate (3 - k.val) dlit, by simp, [], by simp [fin, dums, clausesBits]⟩
    | n k => exact ⟨[], dums (2 - k.val) ++ [false], by simp [fin], List.replicate (2 - k.val) dlit, by simp, [], by
        simp [dums, clausesBits]⟩
    | h k x => exact ⟨[], dums (2 - k.val) ++ [false], by simp [fin], List.replicate (2 - k.val) dlit, by simp, [], by
        simp [dums, clausesBits]⟩
  | b :: w, q, hq => by
    cases q with
    | pre => exact absurd rfl hq
    | c =>
      obtain ⟨bs, r, hr, ls, hls, cs, rfl⟩ := lang_all K w (.n 0) (by simp)
      match ls, hls with
      | [l1, l2], _ =>
        refine ⟨[], rfl, #v[⟨val bs, b⟩, l1, l2] :: cs, ?_⟩
        simp only [StackMachines.runT, δt, hr]
        simp [clausesBits, clauseBits, lit_val]
    | s k =>
      obtain ⟨bs, r, hr, ls, hls, cs, rfl⟩ := lang_all K w (.n k) (by simp)
      refine ⟨⟨val bs, b⟩ :: ls, by simp [hls]; omega, cs, ?_⟩
      simp only [StackMachines.runT, δt, hr]
      simp [lit_val]
    | n k =>
      simpa [StackMachines.runT, δt, Lang] using lang_all K w (.h k b) (by simp)
    | h k x =>
      simp only [StackMachines.runT, δt]
      split_ifs with hxb
      · obtain ⟨bs, r, hr, hl⟩ := lang_all K w (.n k) (by simp)
        exact ⟨x :: bs, r, by simp [hr], hl⟩
      · have := lang_next k _ (lang_all K w (nextS k) (by fin_cases k <;> simp [nextS]))
        exact ⟨[], _, by simp, this⟩

theorem tr_pre (K : ℕ) : ∀ w : List Bool,
    tr K w = nameBits K ++ StackMachines.runT (δt K) (fin K) .c w
  | [] => by simp [tr, fin]
  | b :: w => by simp [tr, δt]

/-- **On every word, the transducer writes `nameBits K ++ formulaBits ψ`.** -/
theorem tr_total (K : ℕ) (w : List Bool) : ∃ ψ : Formula, tr K w = inputBits (K, ψ) := by
  obtain ⟨ls, hls, cs, h⟩ := lang_all K w .c (by simp)
  rw [List.length_eq_zero_iff] at hls; subst hls
  exact ⟨⟨cs⟩, by rw [tr_pre, h]; simp [inputBits, formulaBits]⟩

/-! ## 5. On reader B's words: the renamed formula -/

def rl (l : ReaderB.Lit) : Literal := ⟨val l.1.bits, l.2⟩
def rc (c : ReaderB.Clause3) : Clause := #v[rl c.1, rl c.2.1, rl c.2.2]
def ren (φ : ReaderB.CNF3) : Formula := ⟨φ.map rc⟩

theorem num (K : ℕ) (k : Fin 3) (rest : List Bool) : ∀ bs : List Bool,
    StackMachines.runT (δt K) (fin K) (.n k) ((bs.flatMap fun b => [b, b]) ++ [true, false] ++ rest) =
      bs.flatMap (fun b => [true, b]) ++ [true, true, false] ++
        StackMachines.runT (δt K) (fin K) (nextS k) rest
  | [] => by simp [StackMachines.runT, δt]
  | b :: bs => by
    have := num K k rest bs
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    simp [StackMachines.runT, δt, this]

theorem c_cons (K : ℕ) (s : Bool) (w : List Bool) :
    StackMachines.runT (δt K) (fin K) .c (s :: w) = [true, s] ++ StackMachines.runT (δt K) (fin K) (.n 0) w := by
  simp [StackMachines.runT, δt]

theorem s_cons (K : ℕ) (k : Fin 3) (s : Bool) (w : List Bool) :
    StackMachines.runT (δt K) (fin K) (.s k) (s :: w) = [s] ++ StackMachines.runT (δt K) (fin K) (.n k) w := by
  simp [StackMachines.runT, δt]

theorem num' (K : ℕ) (k : Fin 3) (x : ℕ) (rest : List Bool) :
    StackMachines.runT (δt K) (fin K) (.n k) (ReaderB.encNat x ++ rest) =
      nameBits (val x.bits) ++ StackMachines.runT (δt K) (fin K) (nextS k) rest := by
  rw [nameBits_val]
  simpa [ReaderB.encNat, List.append_assoc] using num K k rest x.bits

theorem lit_run (K : ℕ) (k : Fin 3) (l : ReaderB.Lit) (rest : List Bool) :
    StackMachines.runT (δt K) (fin K) (.s k) (ReaderB.encLit l ++ rest) =
      literalBits (rl l) ++ StackMachines.runT (δt K) (fin K) (nextS k) rest := by
  rw [show ReaderB.encLit l ++ rest = l.2 :: (ReaderB.encNat l.1 ++ rest) by simp [ReaderB.encLit],
    s_cons, num']
  simp [rl, literalBits]

theorem clause_run (K : ℕ) (c : ReaderB.Clause3) (rest : List Bool) :
    StackMachines.runT (δt K) (fin K) .c (ReaderB.encClause3 c ++ rest) =
      true :: (clauseBits (rc c) ++ StackMachines.runT (δt K) (fin K) .c rest) := by
  obtain ⟨l0, l1, l2⟩ := c
  rw [show ReaderB.encClause3 (l0, l1, l2) ++ rest =
      l0.2 :: (ReaderB.encNat l0.1 ++ (ReaderB.encLit l1 ++ (ReaderB.encLit l2 ++ rest))) by
    simp [ReaderB.encClause3, ReaderB.encLit]]
  rw [c_cons, num', show nextS 0 = .s 1 from rfl, lit_run, show nextS 1 = .s 2 from rfl, lit_run,
    show nextS 2 = .c from rfl]
  simp [rc, rl, clauseBits, literalBits]

theorem cnf_run (K : ℕ) : ∀ φ : ReaderB.CNF3,
    StackMachines.runT (δt K) (fin K) .c (ReaderB.encCNF3 φ) = formulaBits (ren φ)
  | [] => by simp [StackMachines.runT, fin, ReaderB.encCNF3, ren, formulaBits, clausesBits]
  | c :: φ => by
    have := cnf_run K φ
    simp only [ReaderB.encCNF3, List.flatMap_cons] at this ⊢
    rw [clause_run, this]
    simp [ren, formulaBits, clausesBits]

theorem tr_valid (K : ℕ) (φ : ReaderB.CNF3) : tr K (ReaderB.encCNF3 φ) = inputBits (K, ren φ) := by
  rw [tr_pre, cnf_run]; rfl

/-! ## 6. Renaming keeps satisfiability -/

def m (x : ℕ) : ℕ := val x.bits

theorem m_inj : Function.Injective m := by
  intro x y h
  have := congrArg Nat.bits h
  simp only [m, val_bits, List.append_cancel_right_eq] at this
  rw [← ClosureMinUncut.bitsValue_bits x, ← ClosureMinUncut.bitsValue_bits y, this]

theorem rl_eval (a : ℕ → Bool) (l : ReaderB.Lit) : (rl l).eval a = true ↔ ReaderB.litHolds (a ∘ m) l := by
  obtain ⟨x, s⟩ := l
  simp only [rl, Literal.eval, ReaderB.litHolds, Function.comp, m]
  cases s <;> cases a (val x.bits) <;> simp

theorem rc_eval (a : ℕ → Bool) (c : ReaderB.Clause3) :
    (rc c).eval a = true ↔ ReaderB.clause3Holds (a ∘ m) c := by
  simp only [Clause.eval, rc, ReaderB.clause3Holds, Bool.or_eq_true, ← rl_eval]
  simp [or_assoc]

theorem ren_sat (φ : ReaderB.CNF3) : (ren φ).Satisfiable ↔ ReaderB.Sat φ := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a ∘ m, fun c hc => (rc_eval a c).1 (ha _ (List.mem_map.2 ⟨c, hc, rfl⟩))⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun y => a (Function.invFun m y), fun cl hcl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
    rw [rc_eval]
    have e : ((fun y => a (Function.invFun m y)) ∘ m) = a := by
      funext x; simp [Function.leftInverse_invFun m_inj x]
    rw [e]; exact ha c hc

/-! ## 7. The frozen machine at a fixed `K` -/

noncomputable def frozenAt (R : Reduction) (K : ℕ) :
    TM2ComputableInPolyTime (fun ψ : Formula => inputBits (K, ψ)) Output.bits (R.reduce K) where
  toTM2ComputableAux := R.machine.toTM2ComputableAux
  time := R.time K
  outputsFun ψ := by
    refine TM2Compose.TM2OutputsInTime.mono (R.runtime K ψ) ?_
    apply TM2Compose.eval_mono_nat
    simp [inputBits]

theorem compPoly_fin {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ} (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g)
    (h1 : ∀ k, Finite (hf.tm.Γ k)) (h2 : ∀ k, Finite (hg.tm.Γ k)) :
    ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

/-! ## 8. The closure -/

/-- The frozen formula the transducer writes. -/
noncomputable def F1 (K : ℕ) (w : List Bool) : Formula := Classical.choose (tr_total K w)

theorem F1_spec (K : ℕ) (w : List Bool) : tr K w = inputBits (K, F1 K w) :=
  Classical.choose_spec (tr_total K w)

theorem F1_valid (K : ℕ) (φ : ReaderB.CNF3) : F1 K (ReaderB.encCNF3 φ) = ren φ :=
  ClosureMinUncut.inputBits_injective ((F1_spec K _).symm.trans (tr_valid K φ)) |> congrArg Prod.snd

/-- **Reader B's thm:main of Min-UnCut, from the frozen reduction and the output converter.** -/
theorem closure_B_minuncut_main (R : Reduction) (out : MUOutB) :
    type_of% @ReaderB.reading_minuncut_main := by
  intro K hK
  let h1 : TM2ComputableInPolyTime (id : List Bool → List Bool) (fun ψ : Formula => inputBits (K, ψ)) (F1 K) :=
    TM2Transducer.ofWord (trComp K) (F1_spec K)
  let h3 : TM2ComputableInPolyTime Output.bits (id : List Bool → List Bool) (fun G : Output => out.F G.bits) :=
    TM2Transducer.ofWord out.comp (fun _ => rfl)
  let h12 := TM2Compose.Poly'.compPoly h1 (frozenAt R K)
  refine ⟨_, ⟨TM2Compose.Poly'.compPoly h12 h3,
    compPoly_fin h12 h3 (compPoly_fin h1 (frozenAt R K) (trComp_finite K) R.finiteAlphabet) out.fin⟩,
    fun φ => ?_⟩
  set G := R.reduce K (ren φ)
  refine ⟨toB G, G.threshold, ?_, G.threshold_pos, fun hs => ?_, fun hs => ?_⟩
  · simp only [Function.comp, F1_valid, G]
    exact out.spec _
  · rw [optUncut_toB]; exact R.yes K hK _ ((ren_sat φ).2 hs)
  · rw [optUncut_toB]; exact R.no K hK _ (fun h => hs ((ren_sat φ).1 h))

end MinUncutB

#print axioms MinUncutB.tr_total
#print axioms MinUncutB.tr_valid
#print axioms MinUncutB.ren_sat
#print axioms MinUncutB.optUncut_toB
#print axioms MinUncutB.closure_B_minuncut_main
