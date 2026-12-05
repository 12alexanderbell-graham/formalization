import Closure.UGBTrans

/-!
# O155 reader B, Unique Games: the transducer for the 𝔽₂^s reading (run 2026-12-05T0028Z)

`Fugc e` (for fixed frozen coordinates `e : Fin q ≃ 𝔽₂^s`): a finite-state transducer from OpenAI's unary
`gameBits g` to the pair stream of `ub`. Word 1 copied as a count, words 2 and 3 skipped; per constraint the source
and target copied as counts, the first table word read as a count saturating at `q`, the other `q - 1` table words
skipped, and at the end of the table the fixed block `lits (T c)` written, `c = e images[0] - e 0`. On a translation
instance `c` is the constraint's shift, so `T c` is reader B's table of the constraint over `vecElems s`
(`perm_eq_addRight`). `ub_Fugc`: `ub 0 (Fugc e (gameBits g)) = encUGVec s (toVecG e g)`.
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.Foundations.Complexity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UGB

/-- Reader B's table block of the translation by `c`, over `vecElems s`. -/
def T {s : ℕ} (c : ReaderB.Vec s) : List Bool := (ReaderB.vecElems s).flatMap fun x => ReaderB.vecEnc (x + c)

inductive UQ (q : ℕ) | h0 | h1 | h2 | src | tgt | tab (v i : Fin (q + 1))
  deriving DecidableEq

def UQ.toS {q : ℕ} : UQ q → Fin 5 ⊕ (Fin (q + 1) × Fin (q + 1))
  | .h0 => .inl 0
  | .h1 => .inl 1
  | .h2 => .inl 2
  | .src => .inl 3
  | .tgt => .inl 4
  | .tab v i => .inr (v, i)

def UQ.ofS {q : ℕ} : Fin 5 ⊕ (Fin (q + 1) × Fin (q + 1)) → UQ q
  | .inl k => if k.val = 0 then .h0 else if k.val = 1 then .h1 else if k.val = 2 then .h2
      else if k.val = 3 then .src else .tgt
  | .inr p => .tab p.1 p.2

def UQ.equiv (q : ℕ) : UQ q ≃ Fin 5 ⊕ (Fin (q + 1) × Fin (q + 1)) where
  toFun := UQ.toS
  invFun := UQ.ofS
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with k | p
    · fin_cases k <;> rfl
    · rfl

instance (q : ℕ) : Fintype (UQ q) := Fintype.ofEquiv _ (UQ.equiv q).symm

/-- Saturated count. -/
def sat {q : ℕ} (v : Fin (q + 1)) : Fin (q + 1) := ⟨min (v.val + 1) q, by omega⟩

/-- Next table index (saturated). -/
def bump {q : ℕ} (i : Fin (q + 1)) : Fin (q + 1) := ⟨min (i.val + 1) q, by omega⟩

/-- The shift read off the first table entry. -/
def cv {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (v : Fin (q + 1)) : ReaderB.Vec s :=
  if h : v.val < q then e ⟨v.val, h⟩ - e ⟨0, by omega⟩ else 0

/-- One step of `Fugc e`. -/
def δu {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) : UQ q → Bool → UQ q × List Bool
  | .h0, true => (.h0, [true, true])
  | .h0, false => (.h1, [true, false])
  | .h1, true => (.h1, [])
  | .h1, false => (.h2, [])
  | .h2, true => (.h2, [])
  | .h2, false => (.src, [])
  | .src, true => (.src, [true, true])
  | .src, false => (.tgt, [true, false])
  | .tgt, true => (.tgt, [true, true])
  | .tgt, false => (.tab 0 0, [true, false])
  | .tab v i, true => (.tab (if i.val = 0 then sat v else v) i, [])
  | .tab v i, false => if q ≤ i.val + 1 then (.src, lits (T (cv e v))) else (.tab v (bump i), [])

def finu {q : ℕ} : UQ q → List Bool := fun _ => []

/-- The 𝔽₂^s transducer. -/
def Fugc {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (w : List Bool) : List Bool :=
  StackMachines.runT (δu e) finu .h0 w

/-- Output bound. -/
noncomputable def cB (s : ℕ) : ℕ := 2 + ∑ c : ReaderB.Vec s, (lits (T c)).length

theorem δu_len {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (x : UQ q) (b : Bool) : (δu e x b).2.length ≤ cB s := by
  have hT : ∀ c : ReaderB.Vec s, (lits (T c)).length ≤ cB s := fun c => by
    have := Finset.single_le_sum (f := fun c : ReaderB.Vec s => (lits (T c)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    simp only [cB]; omega
  have h2 : 2 ≤ cB s := by simp only [cB]; omega
  cases x <;> cases b <;> simp only [δu] <;> (try split_ifs) <;>
    (try simp only [List.length_cons, List.length_nil]) <;> first | omega | exact hT _

noncomputable def FugcComp {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (Fugc e) :=
  StackMachines.transducer (δu e) finu .h0 (cB s) (δu_len e) (fun _ => by simp [finu])

theorem FugcComp_fin {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) : ∀ k, Finite ((FugcComp e).tm.Γ k) := by
  intro k
  change Finite (StackMachine.Γ _ k)
  infer_instance

/-! ## Runs -/

section Runs

variable {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s)

local notation "R" => StackMachines.runT (δu e) finu

theorem run_copy (x y : UQ q) (hx : δu e x true = (x, [true, true])) (hy : δu e x false = (y, [true, false]))
    (n : ℕ) (w : List Bool) : R x (encodeWord n ++ w) = tk n ++ R y w := by
  rw [ew]
  induction n with
  | zero => simp [hy, tk]
  | succ n ih => simp [List.replicate_succ, hx, tk, ih]

theorem run_skip (x y : UQ q) (hx : δu e x true = (x, [])) (hy : δu e x false = (y, []))
    (n : ℕ) (w : List Bool) : R x (encodeWord n ++ w) = R y w := by
  rw [ew]
  induction n with
  | zero => simp [hy]
  | succ n ih => simp [List.replicate_succ, hx, ih]

theorem tab_trues0 (w : List Bool) : ∀ (n : ℕ) (v : Fin (q + 1)),
    R (.tab v 0) (List.replicate n true ++ w) = R (.tab ⟨min (v.val + n) q, by omega⟩ 0) w
  | 0, v => by
    rw [show (⟨min (v.val + 0) q, by omega⟩ : Fin (q + 1)) = v from Fin.ext (by simp; omega)]
    simp
  | n + 1, v => by
    rw [List.replicate_succ, List.cons_append]
    simp only [StackMachines.runT, δu, Fin.val_zero, ite_true, List.nil_append]
    rw [tab_trues0 w n (sat v)]
    congr 3
    simp [sat]; omega

theorem tab_truesI (w : List Bool) (v i : Fin (q + 1)) (hi : i.val ≠ 0) : ∀ n : ℕ,
    R (.tab v i) (List.replicate n true ++ w) = R (.tab v i) w
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append]
    simp only [StackMachines.runT, δu, hi, ite_false, List.nil_append]
    exact tab_truesI w v i hi n

theorem tab_rest (w : List Bool) (v : Fin (q + 1)) : ∀ (L : List ℕ) (i : Fin (q + 1)), i.val ≠ 0 →
    i.val + L.length = q → L ≠ [] → R (.tab v i) (encodeWords L ++ w) = lits (T (cv e v)) ++ R .src w
  | [], _, _, _, h => absurd rfl h
  | [n], i, hi, hl, _ => by
    simp only [List.length_singleton] at hl
    rw [encodeWords_cons, show encodeWords [] = [] from rfl, List.append_nil, ew, tab_truesI e (false :: w) v i hi]
    simp only [StackMachines.runT, δu]
    rw [if_pos (by omega)]
  | n :: m :: L, i, hi, hl, _ => by
    simp only [List.length_cons] at hl
    rw [encodeWords_cons, List.append_assoc, ew, tab_truesI e _ v i hi]
    simp only [StackMachines.runT, δu]
    rw [if_neg (by omega), List.nil_append]
    exact tab_rest w v (m :: L) (bump i) (by simp [bump]; omega) (by simp [bump]; omega) (by simp)

theorem tab_first (w : List Bool) (n₀ : ℕ) (hn : n₀ < q) (L : List ℕ) (hl : L.length + 1 = q) :
    R (.tab 0 0) (encodeWords (n₀ :: L) ++ w) = lits (T (cv e ⟨n₀, by omega⟩)) ++ R .src w := by
  rw [encodeWords_cons, List.append_assoc, ew, tab_trues0 e]
  have hv : (⟨min ((0 : Fin (q + 1)).val + n₀) q, by omega⟩ : Fin (q + 1)) = ⟨n₀, by omega⟩ := by
    ext; simp; omega
  rw [hv]
  simp only [StackMachines.runT, δu]
  by_cases hq : q ≤ (0 : Fin (q + 1)).val + 1
  · rw [if_pos hq]
    have : L = [] := by simp at hq; apply List.eq_nil_of_length_eq_zero; omega
    subst this
    rfl
  · rw [if_neg hq, List.nil_append]
    exact tab_rest e w _ L _ (by simp [bump]; omega) (by simp [bump]; omega)
      (by rintro rfl; simp at hq hl; omega)

theorem tableWords_cons (hq : 0 < q) (t : PermutationTable q) :
    ∃ L : List ℕ, L.length + 1 = q ∧ tableWords t = (t.images[(⟨0, hq⟩ : Fin q)]).val :: L := by
  have hlen : (tableWords t).length = q := by simp [tableWords]
  have hne : tableWords t ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  refine ⟨(tableWords t).tail, by simp; omega, ?_⟩
  conv_lhs => rw [← List.cons_head_tail hne]
  congr 1
  rw [List.head_eq_getElem]
  simp [tableWords]

/-- The block written for one constraint. -/
def blk (hq : 0 < q) {n : ℕ} (c : Constraint n q) : List Bool :=
  tk c.source.val ++ tk c.target.val ++ lits (T (cv e ⟨(c.permutation.images[(⟨0, hq⟩ : Fin q)]).val,
    by have := (c.permutation.images[(⟨0, hq⟩ : Fin q)]).isLt; omega⟩))

theorem run_cons (hq : 0 < q) {n : ℕ} : ∀ cs : List (Constraint n q),
    R .src (encodeWords (cs.flatMap constraintWords)) = cs.flatMap (blk e hq)
  | [] => by simp [encodeWords, finu]
  | c :: cs => by
    obtain ⟨L, hl, ht⟩ := tableWords_cons hq c.permutation
    rw [List.flatMap_cons, encodeWords_append, constraintWords, ht,
      show [c.source.val, c.target.val] ++ (c.permutation.images[(⟨0, hq⟩ : Fin q)]).val :: L =
        c.source.val :: c.target.val :: ((c.permutation.images[(⟨0, hq⟩ : Fin q)]).val :: L) from rfl,
      encodeWords_cons, encodeWords_cons, List.append_assoc, List.append_assoc,
      run_copy e .src .tgt rfl rfl, run_copy e .tgt (.tab 0 0) rfl rfl,
      tab_first e _ _ (c.permutation.images[(⟨0, hq⟩ : Fin q)]).isLt L hl, run_cons hq cs]
    simp [blk, List.append_assoc]

theorem Fugc_game (g : Instance q) (hq : 0 < q) :
    Fugc e (gameBits g) = tk g.vertices ++ g.constraints.flatMap (blk e hq) := by
  unfold Fugc gameBits gameWords
  rw [show [g.vertices, q, g.constraints.length] ++ g.constraints.flatMap constraintWords =
      g.vertices :: q :: g.constraints.length :: g.constraints.flatMap constraintWords from rfl,
    encodeWords_cons, run_copy e .h0 .h1 rfl rfl, encodeWords_cons, run_skip e .h1 .h2 rfl rfl,
    encodeWords_cons, run_skip e .h2 .src rfl rfl, run_cons e hq]

end Runs

/-! ## Translation tables -/

theorem perm_eq_addRight {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (t : PermutationTable q) (c : ReaderB.Vec s)
    (h : ∀ l : Fin q, e (t.images[l]) = e l + c) :
    (e.symm.trans (ClosureUGT.tablePerm t)).trans e = Equiv.addRight c := by
  ext x : 1
  have := h (e.symm x)
  simp only [Equiv.trans_apply, Equiv.coe_addRight]
  simpa [ClosureUGT.tablePerm] using this

theorem cv_eq {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (hq : 0 < q) (t : PermutationTable q) (c : ReaderB.Vec s)
    (h : ∀ l : Fin q, e (t.images[l]) = e l + c) :
    cv e ⟨(t.images[(⟨0, hq⟩ : Fin q)]).val, by have := (t.images[(⟨0, hq⟩ : Fin q)]).isLt; omega⟩ = c := by
  unfold cv
  rw [dif_pos (t.images[(⟨0, hq⟩ : Fin q)]).isLt]
  have := h ⟨0, hq⟩
  simp only [Fin.eta]
  rw [this]
  abel

theorem ub_blk {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (hq : 0 < q) {n : ℕ} :
    ∀ (cs : List (Constraint n q)) (w : List Bool), ub 0 (cs.flatMap (blk e hq) ++ w) =
      cs.flatMap (fun c => ReaderB.encNat c.source.val ++ ReaderB.encNat c.target.val ++
        T (cv e ⟨(c.permutation.images[(⟨0, hq⟩ : Fin q)]).val,
          by have := (c.permutation.images[(⟨0, hq⟩ : Fin q)]).isLt; omega⟩)) ++ ub 0 w
  | [], w => by simp
  | c :: cs, w => by
    simp only [List.flatMap_cons, blk, List.append_assoc]
    rw [ub_tk, ub_tk, ub_lits, ub_blk e hq cs w]
    simp only [List.append_assoc]

/-- **The 𝔽₂^s converter's transducer is right on every translation instance.** -/
theorem ub_Fugc {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (g : Instance q)
    (ht : Integration.TranslationTarget.IsTranslationInstance e g) :
    ub 0 (Fugc e (gameBits g)) = ReaderB.encUGVec s (toVecG e g) := by
  have hq : 0 < q := Fin.pos (e.symm 0)
  rw [Fugc_game e g hq, ← List.append_nil (g.constraints.flatMap (blk e hq)), ub_tk, ub_blk, ub_nil]
  simp only [ReaderB.encUGVec, ReaderB.encUGWith, toVecG, List.append_nil, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro c hc
  obtain ⟨sh, hsh⟩ := ht c hc
  simp only [List.append_assoc]
  congr 2
  rw [perm_eq_addRight e c.permutation sh hsh, cv_eq e hq c.permutation sh hsh]
  simp [T]

end UGB

#print axioms UGB.FugcComp
#print axioms UGB.FugcComp_fin
#print axioms UGB.ub_Fugc
