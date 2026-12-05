import Closure.UGAConvConj

/-!
# O155 reader A, Unique Games: the transducer for the 𝔽₂^s reading (run 2026-12-05T0028Z)

`FugcA e` (fixed frozen coordinates `e : Fin q ≃ 𝔽₂^s`): as reader B's `UGB.Fugc` (`runs/2026-12-05T0028Z/O/ugcB/
TransUGC.lean`) with reader A's layout: the constant `lits (encNat s)` first, the list flag before each constraint,
and the table block `TA c = (enum s).flatMap (true :: enc (· + c)) ++ [false]` (reader A's `encList` of the translated
table), `c = e images[0] - e 0`; the list's closing `false` at the end of the input.
`ubA_FugcA`: `ubA 0 (FugcA e (gameBits g)) = ReaderA.encUGF2 s (ClosureUGT.transA e g)` on translation instances.
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.Foundations.Complexity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UGA

open UGB (tk lits sat bump cv)

/-- Reader A's table block of the translation by `c`. -/
def TA {s : ℕ} (c : ReaderA.F2Vec s) : List Bool :=
  (ReaderA.F2Vec.enum s).flatMap (fun x => true :: ReaderA.F2Vec.enc (x + c)) ++ [false]

inductive UA (q : ℕ) | st | h0 | h1 | h2 | srcS | src | tgt | tab (v i : Fin (q + 1))
  deriving DecidableEq

def UA.toS {q : ℕ} : UA q → Fin 7 ⊕ (Fin (q + 1) × Fin (q + 1))
  | .st => .inl 0
  | .h0 => .inl 1
  | .h1 => .inl 2
  | .h2 => .inl 3
  | .srcS => .inl 4
  | .src => .inl 5
  | .tgt => .inl 6
  | .tab v i => .inr (v, i)

def UA.ofS {q : ℕ} : Fin 7 ⊕ (Fin (q + 1) × Fin (q + 1)) → UA q
  | .inl k => if k.val = 0 then .st else if k.val = 1 then .h0 else if k.val = 2 then .h1
      else if k.val = 3 then .h2 else if k.val = 4 then .srcS else if k.val = 5 then .src else .tgt
  | .inr p => .tab p.1 p.2

def UA.equiv (q : ℕ) : UA q ≃ Fin 7 ⊕ (Fin (q + 1) × Fin (q + 1)) where
  toFun := UA.toS
  invFun := UA.ofS
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with k | p
    · fin_cases k <;> rfl
    · rfl

instance (q : ℕ) : Fintype (UA q) := Fintype.ofEquiv _ (UA.equiv q).symm

/-- The constant first word: the dimension. -/
def KS (s : ℕ) : List Bool := lits (ReaderA.encNat s)

/-- One step of `FugcA e`. -/
def δU {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) : UA q → Bool → UA q × List Bool
  | .st, true => (.h0, KS s ++ [true, true])
  | .st, false => (.h1, KS s ++ [true, false])
  | .h0, true => (.h0, [true, true])
  | .h0, false => (.h1, [true, false])
  | .h1, true => (.h1, [])
  | .h1, false => (.h2, [])
  | .h2, true => (.h2, [])
  | .h2, false => (.srcS, [])
  | .srcS, true => (.src, lits [true] ++ [true, true])
  | .srcS, false => (.tgt, lits [true] ++ [true, false])
  | .src, true => (.src, [true, true])
  | .src, false => (.tgt, [true, false])
  | .tgt, true => (.tgt, [true, true])
  | .tgt, false => (.tab 0 0, [true, false])
  | .tab v i, true => (.tab (if i.val = 0 then sat v else v) i, [])
  | .tab v i, false => if q ≤ i.val + 1 then (.srcS, lits (TA (cv e v))) else (.tab v (bump i), [])

def finU {q : ℕ} : UA q → List Bool
  | .srcS => lits [false]
  | _ => []

/-- The 𝔽₂^s transducer of reader A. -/
def FugcA {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (w : List Bool) : List Bool :=
  StackMachines.runT (δU e) finU .st w

/-- Output bound. -/
noncomputable def cA (s : ℕ) : ℕ := (KS s).length + 4 + ∑ c : ReaderA.F2Vec s, (lits (TA c)).length

theorem δU_len {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (x : UA q) (b : Bool) : (δU e x b).2.length ≤ cA s := by
  have hT : ∀ c : ReaderA.F2Vec s, (lits (TA c)).length ≤ cA s := fun c => by
    have := Finset.single_le_sum (f := fun c : ReaderA.F2Vec s => (lits (TA c)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    simp only [cA]; omega
  have h4 : (KS s).length + 4 ≤ cA s := by simp only [cA]; omega
  cases x <;> cases b <;> simp only [δU] <;> (try split_ifs) <;>
    (try simp only [List.length_cons, List.length_nil, List.length_append, UGB.lits, List.flatMap_cons,
      List.flatMap_nil]) <;> first | omega | exact hT _

noncomputable def FugcAComp {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (FugcA e) :=
  StackMachines.transducer (δU e) finU .st (cA s) (δU_len e) (fun x => by
    have h4 : 2 ≤ cA s := by simp only [cA]; omega
    cases x <;> simp [finU, UGB.lits] <;> omega)

theorem FugcAComp_fin {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) : ∀ k, Finite ((FugcAComp e).tm.Γ k) := by
  intro k
  change Finite (StackMachine.Γ _ k)
  infer_instance

/-! ## Runs -/

section Runs

variable {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s)

local notation "R" => StackMachines.runT (δU e) finU

theorem tab_trues0 (w : List Bool) : ∀ (n : ℕ) (v : Fin (q + 1)),
    R (.tab v 0) (List.replicate n true ++ w) = R (.tab ⟨min (v.val + n) q, by omega⟩ 0) w
  | 0, v => by
    rw [show (⟨min (v.val + 0) q, by omega⟩ : Fin (q + 1)) = v from Fin.ext (by simp; omega)]
    simp
  | n + 1, v => by
    rw [List.replicate_succ, List.cons_append]
    simp only [StackMachines.runT, δU, Fin.val_zero, ite_true, List.nil_append]
    rw [tab_trues0 w n (sat v)]
    congr 3
    simp [sat]; omega

theorem tab_truesI (w : List Bool) (v i : Fin (q + 1)) (hi : i.val ≠ 0) : ∀ n : ℕ,
    R (.tab v i) (List.replicate n true ++ w) = R (.tab v i) w
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append]
    simp only [StackMachines.runT, δU, hi, ite_false, List.nil_append]
    exact tab_truesI w v i hi n

theorem tab_rest (w : List Bool) (v : Fin (q + 1)) : ∀ (L : List ℕ) (i : Fin (q + 1)), i.val ≠ 0 →
    i.val + L.length = q → L ≠ [] → R (.tab v i) (encodeWords L ++ w) = lits (TA (cv e v)) ++ R .srcS w
  | [], _, _, _, h => absurd rfl h
  | [n], i, hi, hl, _ => by
    simp only [List.length_singleton] at hl
    rw [UGB.encodeWords_cons, show encodeWords [] = [] from rfl, List.append_nil, UGB.ew,
      tab_truesI e (false :: w) v i hi]
    simp only [StackMachines.runT, δU]
    rw [if_pos (by omega)]
  | n :: m :: L, i, hi, hl, _ => by
    simp only [List.length_cons] at hl
    rw [UGB.encodeWords_cons, List.append_assoc, UGB.ew, tab_truesI e _ v i hi]
    simp only [StackMachines.runT, δU]
    rw [if_neg (by omega), List.nil_append]
    exact tab_rest w v (m :: L) (bump i) (by simp [bump]; omega) (by simp [bump]; omega) (by simp)

theorem tab_first (w : List Bool) (n₀ : ℕ) (hn : n₀ < q) (L : List ℕ) (hl : L.length + 1 = q) :
    R (.tab 0 0) (encodeWords (n₀ :: L) ++ w) = lits (TA (cv e ⟨n₀, by omega⟩)) ++ R .srcS w := by
  rw [UGB.encodeWords_cons, List.append_assoc, UGB.ew, tab_trues0 e]
  have hv : (⟨min ((0 : Fin (q + 1)).val + n₀) q, by omega⟩ : Fin (q + 1)) = ⟨n₀, by omega⟩ := by
    ext; simp; omega
  rw [hv]
  simp only [StackMachines.runT, δU]
  by_cases hq : q ≤ (0 : Fin (q + 1)).val + 1
  · rw [if_pos hq]
    have : L = [] := by simp at hq; apply List.eq_nil_of_length_eq_zero; omega
    subst this
    rfl
  · rw [if_neg hq, List.nil_append]
    exact tab_rest e w _ L _ (by simp [bump]; omega) (by simp [bump]; omega)
      (by rintro rfl; simp at hq hl; omega)

/-- The block written for one constraint. -/
def blkU (hq : 0 < q) {n : ℕ} (c : Constraint n q) : List Bool :=
  lits [true] ++ tk c.source.val ++ tk c.target.val ++ lits (TA (cv e ⟨(c.permutation.images[(⟨0, hq⟩ : Fin q)]).val,
    by have := (c.permutation.images[(⟨0, hq⟩ : Fin q)]).isLt; omega⟩))

theorem run_consU (hq : 0 < q) {n : ℕ} : ∀ cs : List (Constraint n q),
    R .srcS (encodeWords (cs.flatMap constraintWords)) = cs.flatMap (blkU e hq) ++ lits [false]
  | [] => by simp [encodeWords, finU]
  | c :: cs => by
    obtain ⟨L, hl, ht⟩ := UGB.tableWords_cons hq c.permutation
    rw [List.flatMap_cons, UGB.encodeWords_append, constraintWords, ht,
      show [c.source.val, c.target.val] ++ (c.permutation.images[(⟨0, hq⟩ : Fin q)]).val :: L =
        c.source.val :: c.target.val :: ((c.permutation.images[(⟨0, hq⟩ : Fin q)]).val :: L) from rfl,
      UGB.encodeWords_cons, UGB.encodeWords_cons, List.append_assoc, List.append_assoc,
      g_start (δU e) finU .srcS .src .tgt (lits [true]) [] rfl rfl rfl rfl,
      g_copy (δU e) finU .tgt (.tab 0 0) [] rfl rfl,
      tab_first e _ _ (c.permutation.images[(⟨0, hq⟩ : Fin q)]).isLt L hl, run_consU hq cs]
    simp [blkU, List.append_assoc]

theorem FugcA_game (g : Instance q) (hq : 0 < q) :
    FugcA e (gameBits g) = KS s ++ (tk g.vertices ++ (g.constraints.flatMap (blkU e hq) ++ lits [false])) := by
  unfold FugcA gameBits gameWords
  rw [show [g.vertices, q, g.constraints.length] ++ g.constraints.flatMap constraintWords =
      g.vertices :: q :: g.constraints.length :: g.constraints.flatMap constraintWords from rfl,
    UGB.encodeWords_cons, g_start (δU e) finU .st .h0 .h1 (KS s) [] rfl rfl rfl rfl,
    UGB.encodeWords_cons, g_skip (δU e) finU .h1 .h2 rfl rfl,
    UGB.encodeWords_cons, g_skip (δU e) finU .h2 .srcS rfl rfl, run_consU e hq]
  simp

end Runs

/-! ## Decoding -/

theorem ubA_blkU {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (hq : 0 < q) {n : ℕ} :
    ∀ (cs : List (Constraint n q)) (w : List Bool), ubA 0 (cs.flatMap (blkU e hq) ++ w) =
      cs.flatMap (fun c => true :: (ReaderA.encNat c.source.val ++ ReaderA.encNat c.target.val ++
        TA (cv e ⟨(c.permutation.images[(⟨0, hq⟩ : Fin q)]).val,
          by have := (c.permutation.images[(⟨0, hq⟩ : Fin q)]).isLt; omega⟩))) ++ ubA 0 w
  | [], w => by simp
  | c :: cs, w => by
    simp only [List.flatMap_cons, blkU, List.append_assoc]
    rw [ubA_lits, ubA_tk, ubA_tk, ubA_lits, ubA_blkU e hq cs w]
    simp

theorem perm_eq_addRightA {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (t : PermutationTable q) (c : ReaderA.F2Vec s)
    (h : ∀ l : Fin q, e (t.images[l]) = e l + c) :
    (e.symm.trans (ClosureUGT.tablePerm t)).trans e = Equiv.addRight c :=
  UGB.perm_eq_addRight e t c h

/-- **Reader A's 𝔽₂^s converter's transducer is right on every translation instance.** -/
theorem ubA_FugcA {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (g : Instance q)
    (ht : Integration.TranslationTarget.IsTranslationInstance e g) :
    ubA 0 (FugcA e (gameBits g)) = ReaderA.encUGF2 s (ClosureUGT.transA e g) := by
  have hq : 0 < q := Fin.pos (e.symm 0)
  rw [FugcA_game e g hq, KS, ubA_lits, ubA_tk, ubA_blkU, ubA_lits_nil]
  simp only [ReaderA.encUGF2, ReaderA.UGInst.enc, ReaderA.encList, ClosureUGT.transA, List.flatMap_map,
    List.append_nil]
  congr 3
  apply List.flatMap_congr
  intro c hc
  obtain ⟨sh, hsh⟩ := ht c hc
  simp only [List.append_assoc]
  congr 3
  rw [perm_eq_addRightA e c.permutation sh hsh, UGB.cv_eq e hq c.permutation sh hsh]
  simp [TA, ReaderA.encList, List.flatMap_map]

end UGA

#print axioms UGA.FugcAComp
#print axioms UGA.FugcAComp_fin
#print axioms UGA.ubA_FugcA
