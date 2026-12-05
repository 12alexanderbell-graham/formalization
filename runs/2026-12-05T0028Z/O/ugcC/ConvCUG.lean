import Closure.UGCConvMachine
import Closure.UGAConvConj

/-!
# O155 reader C, Unique Games: the transducer for the 𝔽₂^s readings (run 2026-12-05T0028Z)

`FugcC e` (fixed frozen coordinates `e : Fin q ≃ 𝔽₂^s`): as reader B's `UGB.Fugc` (`runs/2026-12-05T0028Z/O/ugcB/
TransUGC.lean`) with reader C's layout: word 1 (vertices) copied as a count, word 2 (alphabet) skipped, word 3 (the
constraint count, which reader C writes) copied as a count; per constraint source and target as counts, then the fixed
table block `TC c = (range 2^s).flatMap (encNum ∘ idxOf s ∘ (bitsOf s · + c))`, `c = e images[0] - e 0`.
`ubC_FugcC`: `ubC 0 (FugcC e (gameBits g)) = ReaderC.encUG s (toVecC e g)` on translation instances.
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.Foundations.Complexity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UGC

open UGB (tk lits sat bump cv)

/-- Reader C's table block of the translation by `c`. -/
def TC {s : ℕ} (c : Fin s → ZMod 2) : List Bool :=
  (List.range (2 ^ s)).flatMap fun j => ReaderC.encNum (ReaderC.idxOf s (ReaderC.bitsOf s j + c))

inductive UC (q : ℕ) | h0 | h1 | h2 | src | tgt | tab (v i : Fin (q + 1))
  deriving DecidableEq

def UC.toS {q : ℕ} : UC q → Fin 5 ⊕ (Fin (q + 1) × Fin (q + 1))
  | .h0 => .inl 0
  | .h1 => .inl 1
  | .h2 => .inl 2
  | .src => .inl 3
  | .tgt => .inl 4
  | .tab v i => .inr (v, i)

def UC.ofS {q : ℕ} : Fin 5 ⊕ (Fin (q + 1) × Fin (q + 1)) → UC q
  | .inl k => if k.val = 0 then .h0 else if k.val = 1 then .h1 else if k.val = 2 then .h2
      else if k.val = 3 then .src else .tgt
  | .inr p => .tab p.1 p.2

def UC.equiv (q : ℕ) : UC q ≃ Fin 5 ⊕ (Fin (q + 1) × Fin (q + 1)) where
  toFun := UC.toS
  invFun := UC.ofS
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with k | p
    · fin_cases k <;> rfl
    · rfl

instance (q : ℕ) : Fintype (UC q) := Fintype.ofEquiv _ (UC.equiv q).symm

/-- One step of `FugcC e`. -/
def δC {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) : UC q → Bool → UC q × List Bool
  | .h0, true => (.h0, [true, true])
  | .h0, false => (.h1, [true, false])
  | .h1, true => (.h1, [])
  | .h1, false => (.h2, [])
  | .h2, true => (.h2, [true, true])
  | .h2, false => (.src, [true, false])
  | .src, true => (.src, [true, true])
  | .src, false => (.tgt, [true, false])
  | .tgt, true => (.tgt, [true, true])
  | .tgt, false => (.tab 0 0, [true, false])
  | .tab v i, true => (.tab (if i.val = 0 then sat v else v) i, [])
  | .tab v i, false => if q ≤ i.val + 1 then (.src, lits (TC (cv e v))) else (.tab v (bump i), [])

def finC {q : ℕ} : UC q → List Bool := fun _ => []

/-- The 𝔽₂^s transducer of reader C. -/
def FugcC {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (w : List Bool) : List Bool :=
  StackMachines.runT (δC e) finC .h0 w

/-- Output bound. -/
noncomputable def cC (s : ℕ) : ℕ := 2 + ∑ c : Fin s → ZMod 2, (lits (TC c)).length

theorem δC_len {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (x : UC q) (b : Bool) : (δC e x b).2.length ≤ cC s := by
  have hT : ∀ c : Fin s → ZMod 2, (lits (TC c)).length ≤ cC s := fun c => by
    have := Finset.single_le_sum (f := fun c : Fin s → ZMod 2 => (lits (TC c)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    simp only [cC]; omega
  have h2 : 2 ≤ cC s := by simp only [cC]; omega
  cases x <;> cases b <;> simp only [δC] <;> (try split_ifs) <;>
    (try simp only [List.length_cons, List.length_nil]) <;> first | omega | exact hT _

noncomputable def FugcCComp {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (FugcC e) :=
  StackMachines.transducer (δC e) finC .h0 (cC s) (δC_len e) (fun _ => by simp [finC])

theorem FugcCComp_fin {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) : ∀ k, Finite ((FugcCComp e).tm.Γ k) := by
  intro k
  change Finite (StackMachine.Γ _ k)
  infer_instance

/-! ## Runs -/

section Runs

variable {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2))

local notation "R" => StackMachines.runT (δC e) finC

theorem tab_trues0 (w : List Bool) : ∀ (n : ℕ) (v : Fin (q + 1)),
    R (.tab v 0) (List.replicate n true ++ w) = R (.tab ⟨min (v.val + n) q, by omega⟩ 0) w
  | 0, v => by
    rw [show (⟨min (v.val + 0) q, by omega⟩ : Fin (q + 1)) = v from Fin.ext (by simp; omega)]
    simp
  | n + 1, v => by
    rw [List.replicate_succ, List.cons_append]
    simp only [StackMachines.runT, δC, Fin.val_zero, ite_true, List.nil_append]
    rw [tab_trues0 w n (sat v)]
    congr 3
    simp [sat]; omega

theorem tab_truesI (w : List Bool) (v i : Fin (q + 1)) (hi : i.val ≠ 0) : ∀ n : ℕ,
    R (.tab v i) (List.replicate n true ++ w) = R (.tab v i) w
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append]
    simp only [StackMachines.runT, δC, hi, ite_false, List.nil_append]
    exact tab_truesI w v i hi n

theorem tab_rest (w : List Bool) (v : Fin (q + 1)) : ∀ (L : List ℕ) (i : Fin (q + 1)), i.val ≠ 0 →
    i.val + L.length = q → L ≠ [] → R (.tab v i) (encodeWords L ++ w) = lits (TC (cv e v)) ++ R .src w
  | [], _, _, _, h => absurd rfl h
  | [n], i, hi, hl, _ => by
    simp only [List.length_singleton] at hl
    rw [UGB.encodeWords_cons, show encodeWords [] = [] from rfl, List.append_nil, UGB.ew,
      tab_truesI e (false :: w) v i hi]
    simp only [StackMachines.runT, δC]
    rw [if_pos (by omega)]
  | n :: m :: L, i, hi, hl, _ => by
    simp only [List.length_cons] at hl
    rw [UGB.encodeWords_cons, List.append_assoc, UGB.ew, tab_truesI e _ v i hi]
    simp only [StackMachines.runT, δC]
    rw [if_neg (by omega), List.nil_append]
    exact tab_rest w v (m :: L) (bump i) (by simp [bump]; omega) (by simp [bump]; omega) (by simp)

theorem tab_first (w : List Bool) (n₀ : ℕ) (hn : n₀ < q) (L : List ℕ) (hl : L.length + 1 = q) :
    R (.tab 0 0) (encodeWords (n₀ :: L) ++ w) = lits (TC (cv e ⟨n₀, by omega⟩)) ++ R .src w := by
  rw [UGB.encodeWords_cons, List.append_assoc, UGB.ew, tab_trues0 e]
  have hv : (⟨min ((0 : Fin (q + 1)).val + n₀) q, by omega⟩ : Fin (q + 1)) = ⟨n₀, by omega⟩ := by
    ext; simp; omega
  rw [hv]
  simp only [StackMachines.runT, δC]
  by_cases hq : q ≤ (0 : Fin (q + 1)).val + 1
  · rw [if_pos hq]
    have : L = [] := by simp at hq; apply List.eq_nil_of_length_eq_zero; omega
    subst this
    rfl
  · rw [if_neg hq, List.nil_append]
    exact tab_rest e w _ L _ (by simp [bump]; omega) (by simp [bump]; omega)
      (by rintro rfl; simp at hq hl; omega)

/-- The block written for one constraint. -/
def blkC (hq : 0 < q) {n : ℕ} (c : Constraint n q) : List Bool :=
  tk c.source.val ++ tk c.target.val ++ lits (TC (cv e ⟨(c.permutation.images[(⟨0, hq⟩ : Fin q)]).val,
    by have := (c.permutation.images[(⟨0, hq⟩ : Fin q)]).isLt; omega⟩))

theorem run_consC (hq : 0 < q) {n : ℕ} : ∀ cs : List (Constraint n q),
    R .src (encodeWords (cs.flatMap constraintWords)) = cs.flatMap (blkC e hq)
  | [] => by simp [encodeWords, finC]
  | c :: cs => by
    obtain ⟨L, hl, ht⟩ := UGB.tableWords_cons hq c.permutation
    rw [List.flatMap_cons, UGB.encodeWords_append, constraintWords, ht,
      show [c.source.val, c.target.val] ++ (c.permutation.images[(⟨0, hq⟩ : Fin q)]).val :: L =
        c.source.val :: c.target.val :: ((c.permutation.images[(⟨0, hq⟩ : Fin q)]).val :: L) from rfl,
      UGB.encodeWords_cons, UGB.encodeWords_cons, List.append_assoc, List.append_assoc,
      UGA.g_copy (δC e) finC .src .tgt [] rfl rfl, UGA.g_copy (δC e) finC .tgt (.tab 0 0) [] rfl rfl,
      tab_first e _ _ (c.permutation.images[(⟨0, hq⟩ : Fin q)]).isLt L hl, run_consC hq cs]
    simp [blkC, List.append_assoc]

theorem FugcC_game (g : Instance q) (hq : 0 < q) :
    FugcC e (gameBits g) = tk g.vertices ++ (tk g.constraints.length ++ g.constraints.flatMap (blkC e hq)) := by
  unfold FugcC gameBits gameWords
  rw [show [g.vertices, q, g.constraints.length] ++ g.constraints.flatMap constraintWords =
      g.vertices :: q :: g.constraints.length :: g.constraints.flatMap constraintWords from rfl,
    UGB.encodeWords_cons, UGA.g_copy (δC e) finC .h0 .h1 [] rfl rfl,
    UGB.encodeWords_cons, UGA.g_skip (δC e) finC .h1 .h2 rfl rfl,
    UGB.encodeWords_cons, UGA.g_copy (δC e) finC .h2 .src [] rfl rfl, run_consC e hq]
  simp

end Runs

/-! ## Decoding -/

theorem ubC_blkC {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (hq : 0 < q) {n : ℕ} :
    ∀ (cs : List (Constraint n q)) (w : List Bool), ubC 0 (cs.flatMap (blkC e hq) ++ w) =
      cs.flatMap (fun c => ReaderC.encNum c.source.val ++ ReaderC.encNum c.target.val ++
        TC (cv e ⟨(c.permutation.images[(⟨0, hq⟩ : Fin q)]).val,
          by have := (c.permutation.images[(⟨0, hq⟩ : Fin q)]).isLt; omega⟩)) ++ ubC 0 w
  | [], w => by simp
  | c :: cs, w => by
    simp only [List.flatMap_cons, blkC, List.append_assoc]
    rw [ubC_tk, ubC_tk, ubC_lits, ubC_blkC e hq cs w]
    simp only [List.append_assoc]

/-- **Reader C's converter's transducer is right on every translation instance.** -/
theorem ubC_FugcC {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (g : Instance q)
    (ht : Integration.TranslationTarget.IsTranslationInstance e g) :
    ubC 0 (FugcC e (gameBits g)) = ReaderC.encUG s (toVecC e g) := by
  have hq : 0 < q := Fin.pos (e.symm 0)
  rw [FugcC_game e g hq, ← List.append_nil (g.constraints.flatMap (blkC e hq)), ubC_tk, ubC_tk, ubC_blkC,
    ubC_nil]
  simp only [ReaderC.encUG, toVecC, List.append_nil, List.flatMap_map, List.length_map, List.append_assoc]
  congr 2
  apply List.flatMap_congr
  intro c hc
  obtain ⟨sh, hsh⟩ := ht c hc
  congr 2
  rw [UGB.perm_eq_addRight e c.permutation sh hsh, UGB.cv_eq e hq c.permutation sh hsh]
  simp [TC]

end UGC

#print axioms UGC.FugcCComp
#print axioms UGC.FugcCComp_fin
#print axioms UGC.ubC_FugcC
