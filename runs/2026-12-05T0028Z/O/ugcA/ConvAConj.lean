import Closure.UGAConvMachine
import Closure.UGBTransC

/-!
# O155 reader A, Unique Games: the transducer for the general-alphabet reading (run 2026-12-05T0028Z)

`FconjA q`: a finite-state transducer from OpenAI's unary `gameBits g` (alphabet `q+1`) to the pair stream of `ubA`:
first the constant `lits (encNat (q+1))` (reader A writes the alphabet size first), then the vertex count, words 2
and 3 skipped; per constraint the list flag, source and target as counts, then the `q+1` table entries, each with its
list flag, then the table's closing `false`; the constraint list's closing `false` at the end of the input.
`ubA_FconjA`: `ubA 0 (FconjA q (gameBits g)) = ReaderA.encUGFin (q+1) (toConjA g)`.
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.Foundations.Complexity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UGA

open UGB (tk lits)

/-! ## Generic runs of a transducer on unary words -/

section Gen

variable {Q : Type} (δ : Q → Bool → Q × List Bool) (fn : Q → List Bool)

theorem g_copy (Y Z : Q) (r : List Bool) (hY : δ Y true = (Y, [true, true]))
    (hZ : δ Y false = (Z, [true, false] ++ r)) (n : ℕ) (w : List Bool) :
    StackMachines.runT δ fn Y (encodeWord n ++ w) = tk n ++ r ++ StackMachines.runT δ fn Z w := by
  rw [UGB.ew]
  induction n with
  | zero => simp [hZ, UGB.tk]
  | succ n ih => simp [List.replicate_succ, hY, UGB.tk, ih]

theorem g_start (X Y Z : Q) (p r : List Bool) (hXt : δ X true = (Y, p ++ [true, true]))
    (hXf : δ X false = (Z, p ++ ([true, false] ++ r)))
    (hY : δ Y true = (Y, [true, true])) (hZ : δ Y false = (Z, [true, false] ++ r)) (n : ℕ) (w : List Bool) :
    StackMachines.runT δ fn X (encodeWord n ++ w) = p ++ (tk n ++ r ++ StackMachines.runT δ fn Z w) := by
  cases n with
  | zero => simp [encodeWord, hXf, UGB.tk]
  | succ n =>
    have := g_copy δ fn Y Z r hY hZ n w
    rw [UGB.ew] at this ⊢
    simp [List.replicate_succ, hXt, UGB.tk, this]

theorem g_skip (X Y : Q) (hx : δ X true = (X, [])) (hy : δ X false = (Y, [])) (n : ℕ) (w : List Bool) :
    StackMachines.runT δ fn X (encodeWord n ++ w) = StackMachines.runT δ fn Y w := by
  rw [UGB.ew]
  induction n with
  | zero => simp [hy]
  | succ n ih => simp [List.replicate_succ, hx, ih]

end Gen

/-! ## The transducer -/

inductive CA (q : ℕ) | st | h0 | h1 | h2 | srcS | src | tgt | entS (i : Fin (q + 1)) | ent (i : Fin (q + 1))
  deriving DecidableEq

def CA.toS {q : ℕ} : CA q → Fin 7 ⊕ (Bool × Fin (q + 1))
  | .st => .inl 0
  | .h0 => .inl 1
  | .h1 => .inl 2
  | .h2 => .inl 3
  | .srcS => .inl 4
  | .src => .inl 5
  | .tgt => .inl 6
  | .entS i => .inr (false, i)
  | .ent i => .inr (true, i)

def CA.ofS {q : ℕ} : Fin 7 ⊕ (Bool × Fin (q + 1)) → CA q
  | .inl k => if k.val = 0 then .st else if k.val = 1 then .h0 else if k.val = 2 then .h1
      else if k.val = 3 then .h2 else if k.val = 4 then .srcS else if k.val = 5 then .src else .tgt
  | .inr (false, i) => .entS i
  | .inr (true, i) => .ent i

def CA.equiv (q : ℕ) : CA q ≃ Fin 7 ⊕ (Bool × Fin (q + 1)) where
  toFun := CA.toS
  invFun := CA.ofS
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with k | ⟨b, i⟩
    · fin_cases k <;> rfl
    · cases b <;> rfl

instance (q : ℕ) : Fintype (CA q) := Fintype.ofEquiv _ (CA.equiv q).symm

/-- The constant first word: the alphabet size. -/
def KA (q : ℕ) : List Bool := lits (ReaderA.encNat (q + 1))

/-- One step of `FconjA q`. -/
def δA (q : ℕ) : CA q → Bool → CA q × List Bool
  | .st, true => (.h0, KA q ++ [true, true])
  | .st, false => (.h1, KA q ++ [true, false])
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
  | .tgt, false => (.entS 0, [true, false])
  | .entS i, true => (.ent i, lits [true] ++ [true, true])
  | .entS i, false => if q ≤ i.val then (.srcS, lits [true] ++ ([true, false] ++ lits [false]))
      else (.entS (UGB.bump i), lits [true] ++ [true, false])
  | .ent i, true => (.ent i, [true, true])
  | .ent i, false => if q ≤ i.val then (.srcS, [true, false] ++ lits [false]) else (.entS (UGB.bump i), [true, false])

def finA {q : ℕ} : CA q → List Bool
  | .srcS => lits [false]
  | _ => []

/-- The general-alphabet transducer of reader A. -/
def FconjA (q : ℕ) (w : List Bool) : List Bool := StackMachines.runT (δA q) finA .st w

theorem δA_len (q : ℕ) (x : CA q) (b : Bool) : (δA q x b).2.length ≤ (KA q).length + 6 := by
  cases x <;> cases b <;> simp only [δA] <;> (try split_ifs) <;>
    simp [UGB.lits] <;> omega

noncomputable def FconjAComp (q : ℕ) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (FconjA q) :=
  StackMachines.transducer (δA q) finA .st ((KA q).length + 6) (δA_len q)
    (fun x => by cases x <;> simp [finA, UGB.lits])

theorem FconjAComp_fin (q : ℕ) : ∀ k, Finite ((FconjAComp q).tm.Γ k) := by
  intro k
  change Finite (StackMachine.Γ _ k)
  infer_instance

/-! ## Runs -/

section Runs

variable (q : ℕ)

theorem run_ent (w : List Bool) : ∀ (L : List ℕ) (i : Fin (q + 1)), i.val + L.length = q + 1 → L ≠ [] →
    StackMachines.runT (δA q) finA (.entS i) (encodeWords L ++ w) =
      L.flatMap (fun n => lits [true] ++ tk n) ++ lits [false] ++ StackMachines.runT (δA q) finA .srcS w
  | [], _, _, h => absurd rfl h
  | [n], i, hl, _ => by
    simp only [List.length_singleton] at hl
    have hq : q ≤ i.val := by omega
    rw [UGB.encodeWords_cons, show encodeWords [] = [] from rfl, List.append_nil,
      g_start (δA q) finA (.entS i) (.ent i) .srcS (lits [true]) (lits [false]) rfl
        (by simp [δA, hq]) rfl (by simp [δA, hq])]
    simp [List.append_assoc]
  | n :: m :: L, i, hl, _ => by
    simp only [List.length_cons] at hl
    have hq : ¬ q ≤ i.val := by omega
    rw [UGB.encodeWords_cons, List.append_assoc,
      g_start (δA q) finA (.entS i) (.ent i) (.entS (UGB.bump i)) (lits [true]) [] rfl
        (by simp [δA, hq]) rfl (by simp [δA, hq]),
      run_ent w (m :: L) (UGB.bump i) (by simp [UGB.bump]; omega) (by simp)]
    simp [List.append_assoc]

/-- The block written for one constraint. -/
def blkA {n : ℕ} (c : Constraint n (q + 1)) : List Bool :=
  lits [true] ++ tk c.source.val ++ tk c.target.val ++
    (tableWords c.permutation).flatMap (fun n => lits [true] ++ tk n) ++ lits [false]

theorem run_consA {n : ℕ} : ∀ cs : List (Constraint n (q + 1)),
    StackMachines.runT (δA q) finA .srcS (encodeWords (cs.flatMap constraintWords)) =
      cs.flatMap (blkA q) ++ lits [false]
  | [] => by simp [encodeWords, finA]
  | c :: cs => by
    have hlen : (tableWords c.permutation).length = q + 1 := by simp [tableWords]
    rw [List.flatMap_cons, UGB.encodeWords_append, constraintWords,
      show [c.source.val, c.target.val] ++ tableWords c.permutation =
        c.source.val :: c.target.val :: tableWords c.permutation from rfl,
      UGB.encodeWords_cons, UGB.encodeWords_cons, List.append_assoc, List.append_assoc,
      g_start (δA q) finA .srcS .src .tgt (lits [true]) [] rfl rfl rfl rfl,
      g_copy (δA q) finA .tgt (.entS 0) [] rfl rfl,
      run_ent q _ _ 0 (by simp [hlen]) (by intro h; rw [h] at hlen; simp at hlen), run_consA cs]
    simp [blkA, List.append_assoc]

theorem FconjA_game (g : Instance (q + 1)) :
    FconjA q (gameBits g) = KA q ++ (tk g.vertices ++ (g.constraints.flatMap (blkA q) ++ lits [false])) := by
  unfold FconjA gameBits gameWords
  rw [show [g.vertices, q + 1, g.constraints.length] ++ g.constraints.flatMap constraintWords =
      g.vertices :: (q + 1) :: g.constraints.length :: g.constraints.flatMap constraintWords from rfl,
    UGB.encodeWords_cons, g_start (δA q) finA .st .h0 .h1 (KA q) [] rfl rfl rfl rfl,
    UGB.encodeWords_cons, g_skip (δA q) finA .h1 .h2 rfl rfl,
    UGB.encodeWords_cons, g_skip (δA q) finA .h2 .srcS rfl rfl, run_consA]
  simp

end Runs

/-! ## Decoding -/

theorem ubA_lits_nil (m : ℕ) (x : List Bool) : ubA m (lits x) = x := by
  simpa [ubA_nil] using ubA_lits m x []

theorem ubA_entries : ∀ (L : List ℕ) (w : List Bool),
    ubA 0 (L.flatMap (fun n => lits [true] ++ tk n) ++ w) = L.flatMap (fun n => true :: ReaderA.encNat n) ++ ubA 0 w
  | [], w => by simp
  | n :: L, w => by
    simp only [List.flatMap_cons, List.append_assoc]
    rw [ubA_lits, ubA_tk, ubA_entries L w]
    simp

theorem ubA_blkA (q : ℕ) {n : ℕ} : ∀ (cs : List (Constraint n (q + 1))) (w : List Bool),
    ubA 0 (cs.flatMap (blkA q) ++ w) =
      cs.flatMap (fun c => true :: (ReaderA.encNat c.source.val ++ ReaderA.encNat c.target.val ++
        ((tableWords c.permutation).flatMap (fun n => true :: ReaderA.encNat n) ++ [false]))) ++ ubA 0 w
  | [], w => by simp
  | c :: cs, w => by
    simp only [List.flatMap_cons, blkA, List.append_assoc]
    rw [ubA_lits, ubA_tk, ubA_tk, ubA_entries, ubA_lits, ubA_blkA q cs w]
    simp

/-- **Reader A's general-alphabet converter's transducer is right on every frozen game.** -/
theorem ubA_FconjA {q : ℕ} (g : Instance (q + 1)) :
    ubA 0 (FconjA q (gameBits g)) = ReaderA.encUGFin (q + 1) (toConjA g) := by
  rw [FconjA_game, KA, ubA_lits, ubA_tk, ubA_blkA, ubA_lits_nil]
  simp only [ReaderA.encUGFin, ReaderA.UGInst.enc, ReaderA.encList, toConjA, List.flatMap_map, List.append_nil]
  congr 3
  apply List.flatMap_congr
  intro c _
  simp only [tableWords, UGB.images_words, List.flatMap_map, List.map_map]

end UGA

#print axioms UGA.FconjAComp
#print axioms UGA.FconjAComp_fin
#print axioms UGA.ubA_FconjA
