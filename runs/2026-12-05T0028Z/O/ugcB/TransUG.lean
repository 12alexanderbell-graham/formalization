import Closure.UGBIface

/-!
# O155 reader B, Unique Games: the transducer for the general-alphabet reading (run 2026-12-05T0028Z)

`Fconj`: a four-state transducer from OpenAI's unary `gameBits g` to the pair stream of `ub`: word 1 (the vertex
count) copied as a count (`tk`), words 2 and 3 (alphabet size, constraint count) skipped, every later word copied as
a count. `ub_Fconj`: `ub 0 (Fconj (gameBits g))` is reader B's `encUGWith (finRange (q+1)) (encNat ∘ val)` word of
`toConj g`.
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.Foundations.Complexity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UGB

/-! ## Unary words -/

theorem encodeWords_append : ∀ (a b : List ℕ), encodeWords (a ++ b) = encodeWords a ++ encodeWords b
  | [], b => by simp [encodeWords]
  | n :: a, b => by simp [encodeWords, encodeWords_append a b]

theorem encodeWords_cons (n : ℕ) (ws : List ℕ) : encodeWords (n :: ws) = encodeWord n ++ encodeWords ws := rfl

theorem ub_flatMap_tk : ∀ (ws : List ℕ) (w : List Bool),
    ub 0 (ws.flatMap tk ++ w) = ws.flatMap ReaderB.encNat ++ ub 0 w
  | [], w => by simp
  | n :: ws, w => by
    simp only [List.flatMap_cons, List.append_assoc]
    rw [ub_tk, ub_flatMap_tk ws w]

/-! ## The transducer -/

inductive CQ | w1 | s2 | s3 | cp
  deriving DecidableEq

instance : Fintype CQ := ⟨{.w1, .s2, .s3, .cp}, by intro x; cases x <;> simp⟩

/-- One step of `Fconj`. -/
def δc : CQ → Bool → CQ × List Bool
  | .w1, true => (.w1, [true, true])
  | .w1, false => (.s2, [true, false])
  | .s2, true => (.s2, [])
  | .s2, false => (.s3, [])
  | .s3, true => (.s3, [])
  | .s3, false => (.cp, [])
  | .cp, true => (.cp, [true, true])
  | .cp, false => (.cp, [true, false])

def finc : CQ → List Bool := fun _ => []

/-- The general-alphabet transducer. -/
def Fconj (w : List Bool) : List Bool := StackMachines.runT δc finc .w1 w

theorem δc_len (q : CQ) (b : Bool) : (δc q b).2.length ≤ 2 := by
  cases q <;> cases b <;> simp [δc]

noncomputable def FconjComp :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) Fconj :=
  StackMachines.transducer δc finc .w1 2 δc_len (fun _ => by simp [finc])

theorem FconjComp_fin : ∀ k, Finite (FconjComp.tm.Γ k) := by
  intro k
  change Finite (StackMachine.Γ _ k)
  infer_instance

/-! ## Runs on unary words -/

theorem ew (n : ℕ) (w : List Bool) : encodeWord n ++ w = List.replicate n true ++ false :: w := by
  simp [encodeWord]

theorem run_w1 (n : ℕ) (w : List Bool) :
    StackMachines.runT δc finc .w1 (encodeWord n ++ w) = tk n ++ StackMachines.runT δc finc .s2 w := by
  rw [ew]
  induction n with
  | zero => simp [δc, tk]
  | succ n ih => simp [List.replicate_succ, δc, tk, ih]

theorem run_s2 (n : ℕ) (w : List Bool) :
    StackMachines.runT δc finc .s2 (encodeWord n ++ w) = StackMachines.runT δc finc .s3 w := by
  rw [ew]
  induction n with
  | zero => simp [δc]
  | succ n ih => simp [List.replicate_succ, δc, ih]

theorem run_s3 (n : ℕ) (w : List Bool) :
    StackMachines.runT δc finc .s3 (encodeWord n ++ w) = StackMachines.runT δc finc .cp w := by
  rw [ew]
  induction n with
  | zero => simp [δc]
  | succ n ih => simp [List.replicate_succ, δc, ih]

theorem run_cp1 (n : ℕ) (w : List Bool) :
    StackMachines.runT δc finc .cp (encodeWord n ++ w) = tk n ++ StackMachines.runT δc finc .cp w := by
  rw [ew]
  induction n with
  | zero => simp [δc, tk]
  | succ n ih => simp [List.replicate_succ, δc, tk, ih]

theorem run_cp : ∀ ws : List ℕ,
    StackMachines.runT δc finc .cp (encodeWords ws) = ws.flatMap tk
  | [] => by simp [encodeWords, finc]
  | n :: ws => by
    rw [encodeWords_cons, run_cp1, run_cp ws, List.flatMap_cons]

theorem Fconj_words (a b c : ℕ) (ws : List ℕ) :
    Fconj (encodeWords (a :: b :: c :: ws)) = tk a ++ ws.flatMap tk := by
  unfold Fconj
  rw [encodeWords_cons, run_w1, encodeWords_cons, run_s2, encodeWords_cons, run_s3, run_cp]

/-! ## The general-alphabet word -/

theorem images_words {q : ℕ} (t : PermutationTable q) :
    t.images.toList.map Fin.val = (List.finRange q).map fun x => (ClosureUGT.tablePerm t x).val := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [ClosureUGT.tablePerm]

theorem ub_Fconj {q : ℕ} (g : Instance (q + 1)) :
    ub 0 (Fconj (gameBits g)) =
      ReaderB.encUGWith (List.finRange (q + 1)) (fun x => ReaderB.encNat x.val) (toConj g) := by
  unfold gameBits gameWords
  rw [show [g.vertices, q + 1, g.constraints.length] ++ g.constraints.flatMap constraintWords =
      g.vertices :: (q + 1) :: g.constraints.length :: g.constraints.flatMap constraintWords from rfl,
    Fconj_words]
  have h := ub_tk g.vertices ((g.constraints.flatMap constraintWords).flatMap tk ++ [])
  rw [List.append_nil] at h
  rw [h, show (g.constraints.flatMap constraintWords).flatMap tk =
    (g.constraints.flatMap constraintWords).flatMap tk ++ [] by simp, ub_flatMap_tk, ub_nil]
  simp only [ReaderB.encUGWith, toConj, List.append_nil, List.flatMap_assoc, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro c _
  simp only [constraintWords, tableWords, images_words, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

end UGB

#print axioms UGB.FconjComp
#print axioms UGB.FconjComp_fin
#print axioms UGB.ub_Fconj
