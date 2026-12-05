import Closure.VCCMachine
import Closure.StackMachines3
import Closure.TM2Compose
import Closure.TM2Transducer

/-!
# Reader C's list code to reader A's list code, as a polynomial-time machine (general tool; run 2026-12-05T0228Z)

`ReaderC.encList l = encNum |l| ++ l.flatMap encNum` (`encNum v = 1^k 0 d₁…d_k`, big-endian) becomes
`ReaderA.encList ReaderA.encNat l` (flagged items, each `encNat` least significant first, list end `false`), so the
general indicator machine `IndM.indComp` (runs/2026-12-05T0228Z/O/vcHA/Ind.lean) reads reader C's algorithm output.

Three general machines composed: a one-counter transducer `δ1` (skips the length, turns every item into its digit
block `PE (MSB first) ++ [true, true]`), `StackMachines.blockReverse` (reverses every block: least significant first),
a finite-state transducer `δ2` (blocks to reader A's flagged code).
-/

open StackMachines

namespace VCHC

inductive Q1 | hu | hd | u | d
  deriving DecidableEq

instance : Fintype Q1 where
  elems := {.hu, .hd, .u, .d}
  complete := by intro x; cases x <;> simp

/-- The one-counter transducer: `z` = counter zero. -/
def δ1 : Q1 → Bool → Bool → Q1 × List Bool × Op
  | .hu, true, _ => (.hu, [], .inc)
  | .hu, false, z => if z then (.u, [], .keep) else (.hd, [], .dec)
  | .hd, _, z => if z then (.u, [], .keep) else (.hd, [], .dec)
  | .u, true, _ => (.u, [], .inc)
  | .u, false, z => if z then (.u, [true, true], .keep) else (.d, [], .dec)
  | .d, b, z => if z then (.u, [false, b, true, true], .keep) else (.d, [false, b], .dec)

def fin1 : Q1 → List Bool := fun _ => []

theorem r_u : ∀ (k n : ℕ) (w : List Bool),
    runC δ1 fin1 .u n (List.replicate k true ++ w) = runC δ1 fin1 .u (n + k) w
  | 0, n, w => by simp
  | k + 1, n, w => by
    rw [List.replicate_succ, List.cons_append]
    simp only [runC, δ1, List.nil_append, Op.apply]
    rw [r_u k (n + 1) w]; congr 1; omega

theorem r_hu : ∀ (k n : ℕ) (w : List Bool),
    runC δ1 fin1 .hu n (List.replicate k true ++ w) = runC δ1 fin1 .hu (n + k) w
  | 0, n, w => by simp
  | k + 1, n, w => by
    rw [List.replicate_succ, List.cons_append]
    simp only [runC, δ1, List.nil_append, Op.apply]
    rw [r_hu k (n + 1) w]; congr 1; omega

theorem r_d : ∀ (ds : List Bool) (b : Bool) (w : List Bool),
    runC δ1 fin1 .d ds.length (ds ++ b :: w) = PE (ds ++ [b]) ++ [true, true] ++ runC δ1 fin1 .u 0 w
  | [], b, w => by simp [runC, δ1, PE, Op.apply]
  | x :: ds, b, w => by
    have := r_d ds b w
    simp only [List.length_cons, List.cons_append, runC, δ1, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, beq_iff_eq, if_false, Op.apply, Nat.add_sub_cancel] at this ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, this, PE, List.flatMap_cons, List.cons_append,
      List.nil_append, List.append_assoc]

theorem r_hd : ∀ (ds : List Bool) (b : Bool) (w : List Bool),
    runC δ1 fin1 .hd ds.length (ds ++ b :: w) = runC δ1 fin1 .u 0 w
  | [], b, w => by simp [runC, δ1, Op.apply]
  | x :: ds, b, w => by
    have := r_hd ds b w
    simp only [List.length_cons, List.cons_append, runC, δ1, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, beq_iff_eq, if_false, Op.apply, Nat.add_sub_cancel] at this ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, this, List.nil_append]

theorem r_item (l w : List Bool) :
    runC δ1 fin1 .u 0 (VCC.tr l ++ w) = PE l.reverse ++ [true, true] ++ runC δ1 fin1 .u 0 w := by
  unfold VCC.tr
  rw [List.append_assoc, r_u, Nat.zero_add]
  rcases List.eq_nil_or_concat l.reverse with h | ⟨ds, b, h⟩
  · have hl : l = [] := List.reverse_eq_nil_iff.1 h
    subst hl
    simp [runC, δ1, PE, Op.apply]
  · rw [List.concat_eq_append] at h
    have hlen : l.length = ds.length + 1 := by
      rw [← List.length_reverse, h]; simp
    rw [h, hlen]
    simp only [List.cons_append, List.append_assoc, List.singleton_append, runC, δ1, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, beq_iff_eq, Op.apply, Nat.add_sub_cancel, Bool.false_eq_true, ↓reduceIte,
      List.nil_append]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r_d ds b w

theorem r_head (l w : List Bool) : runC δ1 fin1 .hu 0 (VCC.tr l ++ w) = runC δ1 fin1 .u 0 w := by
  unfold VCC.tr
  rw [List.append_assoc, r_hu, Nat.zero_add]
  rcases List.eq_nil_or_concat l.reverse with h | ⟨ds, b, h⟩
  · have hl : l = [] := List.reverse_eq_nil_iff.1 h
    subst hl
    simp [runC, δ1, Op.apply]
  · rw [List.concat_eq_append] at h
    have hlen : l.length = ds.length + 1 := by
      rw [← List.length_reverse, h]; simp
    rw [h, hlen]
    simp only [List.cons_append, List.append_assoc, List.singleton_append, runC, δ1, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, beq_iff_eq, Op.apply, Nat.add_sub_cancel, Bool.false_eq_true, ↓reduceIte,
      List.nil_append]
    simpa only [List.append_assoc] using r_hd ds b w

theorem r_items : ∀ l : List ℕ,
    runC δ1 fin1 .u 0 (l.flatMap fun v => VCC.tr v.bits) =
      l.flatMap fun v => PE v.bits.reverse ++ [true, true]
  | [] => by simp [runC, fin1]
  | v :: l => by
    simp only [List.flatMap_cons]
    rw [r_item, r_items l]

theorem T1_spec (l : List ℕ) :
    runC δ1 fin1 .hu 0 (ReaderC.encList l) = l.flatMap fun v => PE v.bits.reverse ++ [true, true] := by
  have e : ReaderC.encList l = VCC.tr l.length.bits ++ l.flatMap fun v => VCC.tr v.bits := by
    have hf : ReaderC.encNum = fun v => VCC.tr v.bits := funext VCC.encNum_eq
    simp only [ReaderC.encList, hf]
  rw [e, r_head, r_items]

/-! ## Block reversal -/

theorem br_PE : ∀ (x acc w : List Bool), brAux acc (PE x ++ w) = brAux (x.reverse ++ acc) w
  | [], acc, w => by simp [PE]
  | b :: x, acc, w => by
    simp only [PE, List.flatMap_cons, List.cons_append, List.nil_append, brAux]
    have := br_PE x (b :: acc) w
    simp only [PE] at this
    rw [this]; simp

theorem br_items : ∀ l : List ℕ,
    brF (l.flatMap fun v => PE v.bits.reverse ++ [true, true]) = l.flatMap fun v => PE v.bits ++ [true, true]
  | [] => by simp [brF, brAux, PE]
  | v :: l => by
    have := br_items l
    simp only [brF] at this ⊢
    simp only [List.flatMap_cons, List.append_assoc]
    rw [br_PE, List.append_nil, List.reverse_reverse]
    simp only [List.cons_append, List.nil_append, brAux, this]
    simp

/-! ## Blocks to reader A's code -/

inductive Q2 | s | d | i | e
  deriving DecidableEq

instance : Fintype Q2 where
  elems := {.s, .d, .i, .e}
  complete := by intro x; cases x <;> simp

def δ2 : Q2 → Bool → Q2 × List Bool
  | .s, false => (.d, [true, true])
  | .s, true => (.e, [true, false])
  | .d, b => (.i, [b])
  | .i, false => (.d, [true])
  | .i, true => (.e, [false])
  | .e, _ => (.s, [])

def fin2 : Q2 → List Bool := fun _ => [false]

theorem t_i : ∀ (x w : List Bool),
    runT δ2 fin2 .i (PE x ++ [true, true] ++ w) = (x.flatMap fun b => [true, b]) ++ [false] ++ runT δ2 fin2 .s w
  | [], w => by simp [PE, runT, δ2]
  | b :: x, w => by
    have := t_i x w
    simp only [PE, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
    simp only [runT, δ2, List.cons_append, List.nil_append, this]

theorem t_item (x w : List Bool) :
    runT δ2 fin2 .s (PE x ++ [true, true] ++ w) =
      true :: ((x.flatMap fun b => [true, b]) ++ [false]) ++ runT δ2 fin2 .s w := by
  cases x with
  | nil => simp [PE, runT, δ2]
  | cons b x =>
    have := t_i x w
    simp only [PE, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
    simp only [runT, δ2, List.cons_append, List.nil_append, this]

theorem T2_spec : ∀ l : List ℕ,
    runT δ2 fin2 .s (l.flatMap fun v => PE v.bits ++ [true, true]) = ReaderA.encList ReaderA.encNat l
  | [] => by simp [runT, fin2, ReaderA.encList]
  | v :: l => by
    have := T2_spec l
    simp only [List.flatMap_cons]
    rw [t_item, this]
    simp [ReaderA.encList, ReaderA.encNat]

/-! ## The machine -/

/-- The word function. -/
def F (w : List Bool) : List Bool := runT δ2 fin2 .s (brF (runC δ1 fin1 .hu 0 w))

theorem F_spec (l : List ℕ) : F (ReaderC.encList l) = ReaderA.encList ReaderA.encNat l := by
  rw [F, T1_spec, br_items, T2_spec]

noncomputable def c1 := counterTransducer δ1 fin1 .hu 4
  (by intro q b z; cases q <;> cases b <;> cases z <;> simp [δ1])
  (by intro q; simp [fin1])

noncomputable def c3 := StackMachines.transducer δ2 fin2 .s 2
  (by intro q b; cases q <;> cases b <;> simp [δ2])
  (by intro q; simp [fin2])

noncomputable def comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F :=
  TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly c1 blockReverse) c3

theorem comp_fin : ∀ k, Finite (comp.tm.Γ k) := by
  intro k
  rcases k with (k | k | k) | k | k <;> (change Finite Bool; infer_instance)

/-- **Reader C's list code to reader A's, typed.** -/
noncomputable def convList :
    Turing.TM2ComputableInPolyTime ReaderC.encList (ReaderA.encList ReaderA.encNat) (id : List ℕ → List ℕ) :=
  TM2Transducer.ofWord comp F_spec

theorem convList_fin : ∀ k, Finite (convList.tm.Γ k) := comp_fin

end VCHC

#print axioms VCHC.convList
#print axioms VCHC.convList_fin
