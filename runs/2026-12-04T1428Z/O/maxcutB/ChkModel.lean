import Closure.MaxCutBIface

/-!
# The cut checker: the function and its meaning on the frozen encodings (O155 reader B, bridge (ii))

Input `enc s ++ [false, false] ++ G.bits`, `G.bits = nameBits n ++ nameBits Q ++ table`. `CutModel.F a b`:
split the pair code (`spP`), skip the frame of `n` (`skN`), read the frame of `Q` (`rdQ`, LSB first), count `b`
per ordered pair `(i, j)` (row `i` of the table, `j` ranging over `s`) with a `1` in the table and `s i ≠ s j`
(`allCnt`; a missing table bit reads as `0`), then `cmp a Q T` decides `2a·Q ≤ T` by halving `T` once per bit of
`Q` (`cmp_eq`). On the frozen encoding of a graph this is `a·Q ≤ b·cutSize S` (`F_spec`).
-/

open OAI OAI.OptimalMaxCut OAI.MaxCutGames.BinaryEncoding

namespace CutModel

variable (a b : ℕ)

def spP : List Bool → Option (List Bool × List Bool)
  | true :: x :: r => (spP r).map fun p => (x :: p.1, p.2)
  | false :: _ :: r => some ([], r)
  | _ => none

def skN : List Bool → Option (List Bool)
  | true :: _ :: r => skN r
  | false :: r => some r
  | _ => none

def rdQ : List Bool → Option (List Bool × List Bool)
  | true :: x :: r => (rdQ r).map fun p => (x :: p.1, p.2)
  | false :: r => some ([], r)
  | _ => none

/-- One row: `b` for each `sj` with a `1` in the table and `sj ≠ si`; returns the rest of the table. -/
def rowCnt (si : Bool) : List Bool → List Bool → ℕ × List Bool
  | [], y => (0, y)
  | sj :: cs, y => ((if (y.head?.getD false && (si != sj)) then b else 0) + (rowCnt si cs y.tail).1,
      (rowCnt si cs y.tail).2)

def allCnt (cs : List Bool) : List Bool → List Bool → ℕ
  | [], _ => 0
  | si :: rs, y => (rowCnt b si cs y).1 + allCnt cs rs (rowCnt b si cs y).2

/-- `2a · (value of L, LSB first) ≤ T`, by halving. -/
def cmp : List Bool → ℕ → Bool
  | [], _ => true
  | d :: L, T => if d then (if T < 2 * a then false else cmp L ((T - 2 * a) / 2)) else cmp L (T / 2)

/-- **The checker.** -/
def F (u : List Bool) : Bool :=
  match spP u with
  | none => false
  | some (s, r) =>
    match skN r with
    | none => false
    | some r' =>
      match rdQ r' with
      | none => false
      | some (q, y) => cmp a q (allCnt b s s y)

/-! ## Semantics -/

theorem spP_enc (x w : List Bool) : spP (TM2Keep.enc x ++ [false, false] ++ w) = some (x, w) := by
  induction x with
  | nil => simp [TM2Keep.enc, spP]
  | cons c x ih =>
    simp only [TM2Keep.enc, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at ih ⊢
    simp [spP, ih]

theorem skN_frame (l r : List Bool) : skN (frame l ++ r) = some r := by
  induction l with
  | nil => simp [frame, skN]
  | cons c l ih => simp [frame, skN, ih]

theorem rdQ_frame (l r : List Bool) : rdQ (frame l ++ r) = some (l, r) := by
  induction l with
  | nil => simp [frame, rdQ]
  | cons c l ih => simp [frame, rdQ, ih]

theorem bitsValue_bits (n : ℕ) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsValue]
  | bit c n h ih => rw [Nat.bits_append_bit _ _ h]; simp [bitsValue, ih]

theorem cmp_eq : ∀ (L : List Bool) (T : ℕ), cmp a L T = decide (2 * a * bitsValue L ≤ T)
  | [], T => by simp [cmp, bitsValue]
  | d :: L, T => by
    rw [cmp, bitsValue, Nat.bit_val]
    cases d
    · simp only [Bool.false_eq_true, ite_false, cmp_eq L, Bool.toNat_false, add_zero]
      apply decide_eq_decide.2
      constructor
      · intro h; have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).1 h; nlinarith
      · intro h; apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2; nlinarith
    · simp only [ite_true, cmp_eq L, Bool.toNat_true]
      by_cases hT : T < 2 * a
      · simp only [hT, ite_true]; symm; simp only [decide_eq_false_iff_not, not_le]; nlinarith
      · simp only [hT, ite_false]
        apply decide_eq_decide.2
        constructor
        · have e : 2 * a * (2 * bitsValue L + 1) = 2 * (2 * a * bitsValue L) + 2 * a := by ring
          intro h; have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).1 h; omega
        · intro h; apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
          have : 2 * a * (2 * bitsValue L + 1) = 2 * (2 * a * bitsValue L) + 2 * a := by ring
          omega

theorem rowCnt_append (si : Bool) : ∀ (cs l r : List Bool), l.length = cs.length →
    rowCnt b si cs (l ++ r) =
      (b * ((cs.zip l).filter fun p => p.2 && (si != p.1)).length, r)
  | [], l, r, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; simp [rowCnt]
  | sj :: cs, [], r, h => by simp at h
  | sj :: cs, x :: l, r, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [rowCnt, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons,
      rowCnt_append si cs l r h, List.zip_cons_cons, List.filter_cons]
    by_cases hx : (x && (si != sj)) = true
    · simp only [hx, ite_true, List.length_cons]; ring_nf
    · simp only [hx, Bool.false_eq_true, ite_false]; simp

theorem rowCnt_len (si : Bool) : ∀ (cs y : List Bool), (rowCnt b si cs y).2.length ≤ y.length
  | [], y => by simp [rowCnt]
  | sj :: cs, y => by
    simp only [rowCnt]
    have := rowCnt_len si cs y.tail
    simp only [List.length_tail] at this; omega

theorem filter_len_sum {α : Type} (q : α → Bool) : ∀ l : List α,
    (l.filter q).length = (l.map fun v => if q v = true then 1 else 0).sum
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← filter_len_sum q l]
    by_cases h : q x = true <;> simp [h] <;> omega

/-- Ordered count of a row of the frozen table. -/
theorem row_count (G : Graph) (S : Fin G.vertices → Bool) (i : Fin G.vertices) (r : List Bool) :
    rowCnt b (S i) (List.ofFn S) ((List.finRange G.vertices).map (fun v => G.adj i v) ++ r) =
      (b * ∑ v : Fin G.vertices, if G.adj i v = true ∧ S i ≠ S v then 1 else 0, r) := by
  rw [rowCnt_append b (S i) _ _ r (by simp)]
  congr 2
  rw [Fin.sum_univ_def, List.ofFn_eq_map, List.zip_map', List.filter_map, List.length_map,
    filter_len_sum]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply]
  by_cases h1 : G.adj i v = true <;> by_cases h2 : S i = S v <;> simp [h1, h2]

theorem all_count (G : Graph) (S : Fin G.vertices → Bool) (r : List Bool) : ∀ l : List (Fin G.vertices),
    allCnt b (List.ofFn S) (l.map S)
      (l.flatMap (fun u => (List.finRange G.vertices).map (fun v => G.adj u v)) ++ r) =
      b * (l.map fun i => ∑ v : Fin G.vertices, if G.adj i v = true ∧ S i ≠ S v then 1 else 0).sum
  | [] => by simp [allCnt]
  | i :: l => by
    rw [List.map_cons, List.flatMap_cons, List.append_assoc, allCnt, row_count, all_count G S r l]
    simp [List.sum_cons]; ring

theorem ordered_eq (G : Graph) (S : Fin G.vertices → Bool) :
    (∑ u : Fin G.vertices, ∑ v : Fin G.vertices, if G.adj u v = true ∧ S u ≠ S v then 1 else 0) =
      2 * G.cutSize S := by
  unfold Graph.cutSize
  have h1 : ∀ u v : Fin G.vertices, (if G.adj u v = true ∧ S u ≠ S v then 1 else 0) =
      (if u < v ∧ G.adj u v = true ∧ S u ≠ S v then 1 else 0) +
        (if v < u ∧ G.adj v u = true ∧ S v ≠ S u then (1 : ℕ) else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp
    · simp [h, not_lt.2 h.le, G.symmetric u v, ne_comm]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if v < u ∧ G.adj v u = true ∧ S v ≠ S u then (1 : ℕ) else 0)]
  ring

/-- **The checker on the frozen encodings.** -/
theorem F_spec (G : ScaledGraph) (S : Fin G.graph.vertices → Bool) :
    F a b (TM2Keep.enc (List.ofFn S) ++ [false, false] ++ G.bits) =
      decide (a * G.scale ≤ b * G.graph.cutSize S) := by
  have hb : G.bits = frame G.graph.vertices.bits ++ (frame G.scale.bits ++
      (List.finRange G.graph.vertices).flatMap (fun u =>
        (List.finRange G.graph.vertices).map (fun v => G.graph.adj u v))) := by
    simp [ScaledGraph.bits, nameBits]
  have hc := all_count b G.graph S [] (List.finRange G.graph.vertices)
  rw [List.append_nil, ← List.ofFn_eq_map, ← Fin.sum_univ_def, ordered_eq] at hc
  rw [F, spP_enc, hb]
  simp only [skN_frame, rdQ_frame]
  rw [hc, cmp_eq, bitsValue_bits]
  apply decide_eq_decide.2
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end CutModel

#print axioms CutModel.F_spec
