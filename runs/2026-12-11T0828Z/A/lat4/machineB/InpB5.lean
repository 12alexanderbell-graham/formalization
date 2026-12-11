import Machine4.InpB4

/-!
# Writer IB, part 5: Anthropic's string, lengths, and the whole run of `R` (run 2026-12-11T0828Z)
-/

noncomputable section

namespace Machine4
namespace InpB

open Spec InXd

/-! ## Anthropic's string -/

/-- The rows of reader B's matrix (row `i` is `B i ·`, as reader B writes it). -/
def rowsQ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : List (List ℚ) := List.ofFn fun i => List.ofFn fun j => B i j

/-- The matrix part of reader B's input. -/
def matIn {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : List ReaderLat4B.Sym :=
  (rowsQ B).flatMap (fun r => r.flatMap ReaderLat4B.encRat)

/-- Anthropic's string, as `R` writes it. -/
def outB (n q k m p : ℕ) (a2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) : List Bool :=
  (hdrB n q k m p ++ ratC a2 ++ true :: (rowsOut 0 (rowsQ B) ++ [false])) ++ ratC d0

theorem entsOut_ofFn : ∀ (m : ℕ) (g : Fin m → ℚ) (j0 : ℕ),
    entsOut j0 (List.ofFn g) =
      (List.finRange m).flatMap (fun j => true :: true :: (natC (j0 + j.1).bits ++ ratC (g j)))
  | 0, g, j0 => by simp [entsOut]
  | m + 1, g, j0 => by
    rw [List.ofFn_succ, entsOut, entsOut_ofFn m, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have e : ∀ i : Fin m, j0 + 1 + i.1 = j0 + (i.succ).1 := by intro i; simp; omega
    simp only [Function.comp_def, e, Fin.val_zero, Nat.add_zero]

theorem rowsOut_ofFn : ∀ (m : ℕ) (g : Fin m → List ℚ) (i0 : ℕ),
    rowsOut i0 (List.ofFn g) =
      (List.finRange m).flatMap (fun i => true :: true :: (natC (i0 + i.1).bits ++ entsOut 0 (g i) ++ [false]))
  | 0, g, i0 => by simp [rowsOut]
  | m + 1, g, i0 => by
    rw [List.ofFn_succ, rowsOut, rowsOut_ofFn m, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have e : ∀ i : Fin m, i0 + 1 + i.1 = i0 + (i.succ).1 := by intro i; simp; omega
    simp only [Function.comp_def, e, Fin.val_zero, Nat.add_zero]

theorem matC_eqB {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    matC (fun i j => B j i) = rowsOut 0 (rowsQ B) ++ [false] := by
  rw [rowsQ, rowsOut_ofFn, matC]
  congr 1
  congr 1
  funext i
  rw [entsOut_ofFn]
  simp

theorem bitsOf_eqB (n q k m p : ℕ) (a2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) :
    QL.bitsOf (((n, q, k, m, p, a2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ), (B : QL.RatMatrix n n), d0) =
      outB n q k m p a2 B d0 := by
  have h := bitsOf_eq n q k m p a2 (fun i j => B j i) d0
  have e : (Matrix.of fun i j => (fun i j => B j i) j i : QL.RatMatrix n n) = B := rfl
  rw [e] at h
  rw [h, outSpec, outB, matC_eqB, hdrB]

/-! ## Lengths -/

theorem bEnc_length (w : List ReaderLat4B.Sym) : (bEnc w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have : (cB s).length = 3 := by cases s <;> rfl
    simp only [bEnc, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [this, ih]; ring

theorem entsOut_len : ∀ (es : List ℚ) (j0 : ℕ),
    (entsOut j0 es).length ≤ es.length * (4 * (j0 + es.length) + 3) +
      4 * (es.flatMap ReaderLat4B.encRat).length
  | [], j0 => by simp [entsOut]
  | e :: es, j0 => by
    have ih := entsOut_len es (j0 + 1)
    have h1 := natC_length j0.bits
    have h2 := bits_length_le j0
    have h3 := ratC_le e
    simp only [entsOut, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have key : (es.length + 1) * (4 * (j0 + (es.length + 1)) + 3) =
        es.length * (4 * (j0 + 1 + es.length) + 3) + 4 * j0 + 4 * es.length + 7 := by ring
    rw [key]
    omega

theorem rowsOut_len (n : ℕ) : ∀ (rows : List (List ℚ)) (i0 : ℕ), (∀ r ∈ rows, r.length = n) →
    (rowsOut i0 rows).length ≤ rows.length * (4 * (i0 + rows.length) + 4 + n * (4 * n + 3)) +
      4 * (rows.flatMap (fun r => r.flatMap ReaderLat4B.encRat)).length
  | [], i0, _ => by simp [rowsOut]
  | r :: rows, i0, h => by
    have ih := rowsOut_len n rows (i0 + 1) (fun r' hr => h r' (by simp [hr]))
    have h1 := natC_length i0.bits
    have h2 := bits_length_le i0
    have h3 := entsOut_len r 0
    rw [h r (by simp)] at h3
    simp only [rowsOut, List.flatMap_cons, List.length_append, List.length_cons, Nat.zero_add] at ih h3 ⊢
    have key : (rows.length + 1) * (4 * (i0 + (rows.length + 1)) + 4 + n * (4 * n + 3)) =
        rows.length * (4 * (i0 + 1 + rows.length) + 4 + n * (4 * n + 3)) + 4 * i0 + 4 * rows.length + 8 +
          n * (4 * n + 3) := by ring
    rw [key, List.length_nil] at *
    have : (List.flatMap ReaderLat4B.encRat r).length + (List.flatMap (fun r => List.flatMap ReaderLat4B.encRat r) rows).length
      = (List.flatMap ReaderLat4B.encRat r ++ List.flatMap (fun r => List.flatMap ReaderLat4B.encRat r) rows).length := by
      simp
    omega

theorem flat_ge : ∀ es : List ℚ, 4 * es.length ≤ (es.flatMap ReaderLat4B.encRat).length
  | [] => by simp
  | e :: es => by
    have := flat_ge es
    have := encRat_pos e
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem mat_ge (n : ℕ) : ∀ rows : List (List ℚ), (∀ r ∈ rows, r.length = n) →
    rows.length * (4 * n) ≤ (rows.flatMap (fun r => r.flatMap ReaderLat4B.encRat)).length
  | [], _ => by simp
  | r :: rows, h => by
    have h1 := mat_ge n rows (fun r' hr => h r' (by simp [hr]))
    have h2 := flat_ge r
    rw [h r (by simp)] at h2
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [Nat.add_mul, one_mul]; omega

theorem rowsQ_mem {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : ∀ r ∈ rowsQ B, r.length = n ∧ r ≠ [] := by
  intro r hr
  simp only [rowsQ, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  refine ⟨by simp, ?_⟩
  have : 0 < n := Fin.pos i
  intro h
  have := congrArg List.length h
  simp at this; omega

theorem rowsQ_length {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : (rowsQ B).length = n := by simp [rowsQ]

theorem encGap_eq (n q k m p : ℕ) (a2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) :
    ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B =
      (ReaderLat4B.encNatS n ++ ReaderLat4B.encNatS k ++ ReaderLat4B.encNatS m ++ ReaderLat4B.encNatS p ++
        ReaderLat4B.encNatS q) ++ (ReaderLat4B.encRat a2 ++ (ReaderLat4B.encRat d0 ++ matIn B)) := by
  have hm : (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => ReaderLat4B.encRat (B i j))) =
      (List.ofFn fun i => List.ofFn fun j => B i j).flatMap (fun r => r.flatMap ReaderLat4B.encRat) := by
    rw [List.ofFn_eq_map, List.flatMap_map]
    refine congrArg (fun f => List.flatMap f (List.finRange n)) ?_
    funext i
    rw [List.ofFn_eq_map, List.flatMap_map]
  unfold matIn rowsQ
  rw [← hm]
  simp [ReaderLat4B.encGap]

end InpB
end Machine4
