import Machine4.InputXdE

/-!
# Writer G, part F: the whole run of `R` on reader A's input, and its length (run 2026-12-11T0428Z)
-/

noncomputable section

namespace Machine4
namespace InXd

open ReaderLat4A Spec

/-! ## The matrix -/

/-- Entry `(j, i)` of reader A's basis (row `j`, column `i`), as a code. -/
def Gm {n : ℕ} (B : Fin n → Fin n → ℚ) (j i : ℕ) : List Bool :=
  if h : j < n ∧ i < n then ratC (B ⟨j, h.1⟩ ⟨i, h.2⟩) else []

theorem finRange_flatMap {α : Type} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i => f i.1) = (List.range' 0 n).flatMap f := by
  rw [← List.flatMap_map (fun i : Fin n => i.1) f, ← List.range_eq_range']
  congr 1
  exact List.map_coe_finRange_eq_range

theorem finRange_map {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.finRange n).map (fun i => f i.1) = (List.range' 0 n).map f := by
  rw [← List.range_eq_range', ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem matC_eq {n : ℕ} (B : Fin n → Fin n → ℚ) : matC B = colsOut (Gm B) n 0 n ++ [false] := by
  have hin : ∀ i : Fin n, (List.finRange n).flatMap (fun j => true :: true :: (natC j.1.bits ++ ratC (B j i))) =
      rowsOut (Gm B) n i.1 := by
    intro i
    rw [rowsOut, ← finRange_flatMap]
    congr 1
    funext j
    simp [Gm, j.2, i.2]
  unfold matC colsOut
  simp only [hin]
  rw [← finRange_flatMap n (fun i => true :: true :: (natC i.bits ++ rowsOut (Gm B) n i ++ [false]))]
  simp

theorem rowsC_eq {n : ℕ} (B : Fin n → Fin n → ℚ) : rowsC B = rowsAt (Gm B) n 0 n := by
  have h1 : rowsC B = List.ofFn (fun j => List.ofFn (fun i => ratC (B j i))) := by
    simp [rowsC, rowsQ, List.map_ofFn, Function.comp_def]
  have h2 : ∀ j : Fin n, List.ofFn (fun i => ratC (B j i)) = (List.range' 0 n).map (Gm B j.1) := by
    intro j
    rw [List.ofFn_eq_map, ← finRange_map]
    congr 1
    funext i
    simp [Gm, i.2, j.2]
  rw [h1, rowsAt, List.ofFn_eq_map, ← finRange_map n (fun j => (List.range' 0 n).map (Gm B j))]
  congr 1
  funext j
  exact h2 j

/-! ## Lengths -/

theorem len_le_flatMap {α β : Type} (f : α → List β) : ∀ (l : List α) (a : α), a ∈ l →
    (f a).length ≤ (l.flatMap f).length
  | [], _, h => absurd h (by simp)
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.flatMap_cons, List.length_append]; omega
    · have := len_le_flatMap f l a h
      simp only [List.flatMap_cons, List.length_append]; omega

theorem flatMap_len_le {α β : Type} (f : α → List β) (C : ℕ) : ∀ (l : List α), (∀ a ∈ l, (f a).length ≤ C) →
    (l.flatMap f).length ≤ l.length * C
  | [], _ => by simp
  | b :: l, h => by
    have h1 := h b (by simp)
    have h2 := flatMap_len_le f C l (fun a ha => h a (by simp [ha]))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]; omega

theorem ratC_len (x : ℚ) : (ratC x).length + 1 ≤ 2 * (encRat x).length := by
  have h1 := natC_length x.num.natAbs.bits
  have h2 := natC_length x.den.bits
  have h3 : (bitC (decide (x.num < 0))).length ≤ 3 := by cases decide (x.num < 0) <;> simp [bitC]
  rw [encRat_length, ratC, intC]
  simp only [List.length_cons, List.length_append]
  omega

theorem natC_len (a : ℕ) : (natC a.bits).length + 1 ≤ 2 * (encNat a).length := by
  have h1 := natC_length a.bits
  simp [encNat, selfDelim_length]
  omega

theorem encRat_pos (x : ℚ) : 1 ≤ (encRat x).length := by rw [encRat_length]; omega

theorem len_flat_encRat : ∀ r : List ℚ, r.length ≤ (r.flatMap encRat).length
  | [] => by simp
  | x :: r => by
    have := encRat_pos x
    have := len_flat_encRat r
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem rows_sq (n : ℕ) : ∀ (rows : List (List ℚ)), (∀ r ∈ rows, r.length = n) →
    rows.length * n ≤ (rows.flatMap (fun r => r.flatMap encRat)).length
  | [], _ => by simp
  | r :: rows, h => by
    have h1 := rows_sq n rows (fun r' hr => h r' (by simp [hr]))
    have h2 : r.length ≤ (r.flatMap encRat).length := len_flat_encRat r
    have h3 := h r (by simp)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]; omega

theorem rows_E : ∀ (rows : List (List ℚ)),
    (rows.flatMap (fun r => r.flatMap entQ ++ [Sym.eR])).length ≤
      2 * (rows.flatMap (fun r => r.flatMap encRat)).length + rows.length
  | [] => by simp
  | r :: rows => by
    have h1 := rows_E rows
    have h2 : (r.flatMap entQ).length ≤ 2 * (r.flatMap encRat).length := by
      induction r with
      | nil => simp
      | cons x r ih =>
        have := ratC_len x
        simp only [entQ, List.flatMap_cons, List.length_append, List.length_cons, List.length_map,
          List.length_nil] at ih ⊢; omega
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]; omega

theorem hdrL_len (n q k m p : ℕ) (a2 : ℚ) :
    (hdrL n q k m p a2).length ≤
      2 * (encNat n ++ encNat q ++ encNat k ++ encNat m ++ encNat p ++ encRat a2).length + 1 := by
  have := natC_len n; have := natC_len q; have := natC_len k; have := natC_len m; have := natC_len p
  have := ratC_len a2
  simp only [hdrL, List.length_append, List.length_cons, List.length_nil]
  omega

theorem Gm_len {n : ℕ} (B : Fin n → Fin n → ℚ) (j i : ℕ) : (Gm B j i).length ≤ 2 * (encBasis B).length := by
  unfold Gm
  split_ifs with h
  · have h1 := ratC_len (B ⟨j, h.1⟩ ⟨i, h.2⟩)
    have hr : (List.ofFn fun i' => B ⟨j, h.1⟩ i') ∈ rowsQ B := by
      simp only [rowsQ, List.mem_ofFn]; exact ⟨⟨j, h.1⟩, rfl⟩
    have he : B ⟨j, h.1⟩ ⟨i, h.2⟩ ∈ List.ofFn fun i' => B ⟨j, h.1⟩ i' := by
      simp only [List.mem_ofFn]; exact ⟨⟨i, h.2⟩, rfl⟩
    have h2 := len_le_flatMap encRat _ _ he
    have h3 := len_le_flatMap (fun r => r.flatMap encRat) _ _ hr
    rw [encBasis_eq]
    omega
  · simp

theorem colsOut_len (G : ℕ → ℕ → List Bool) (n M : ℕ) (hG : ∀ j i, (G j i).length ≤ M) :
    (colsOut G n 0 n).length ≤ n * (4 * n + 4 + n * (4 * n + 3 + M)) := by
  have hrow : ∀ i, (rowsOut G n i).length ≤ n * (4 * n + 3 + M) := by
    intro i
    unfold rowsOut
    have := flatMap_len_le (fun j => true :: true :: (natC j.bits ++ G j i)) (4 * n + 3 + M)
      (List.range' 0 n) (by
        intro j hj
        have h1 := natC_length j.bits
        have h2 := bits_length_le j
        have h3 : j < n := by simp [List.mem_range'] at hj; omega
        have h4 := hG j i
        simp; omega)
    simpa using this
  unfold colsOut
  have := flatMap_len_le (fun i' => true :: true :: (natC i'.bits ++ rowsOut G n i' ++ [false]))
    (4 * n + 4 + n * (4 * n + 3 + M)) (List.range' 0 n) (by
      intro i hi
      have h1 := natC_length i.bits
      have h2 := bits_length_le i
      have h3 : i < n := by simp [List.mem_range'] at hi; omega
      have h4 := hrow i
      simp; omega)
  simpa using this

/-! ## The run -/

/-- The clock factor. -/
def cc : ℕ := 256

theorem R_run (n q k m p : ℕ) (a2 : ℚ) (B : Fin n → Fin n → ℚ) (d0 : ℚ) (S : Stk → List Sym)
    (hS : S .inp = bs (thmInput n q k m p a2 B d0))
    (h0 : ∀ k ∈ [Stk.O, .NB, .U, .U2, .V, .X, .Y, .D, .Z, .T, .CI, .CJ, .out], S k = []) :
    ∃ t ≤ cc * (thmInput n q k m p a2 B d0).length ^ 2, ∃ S', R.Runs (.run .st0 S) (.done S') t ∧
      S' .out = bs (outSpec n q k m p a2 B d0) := by
  obtain ⟨t1, ht1, S1, h1, a1, a2', a3, a4⟩ := parse_run n q k m p a2 B d0 S hS (h0 _ (by simp))
    (h0 _ (by simp)) (h0 _ (by simp)) (h0 _ (by simp)) (h0 _ (by simp)) (h0 _ (by simp)) (h0 _ (by simp))
    (h0 _ (by simp))
  obtain ⟨t2, ht2, S2, h2, b1, b2⟩ := cols_run (Gm B) n n 0 S1 (fun h => h) (by rw [a1, rowsC_eq])
    (by rw [a4 .Z (by simp)]; exact h0 _ (by simp)) (by rw [a4 .T (by simp)]; exact h0 _ (by simp))
    (by rw [a4 .CI (by simp)]; simpa using h0 .CI (by simp))
    (by rw [a4 .CJ (by simp)]; exact h0 _ (by simp))
  obtain ⟨S3, h3, c1⟩ := fin_run (hdrL n q k m p a2 ++ (colsOut (Gm B) n 0 n ++ [false])) (ratC d0) S2
    (by rw [b2 .D (by simp)]; exact a3) (by rw [b1, a2']; simp)
    (by rw [b2 .out (by simp), a4 .out (by simp)]; exact h0 _ (by simp))
  refine ⟨_, ?_, S3, h1.trans (h2.trans h3), ?_⟩
  · -- the time bound
    set N := (thmInput n q k m p a2 B d0).length with hN
    set E := (encY (rowsC B)).length with hE
    have hNe : N = (encNat n ++ encNat q ++ encNat k ++ encNat m ++ encNat p ++ encRat a2).length +
        (encBasis B).length + (encRat d0).length := by
      rw [hN, thmInput_eq]; simp; ring
    have hsq : n * n ≤ (encBasis B).length := by
      have := rows_sq n (rowsQ B) (rowsQ_len B)
      rw [rowsQ_length] at this; rw [encBasis_eq]; exact this
    have hEb : E ≤ 2 * (encBasis B).length + n := by
      have := rows_E (rowsQ B)
      rw [rowsQ_length] at this
      rw [hE, encY_rowsC, encBasis_eq]; exact this
    have hH := hdrL_len n q k m p a2
    have hD := ratC_len d0
    have hC := colsOut_len (Gm B) n (2 * (encBasis B).length) (Gm_len B)
    have hbn := bits_length_le n
    have hEY : (encY (rowsAt (Gm B) n 0 n)).length = E := by rw [hE, rowsC_eq]
    rw [hEY] at ht2
    simp only [List.length_append, List.length_cons, List.length_nil] at hC ⊢
    -- abbreviations
    set b := (encBasis B).length
    set H := (encNat n ++ encNat q ++ encNat k ++ encNat m ++ encNat p ++ encRat a2).length
    set r := (encRat d0).length
    set C := (colsOut (Gm B) n 0 n).length
    have hn : n ≤ n * n := Nat.le_mul_self n
    have hNb : b ≤ N := by omega
    have hn1 : n ≤ N := by omega
    have hnn : n * n ≤ N := by omega
    have hn3 : n * (n * n) ≤ N * N := Nat.mul_le_mul hn1 hnn
    have hnN : n * N ≤ N * N := Nat.mul_le_mul_right N hn1
    have hnnb : n * n * b ≤ N * N := Nat.mul_le_mul hnn hNb
    have hbits : n.bits.length * (3 * n + 4) ≤ n * (3 * n + 4) := Nat.mul_le_mul_right _ hbn
    have hC' : C ≤ 4 * (n * n) + 4 * n + 4 * (n * (n * n)) + 3 * (n * n) + 2 * (n * n * b) := by
      have : n * (4 * n + 4 + n * (4 * n + 3 + 2 * b)) =
          4 * (n * n) + 4 * n + 4 * (n * (n * n)) + 3 * (n * n) + 2 * (n * n * b) := by ring
      omega
    have ht2' : t2 ≤ 2 * (n * E) + 4 * (n * ((0 + n + n + 3) ^ 2)) + 1 := by
      have : n * (2 * E + 4 * (0 + n + n + 3) ^ 2) = 2 * (n * E) + 4 * (n * ((0 + n + n + 3) ^ 2)) := by ring
      omega
    have hsq3 : n * ((0 + n + n + 3) ^ 2) = 4 * (n * (n * n)) + 12 * (n * n) + 9 * n := by ring
    have hnE : n * E ≤ 3 * (N * N) := by
      have : E ≤ 3 * N := by omega
      calc n * E ≤ n * (3 * N) := Nat.mul_le_mul_left _ this
        _ = 3 * (n * N) := by ring
        _ ≤ 3 * (N * N) := by omega
    have hN1 : 1 ≤ N := by
      have : 1 ≤ (encRat d0).length := encRat_pos d0
      omega
    have hNN : N ≤ N * N := Nat.le_mul_self N
    have hcc : cc * N ^ 2 = 256 * (N * N) := by simp [cc]; ring
    rw [hcc]
    have hp : n * (2 * n + 3) = 2 * (n * n) + 3 * n := by ring
    have hb3 : n * (3 * n + 4) = 3 * (n * n) + 4 * n := by ring
    omega
  · rw [c1, outSpec, matC_eq]
    simp [hdrL]

end InXd
end Machine4
