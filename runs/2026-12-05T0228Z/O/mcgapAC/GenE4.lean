import Closure.MCEGen3

/-!
# O155 readers A and C: `streamE` in the machine's order, and length bounds (run 2026-12-05T0228Z)

`streamE c n s tbl = tk (n+1) ++ [tk M] ++ rowsE c n M 0 n tbl ++ padE c M n P ++ [lits [false]]` (`streamE_eq`).
Pure list lemmas, no machine.
-/

open UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MCBE

theorem entF_eq (c : Bool) (m u : ℕ) : ∀ (xs : List Bool) (c0 a : ℕ),
    entF c m u c0 a xs = ((List.range' c0 xs.length).filter
      (fun v => decide (c0 + a ≤ v) && xs.getD (v - c0) false)).flatMap (fun v => entry c m u v)
  | [], c0, a => by simp [entF]
  | x :: xs, c0, a + 1 => by
    rw [entF, entF_eq c m u xs (c0 + 1) a, List.length_cons, List.range'_succ, List.filter_cons]
    simp only [show ¬ (c0 + (a + 1) ≤ c0) by omega, decide_false, Bool.false_and, Bool.false_eq_true,
      ite_false]
    congr 1
    apply List.filter_congr
    intro v hv
    rw [List.mem_range'_1] at hv
    rw [show v - c0 = (v - (c0 + 1)) + 1 by omega, List.getD_cons_succ, show c0 + (a + 1) = c0 + 1 + a by omega]
  | x :: xs, c0, 0 => by
    rw [entF, entF_eq c m u xs (c0 + 1) 0, List.length_cons, List.range'_succ, List.filter_cons]
    have hf : (List.range' (c0 + 1) xs.length).filter
        (fun v => decide (c0 + 0 ≤ v) && (x :: xs).getD (v - c0) false) =
        (List.range' (c0 + 1) xs.length).filter (fun v => decide (c0 + 1 + 0 ≤ v) && xs.getD (v - (c0 + 1)) false) := by
      apply List.filter_congr
      intro v hv
      rw [List.mem_range'_1] at hv
      rw [show v - c0 = (v - (c0 + 1)) + 1 by omega, List.getD_cons_succ]
      simp only [decide_eq_true (show c0 + 0 ≤ v by omega), decide_eq_true (show c0 + 1 + 0 ≤ v by omega)]
    rw [hf]
    cases x <;> simp

theorem getD_row (n : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) (u v : ℕ) (hu : u < n) (hv : v < n) :
    ((tbl.drop (u * n)).take n).getD v false = tbl.getD (u * n + v) false := by
  have hin : u * n + v < n * n := by nlinarith
  have hun : u * n + n ≤ n * n := by nlinarith
  rw [List.getD_eq_getElem _ _ (by simp [hl]; omega), List.getD_eq_getElem _ _ (by rw [hl]; exact hin)]
  simp [List.getElem_take, List.getElem_drop]

theorem row_eq (c : Bool) (n m : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) (u : ℕ) (hu : u < n) :
    (((List.range n).filter (fun v => decide (u < v) && tbl.getD (u * n + v) false)).map
      (fun v => (u, v))).flatMap (fun e => entry c m e.1 e.2) =
    entF c m u 0 (u + 1) ((tbl.drop (u * n)).take n) := by
  have hun : u * n + n ≤ n * n := by nlinarith
  have hlen : ((tbl.drop (u * n)).take n).length = n := by simp [hl]; omega
  rw [entF_eq, hlen, List.flatMap_map, ← List.range_eq_range']
  congr 1
  apply List.filter_congr
  intro v hv
  rw [List.mem_range] at hv
  rw [Nat.sub_zero, getD_row n tbl hl u v hu hv]
  congr 1
  simp only [decide_eq_decide]; omega

theorem rowsE_eq (c : Bool) (n m : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) : ∀ (r i : ℕ), i + r = n →
    (List.range' i r).flatMap (fun u => (((List.range n).filter
      (fun v => decide (u < v) && tbl.getD (u * n + v) false)).map (fun v => (u, v))).flatMap
        (fun e => entry c m e.1 e.2)) = rowsE c n m i r (tbl.drop (i * n))
  | 0, i, _ => by simp [rowsE]
  | r + 1, i, h => by
    rw [List.range'_succ, List.flatMap_cons, row_eq c n m tbl hl i (by omega), rowsE_eq c n m tbl hl r (i + 1)
      (by omega), rowsE, List.drop_drop]
    congr 3; ring

theorem lf_rev (c : Bool) : (lf c).reverse = if c then [] else lits [false] := by
  cases c <;> rfl

/-- **The stream in the machine's order.** -/
theorem streamE_eq (c : Bool) (n s : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) :
    streamE c n s tbl = tk (n + 1) ++ (if c then tk (Mv s tbl) else []) ++ rowsE c n (Mv s tbl) 0 n tbl ++
      padE c (Mv s tbl) n (Pv s tbl) ++ (lf c).reverse := by
  rw [lf_rev]
  unfold streamE edgesOf padE
  rw [List.flatMap_assoc]
  congr 3
  have h := rowsE_eq c n (Mv s tbl) tbl hl n 0 (by omega)
  rw [← List.range_eq_range', Nat.zero_mul, List.drop_zero] at h
  exact h

/-! ## Lengths -/

theorem entry_length (c : Bool) (m u v : ℕ) : (entry c m u v).length ≤ 2 * m + 2 * u + 2 * v + 14 := by
  cases c <;> simp [entry, lits, tk_length] <;> omega

theorem entF_length (c : Bool) (m u : ℕ) : ∀ (xs : List Bool) (c0 a : ℕ),
    (entF c m u c0 a xs).length ≤ xs.length * (2 * m + 2 * u + 2 * (c0 + xs.length) + 14)
  | [], c0, a => by simp [entF]
  | x :: xs, c0, a + 1 => by
    have := entF_length c m u xs (c0 + 1) a
    simp only [entF, List.length_cons]; nlinarith
  | x :: xs, c0, 0 => by
    have h1 := entF_length c m u xs (c0 + 1) 0
    have h2 := entry_length c m u c0
    have h3 : (if x then entry c m u c0 else []).length ≤ 2 * m + 2 * u + 2 * c0 + 14 := by
      cases x <;> simp <;> omega
    simp only [entF, List.length_append, List.length_cons]; nlinarith

theorem rowsE_length (c : Bool) (n m : ℕ) : ∀ (r u : ℕ) (ws : List Bool), u + r ≤ n →
    (rowsE c n m u r ws).length ≤ r * (n * (2 * m + 4 * n + 14))
  | 0, u, ws, _ => by simp [rowsE]
  | r + 1, u, ws, h => by
    have h1 := entF_length c m u (ws.take n) 0 (u + 1)
    have h2 : (ws.take n).length ≤ n := by simp
    have h3 := rowsE_length c n m r (u + 1) (ws.drop n) (by omega)
    have h4 : (ws.take n).length * (2 * m + 2 * u + 2 * (0 + (ws.take n).length) + 14) ≤
        n * (2 * m + 4 * n + 14) := Nat.mul_le_mul h2 (by omega)
    simp only [rowsE, List.length_append]; nlinarith

theorem padE_length (c : Bool) (m n : ℕ) : ∀ q : ℕ, (padE c m n q).length ≤ q * (2 * m + 4 * n + 14)
  | 0 => by simp [padE]
  | q + 1 => by
    have h1 := padE_length c m n q
    have h2 := entry_length c m n n
    simp only [padE, List.replicate_succ, List.flatten_cons, List.length_append] at h1 ⊢; nlinarith

theorem outE_length (c : Bool) (r : Raw) : (Raw.outE c r).length ≤
    2 * r.n + 4 + (2 * Mv r.s r.tbl + 2) + r.n * (r.n * (2 * Mv r.s r.tbl + 4 * r.n + 14)) +
      Pv r.s r.tbl * (2 * Mv r.s r.tbl + 4 * r.n + 14) + 2 := by
  simp only [Raw.outE, streamE_eq c r.n r.s r.tbl r.len, List.length_append, tk_length, List.length_reverse]
  have := rowsE_length c r.n (Mv r.s r.tbl) r.n 0 r.tbl (by omega)
  have := padE_length c (Mv r.s r.tbl) r.n (Pv r.s r.tbl)
  have h1 : (if c then tk (Mv r.s r.tbl) else []).length ≤ 2 * Mv r.s r.tbl + 2 := by
    cases c <;> simp [tk_length]
  have h2 : (lf c).length ≤ 2 := by cases c <;> simp [lf]
  omega

end MCBE
