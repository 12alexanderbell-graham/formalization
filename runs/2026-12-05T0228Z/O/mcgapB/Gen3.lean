import Closure.MCBGen2

/-!
# O155 reader B, `reading_maxcut_gap`: the pair stream in the machine's order (run 2026-12-05T0228Z)

`stream n s tbl = tk (n+P) ++ rowsF n M P 0 n tbl ++ padF M P` (`stream_eq`): the table rows, each from its
diagonal on followed by `P` zeros, then the padding rows. Pure list lemmas, no machine.
-/

open UGB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MCB

/-- Row `i` of the stream. -/
def Fr (n P M : ℕ) (tbl : List Bool) (i : ℕ) : List Bool :=
  ((List.range (n + P)).filter (fun j => decide (i ≤ j))).flatMap fun j => wt M (cell n tbl i j)

theorem filter_range (i : ℕ) : ∀ m, (List.range m).filter (fun j => decide (i ≤ j)) = List.range' i (m - i)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.filter_append, filter_range i m]
    by_cases h : i ≤ m
    · rw [show m + 1 - i = (m - i) + 1 by omega, List.range'_concat]
      simp [h, show i + (m - i) = m by omega]
    · rw [show m + 1 - i = 0 by omega, show m - i = 0 by omega]; simp [h]

theorem flatMap_const_range' (c : List Bool) : ∀ (st P : ℕ),
    (List.range' st P).flatMap (fun _ => c) = (List.replicate P c).flatten
  | st, 0 => by simp
  | st, P + 1 => by
    rw [List.range'_succ, List.flatMap_cons, flatMap_const_range' c (st + 1) P, List.replicate_succ]; simp

theorem zeros_eq (M : ℕ) : ∀ P : ℕ,
    (List.replicate P false).flatMap (wt M) = (List.replicate P (wt M false)).flatten
  | 0 => by simp
  | P + 1 => by rw [List.replicate_succ, List.flatMap_cons, zeros_eq M P, List.replicate_succ]; simp

theorem row_cells (n : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) (i : ℕ) (hi : i < n) :
    (List.range' i (n - i)).map (fun j => cell n tbl i j) = ((tbl.drop (i * n)).take n).drop i := by
  have hin : i * n + n ≤ n * n := by nlinarith
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range', List.length_drop, List.length_take, hl]
    omega
  · intro k h1 h2
    simp only [List.length_map, List.length_range'] at h1
    simp only [List.getElem_map, List.getElem_range', List.getElem_drop, List.getElem_take, cell]
    rw [if_pos (by omega), List.getD_eq_getElem _ _ (by rw [hl]; omega)]
    congr 1; ring

theorem Fr_row (n P M : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) (i : ℕ) (hi : i < n) :
    Fr n P M tbl i = rowOut M P i ((tbl.drop (i * n)).take n) := by
  unfold Fr rowOut
  rw [filter_range, show n + P - i = (n - i) + P by omega, ← List.range'_append, List.flatMap_append]
  congr 1
  · rw [← List.flatMap_map (fun j => cell n tbl i j) (wt M), row_cells n tbl hl i hi]
  · rw [List.flatMap_congr (g := fun _ => wt M false), flatMap_const_range', zeros_eq]
    intro j hj
    rw [List.mem_range'_1] at hj
    have : ¬ j < n := by omega
    have hij : i ≠ j := by omega
    simp [cell, this, hij]

theorem rows_eq (n P M : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) : ∀ (r i : ℕ), i + r = n →
    (List.range' i r).flatMap (Fr n P M tbl) = rowsF n M P i r (tbl.drop (i * n))
  | 0, i, _ => by simp [rowsF]
  | r + 1, i, h => by
    rw [List.range'_succ, List.flatMap_cons, Fr_row n P M tbl hl i (by omega), rows_eq n P M tbl hl r (i + 1)
      (by omega), rowsF, List.drop_drop]
    congr 3; ring

/-- One padding row, with `q` zeros after the loop. -/
def Gp (M q : ℕ) : List Bool := wt M true ++ (List.replicate q false).flatMap (wt M)

theorem Fr_pad (n P M : ℕ) (tbl : List Bool) (k : ℕ) (hk : k < P) :
    Fr n P M tbl (n + k) = Gp M (P - 1 - k) := by
  unfold Fr Gp
  rw [filter_range, show n + P - (n + k) = (P - 1 - k) + 1 by omega, List.range'_succ, List.flatMap_cons]
  congr 1
  · simp [cell]
  · rw [List.flatMap_congr (g := fun _ => wt M false), flatMap_const_range', zeros_eq]
    intro j hj
    rw [List.mem_range'_1] at hj
    have : ¬ j < n := by omega
    have hij : n + k ≠ j := by omega
    simp [cell, this, hij]

theorem padF_eq (M : ℕ) : ∀ P : ℕ, padF M P = (List.range P).flatMap (fun k => Gp M (P - 1 - k))
  | 0 => by simp [padF]
  | P + 1 => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, padF, padF_eq M P]
    simp only [Gp, List.append_assoc]
    congr 2
    apply List.flatMap_congr; intro k hk; rw [show P + 1 - 1 - k.succ = P - 1 - k by omega]

/-- **The stream in the machine's order.** -/
theorem stream_eq (n s : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) :
    stream n s tbl = tk (n + Pv s tbl) ++ rowsF n (Mv s tbl) (Pv s tbl) 0 n tbl ++ padF (Mv s tbl) (Pv s tbl) := by
  have e : stream n s tbl = tk (n + Pv s tbl) ++
      (List.range (n + Pv s tbl)).flatMap (Fr n (Pv s tbl) (Mv s tbl) tbl) := rfl
  rw [e, List.range_add, List.flatMap_append, List.flatMap_map, List.append_assoc]
  congr 2
  · rw [List.range_eq_range', rows_eq n _ _ tbl hl n 0 (by omega)]; simp
  · rw [padF_eq, List.flatMap_congr]
    intro k hk
    exact Fr_pad n _ _ tbl k (List.mem_range.1 hk)

end MCB
