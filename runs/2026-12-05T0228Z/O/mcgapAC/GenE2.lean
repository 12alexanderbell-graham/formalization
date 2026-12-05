import Closure.MCEGen1

/-!
# O155 readers A and C: the edge-list generator's emission phases (run 2026-12-05T0228Z)

Header `tk (n+1)` (and `tk M` for reader C), the copies of `U`, `C`, `M`, `N` through the scratch stack, the entries
of a row, the rows, the padding loops, the drain and the flush. Stack 10 holds the output reversed.
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MCBE

variable {κ : Bool}

theorem tk_rev (k : ℕ) : (tk k).reverse = [false, true] ++ rep (2 * k) := by
  simp [tk_eq]

/-! ## Header -/

theorem q_h1 (s0 s2 s3 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (a x : ℕ) (o : List Bool),
    RLE κ (.run .h1 ![s0, rep x, s2, s3, rep a, s5, s6, s7, s8, s9, o, s11])
      (.run .h2 ![s0, rep (x + a), s2, s3, [], s5, s6, s7, s8, s9,
        [false, true, true, true] ++ rep (2 * a) ++ o, s11]) (a + 1)
  | 0, x, o => by cse
  | a + 1, x, o => by
    refine RLE.mono ((RLE.trans (b := .run .h1 ![s0, rep (x + 1), s2, s3, rep a, s5, s6, s7, s8, s9,
      true :: true :: o, s11]) (by cse) (q_h1 s0 s2 s3 s5 s6 s7 s8 s9 s11 a (x + 1) _)).cast
      (by rw [List.append_assoc, rep2, ← List.append_assoc]; congr 2; ring_nf)) (by omega)

theorem q_h2 (s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (x b : ℕ),
    RLE κ (.run .h2 ![s0, rep x, s2, s3, rep b, s5, s6, s7, s8, s9, s10, s11])
      (.run (if κ then .em .hdr else .r0) ![s0, [], s2, s3, rep (b + x), s5, s6, s7, s8, true :: s9, s10, s11])
      (x + 1)
  | 0, b => by cases κ <;> cse
  | x + 1, b => by
    refine RLE.mono ((RLE.trans (b := .run .h2 ![s0, rep x, s2, s3, rep (b + 1), s5, s6, s7, s8, s9, s10, s11])
      (by cse) (q_h2 s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 x (b + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem q_header (s0 s3 s5 s6 s7 s8 s9 s11 : List Bool) (n : ℕ) (o : List Bool) :
    RLE κ (.run .h1 ![s0, [], [], s3, rep n, s5, s6, s7, s8, s9, o, s11])
      (.run (if κ then .em .hdr else .r0) ![s0, [], [], s3, rep n, s5, s6, s7, s8, true :: s9,
        (tk (n + 1)).reverse ++ o, s11]) (2 * n + 2) := by
  have h := (q_h1 (κ := κ) s0 [] s3 s5 s6 s7 s8 s9 s11 n 0 o).trans
    (q_h2 s0 [] s3 s5 s6 s7 s8 s9 _ s11 (0 + n) 0)
  refine RLE.mono (h.cast ?_) (by omega)
  rw [tk_rev]
  simp only [Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append, rep, ← List.replicate_succ]
  congr 4

/-! ## Copies through the scratch stack 2 -/

theorem q_em (r : Ret) (s0 s1 s3 s4 s5 s6 s8 s9 s11 : List Bool) : ∀ (m y : ℕ) (o : List Bool),
    RLE κ (.run (.em r) ![s0, s1, rep y, s3, s4, s5, s6, rep m, s8, s9, o, s11])
      (.run (.emb r) ![s0, s1, rep (y + m), s3, s4, s5, s6, [], s8, s9, (tk m).reverse ++ o, s11])
      (m + 1)
  | 0, y, o => by rw [tk_rev]; cse
  | m + 1, y, o => by
    refine RLE.mono ((RLE.trans (b := .run (.em r) ![s0, s1, rep (y + 1), s3, s4, s5, s6, rep m, s8, s9,
      true :: true :: o, s11]) (by cse) (q_em r s0 s1 s3 s4 s5 s6 s8 s9 s11 m (y + 1) _)).cast
      (by rw [tk_rev, tk_rev, List.append_assoc, rep2, ← List.append_assoc]; congr 2; ring_nf)) (by omega)

theorem q_emb (r : Ret) (s0 s1 s3 s4 s5 s6 s8 s9 s10 s11 : List Bool) : ∀ (y m : ℕ),
    RLE κ (.run (.emb r) ![s0, s1, rep y, s3, s4, s5, s6, rep m, s8, s9, s10, s11])
      (.run (.emb r) ![s0, s1, [], s3, s4, s5, s6, rep (m + y), s8, s9, s10, s11]) y
  | 0, m => by simpa using RLE.refl _
  | y + 1, m => by
    refine RLE.mono ((RLE.trans (b := .run (.emb r) ![s0, s1, rep y, s3, s4, s5, s6, rep (m + 1), s8, s9, s10,
      s11]) (by cse) (q_emb r s0 s1 s3 s4 s5 s6 s8 s9 s10 s11 y (m + 1))).cast (by congr 2; ring_nf)) (by omega)

/-- Copy `M` (stack 7) to the output, `M` restored, ending in the state `emb r` with the scratch empty. -/
theorem q_copyM (r : Ret) (s0 s1 s3 s4 s5 s6 s8 s9 s11 : List Bool) (m : ℕ) (o : List Bool) :
    RLE κ (.run (.em r) ![s0, s1, [], s3, s4, s5, s6, rep m, s8, s9, o, s11])
      (.run (.emb r) ![s0, s1, [], s3, s4, s5, s6, rep m, s8, s9, (tk m).reverse ++ o, s11]) (2 * m + 1) :=
  RLE.mono (((q_em r s0 s1 s3 s4 s5 s6 s8 s9 s11 m 0 o).trans
    (q_emb r s0 s1 s3 s4 s5 s6 s8 s9 _ s11 (0 + m) 0)).cast (by simp)) (by omega)

theorem q_cu (s0 s1 s3 s4 s5 s7 s8 s9 s11 : List Bool) : ∀ (m y : ℕ) (o : List Bool),
    RLE κ (.run .cu ![s0, s1, rep y, s3, s4, s5, rep m, s7, s8, s9, o, s11])
      (.run .cub ![s0, s1, rep (y + m), s3, s4, s5, [], s7, s8, s9, (tk m).reverse ++ o, s11]) (m + 1)
  | 0, y, o => by rw [tk_rev]; cse
  | m + 1, y, o => by
    refine RLE.mono ((RLE.trans (b := .run .cu ![s0, s1, rep (y + 1), s3, s4, s5, rep m, s7, s8, s9,
      true :: true :: o, s11]) (by cse) (q_cu s0 s1 s3 s4 s5 s7 s8 s9 s11 m (y + 1) _)).cast
      (by rw [tk_rev, tk_rev, List.append_assoc, rep2, ← List.append_assoc]; congr 2; ring_nf)) (by omega)

theorem q_cub (s0 s1 s3 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (y m : ℕ),
    RLE κ (.run .cub ![s0, s1, rep y, s3, s4, s5, rep m, s7, s8, s9, s10, s11])
      (.run .cc ![s0, s1, [], s3, s4, s5, rep (m + y), s7, s8, s9, s10, s11]) (y + 1)
  | 0, m => by cse
  | y + 1, m => by
    refine RLE.mono ((RLE.trans (b := .run .cub ![s0, s1, rep y, s3, s4, s5, rep (m + 1), s7, s8, s9, s10,
      s11]) (by cse) (q_cub s0 s1 s3 s4 s5 s7 s8 s9 s10 s11 y (m + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem q_cc (s0 s3 s4 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (m y : ℕ) (o : List Bool),
    RLE κ (.run .cc ![s0, rep m, rep y, s3, s4, s5, s6, s7, s8, s9, o, s11])
      (.run .ccb ![s0, [], rep (y + m), s3, s4, s5, s6, s7, s8, s9, (tk m).reverse ++ o, s11]) (m + 1)
  | 0, y, o => by rw [tk_rev]; cse
  | m + 1, y, o => by
    refine RLE.mono ((RLE.trans (b := .run .cc ![s0, rep m, rep (y + 1), s3, s4, s5, s6, s7, s8, s9,
      true :: true :: o, s11]) (by cse) (q_cc s0 s3 s4 s5 s6 s7 s8 s9 s11 m (y + 1) _)).cast
      (by rw [tk_rev, tk_rev, List.append_assoc, rep2, ← List.append_assoc]; congr 2; ring_nf)) (by omega)

theorem q_ccb (s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (y m : ℕ),
    RLE κ (.run .ccb ![s0, rep m, rep y, s3, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .ent2 ![s0, rep (m + y), [], s3, s4, s5, s6, s7, s8, s9, s10, s11]) (y + 1)
  | 0, m => by cse
  | y + 1, m => by
    refine RLE.mono ((RLE.trans (b := .run .ccb ![s0, rep (m + 1), rep y, s3, s4, s5, s6, s7, s8, s9, s10,
      s11]) (by cse) (q_ccb s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 y (m + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem q_cn (b : Bool) (s0 s1 s3 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (m y : ℕ) (o : List Bool),
    RLE κ (.run (.cn b) ![s0, s1, rep y, s3, rep m, s5, s6, s7, s8, s9, o, s11])
      (.run (.cnb b) ![s0, s1, rep (y + m), s3, [], s5, s6, s7, s8, s9, (tk m).reverse ++ o, s11]) (m + 1)
  | 0, y, o => by rw [tk_rev]; cse
  | m + 1, y, o => by
    refine RLE.mono ((RLE.trans (b := .run (.cn b) ![s0, s1, rep (y + 1), s3, rep m, s5, s6, s7, s8, s9,
      true :: true :: o, s11]) (by cse) (q_cn b s0 s1 s3 s5 s6 s7 s8 s9 s11 m (y + 1) _)).cast
      (by rw [tk_rev, tk_rev, List.append_assoc, rep2, ← List.append_assoc]; congr 2; ring_nf)) (by omega)

theorem q_cnb (b : Bool) (s0 s1 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (y m : ℕ),
    RLE κ (.run (.cnb b) ![s0, s1, rep y, s3, rep m, s5, s6, s7, s8, s9, s10, s11])
      (.run (.cnb b) ![s0, s1, [], s3, rep (m + y), s5, s6, s7, s8, s9, s10, s11]) y
  | 0, m => by simpa using RLE.refl _
  | y + 1, m => by
    refine RLE.mono ((RLE.trans (b := .run (.cnb b) ![s0, s1, rep y, s3, rep (m + 1), s5, s6, s7, s8, s9, s10,
      s11]) (by cse) (q_cnb b s0 s1 s3 s5 s6 s7 s8 s9 s10 s11 y (m + 1))).cast (by congr 2; ring_nf)) (by omega)

/-- Copy `N` (stack 4) to the output, `N` restored. -/
theorem q_copyN (b : Bool) (s0 s1 s3 s5 s6 s7 s8 s9 s11 : List Bool) (m : ℕ) (o : List Bool) :
    RLE κ (.run (.cn b) ![s0, s1, [], s3, rep m, s5, s6, s7, s8, s9, o, s11])
      (.run (.cnb b) ![s0, s1, [], s3, rep m, s5, s6, s7, s8, s9, (tk m).reverse ++ o, s11]) (2 * m + 1) :=
  RLE.mono (((q_cn b s0 s1 s3 s5 s6 s7 s8 s9 s11 m 0 o).trans
    (q_cnb b s0 s1 s3 s5 s6 s7 s8 s9 _ s11 (0 + m) 0)).cast (by simp)) (by omega)

end MCBE
