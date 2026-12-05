import Closure.MCBGen1

/-!
# O155 reader B, `reading_maxcut_gap`: the generator's emission phases (run 2026-12-05T0228Z)

Header `tk (n+P)`, the copy of `M` (`em`/`emb`), the entry loop of a row, the end of a row, the rows, the padding
rows, the drain and the flush. `O` (stack 10) holds the output reversed.
-/

open StackMachine UGB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MCB

theorem rep2 (a : ℕ) (o : List Bool) : rep (2 * a) ++ (true :: true :: o) = rep (2 * (a + 1)) ++ o := by
  simp only [rep, show 2 * (a + 1) = 2 * a + 1 + 1 by ring, List.replicate_succ', List.append_assoc]; rfl

theorem tk_eq : ∀ k : ℕ, tk k = rep (2 * k) ++ [true, false]
  | 0 => rfl
  | k + 1 => by
    rw [tk, tk_eq k, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]; simp [List.replicate_succ]

theorem wt_true_rev (m : ℕ) : (wt m true).reverse = [false, true] ++ rep (2 * m) ++ oR := by
  simp [wt, tk_eq, oR, tk]

theorem wt_false_rev (m : ℕ) : (wt m false).reverse = zR := by simp [wt, tk, zR]

/-- `p` copies of `zR`. -/
def zs (p : ℕ) : List Bool := (List.replicate p zR).flatten

theorem zs_succ (p : ℕ) (o : List Bool) : zs (p + 1) ++ o = zs p ++ (zR ++ o) := by
  simp [zs, List.replicate_succ']

theorem zeros_rev (m p : ℕ) : ((List.replicate p false).flatMap (wt m)).reverse = zs p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, List.flatMap_cons, List.reverse_append, ih, wt_false_rev]
    simpa [zs, List.replicate_succ'] using rfl

/-! ## Header -/

theorem ph_h1 (s0 s2 s3 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (a x : ℕ) (o : List Bool),
    RL (.run .h1 ![s0, rep x, s2, s3, rep a, s5, s6, s7, s8, s9, o, s11])
      (.run .h2 ![s0, rep (x + a), s2, s3, [], s5, s6, s7, s8, s9, rep (2 * a) ++ o, s11]) (a + 1)
  | 0, x, o => by cs
  | a + 1, x, o => by
    refine RL.mono ((RL.trans (b := .run .h1 ![s0, rep (x + 1), s2, s3, rep a, s5, s6, s7, s8, s9,
      true :: true :: o, s11]) (by cs) (ph_h1 s0 s2 s3 s5 s6 s7 s8 s9 s11 a (x + 1) _)).cast
      (by rw [rep2]; congr 2; ring_nf)) (by omega)

theorem ph_h2 (s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (x b : ℕ),
    RL (.run .h2 ![s0, rep x, s2, s3, rep b, s5, s6, s7, s8, s9, s10, s11])
      (.run .h3 ![s0, [], s2, s3, rep (b + x), s5, s6, s7, s8, s9, s10, s11]) (x + 1)
  | 0, b => by cs
  | x + 1, b => by
    refine RL.mono ((RL.trans (b := .run .h2 ![s0, rep x, s2, s3, rep (b + 1), s5, s6, s7, s8, s9, s10, s11])
      (by cs) (ph_h2 s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 x (b + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem ph_h3 (s0 s1 s3 s4 s5 s6 s7 s9 s11 : List Bool) : ∀ (p y : ℕ) (o : List Bool),
    RL (.run .h3 ![s0, s1, rep y, s3, s4, s5, s6, s7, rep p, s9, o, s11])
      (.run .h4 ![s0, s1, rep (y + p), s3, s4, s5, s6, s7, [], s9, rep (2 * p) ++ o, s11]) (p + 1)
  | 0, y, o => by cs
  | p + 1, y, o => by
    refine RL.mono ((RL.trans (b := .run .h3 ![s0, s1, rep (y + 1), s3, s4, s5, s6, s7, rep p, s9,
      true :: true :: o, s11]) (by cs) (ph_h3 s0 s1 s3 s4 s5 s6 s7 s9 s11 p (y + 1) _)).cast
      (by rw [rep2]; congr 2; ring_nf)) (by omega)

theorem ph_h4 (s0 s1 s3 s4 s5 s6 s7 s9 s11 : List Bool) (o : List Bool) : ∀ (y p : ℕ),
    RL (.run .h4 ![s0, s1, rep y, s3, s4, s5, s6, s7, rep p, s9, o, s11])
      (.run .r0 ![s0, s1, [], s3, s4, s5, s6, s7, rep (p + y), s9, [false, true] ++ o, s11]) (y + 1)
  | 0, p => by cs
  | y + 1, p => by
    refine RL.mono ((RL.trans (b := .run .h4 ![s0, s1, rep y, s3, s4, s5, s6, s7, rep (p + 1), s9, o, s11])
      (by cs) (ph_h4 s0 s1 s3 s4 s5 s6 s7 s9 s11 o y (p + 1))).cast (by congr 2; ring_nf)) (by omega)

/-- **The header**: `tk (n + p)` written (reversed) on `O`; `N`, `P` restored. -/
theorem ph_header (s0 s3 s5 s6 s7 s9 s11 : List Bool) (n p : ℕ) (o : List Bool) :
    RL (.run .h1 ![s0, [], [], s3, rep n, s5, s6, s7, rep p, s9, o, s11])
      (.run .r0 ![s0, [], [], s3, rep n, s5, s6, s7, rep p, s9, (tk (n + p)).reverse ++ o, s11])
      (2 * n + 2 * p + 4) := by
  have h := (((ph_h1 s0 [] s3 s5 s6 s7 (rep p) s9 s11 n 0 o).trans
    (ph_h2 s0 [] s3 s5 s6 s7 (rep p) s9 _ s11 (0 + n) 0)).trans
    (ph_h3 s0 [] s3 (rep (0 + (0 + n))) s5 s6 s7 s9 s11 p 0 _)).trans
    (ph_h4 s0 [] s3 _ s5 s6 s7 s9 s11 _ (0 + p) 0)
  refine RL.mono (h.cast ?_) (by omega)
  simp only [Nat.zero_add, tk_eq, List.reverse_append]
  congr 2
  simp [← List.append_assoc, ← List.replicate_add]; ring_nf

/-! ## The copy of `M` -/

theorem ph_em (r : Bool) (s0 s1 s3 s4 s5 s6 s8 s9 s11 : List Bool) : ∀ (m y : ℕ) (o : List Bool),
    RL (.run (.em r) ![s0, s1, rep y, s3, s4, s5, s6, rep m, s8, s9, o, s11])
      (.run (.emb r) ![s0, s1, rep (y + m), s3, s4, s5, s6, [], s8, s9, [false, true] ++ rep (2 * m) ++ o, s11])
      (m + 1)
  | 0, y, o => by cs
  | m + 1, y, o => by
    refine RL.mono ((RL.trans (b := .run (.em r) ![s0, s1, rep (y + 1), s3, s4, s5, s6, rep m, s8, s9,
      true :: true :: o, s11]) (by cs) (ph_em r s0 s1 s3 s4 s5 s6 s8 s9 s11 m (y + 1) _)).cast
      (by rw [List.append_assoc, rep2, ← List.append_assoc]; congr 2; ring_nf)) (by omega)

theorem ph_emb (r : Bool) (s0 s1 s3 s4 s5 s6 s8 s9 s10 s11 : List Bool) : ∀ (y m : ℕ),
    RL (.run (.emb r) ![s0, s1, rep y, s3, s4, s5, s6, rep m, s8, s9, s10, s11])
      (.run (if r then .e0 else .pz) ![s0, s1, [], s3, s4, s5, s6, rep (m + y), s8, s9, s10, s11]) (y + 1)
  | 0, m => by cases r <;> cs
  | y + 1, m => by
    refine RL.mono ((RL.trans (b := .run (.emb r) ![s0, s1, rep y, s3, s4, s5, s6, rep (m + 1), s8, s9, s10,
      s11]) (by cs) (ph_emb r s0 s1 s3 s4 s5 s6 s8 s9 s10 s11 y (m + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem ph_emM (r : Bool) (s0 s1 s3 s4 s5 s6 s8 s9 s11 : List Bool) (m : ℕ) (o : List Bool) :
    RL (.run (.em r) ![s0, s1, [], s3, s4, s5, s6, rep m, s8, s9, o, s11])
      (.run (if r then .e0 else .pz) ![s0, s1, [], s3, s4, s5, s6, rep m, s8, s9,
        [false, true] ++ rep (2 * m) ++ o, s11]) (2 * m + 2) :=
  RL.mono (((ph_em r s0 s1 s3 s4 s5 s6 s8 s9 s11 m 0 o).trans
    (ph_emb r s0 s1 s3 s4 s5 s6 s8 s9 _ s11 (0 + m) 0)).cast (by simp)) (by omega)

/-! ## The entries of a row -/

theorem ph_ent (rest s5 s6 s8 s11 : List Bool) (m : ℕ) : ∀ (xs : List Bool) (c d a : ℕ) (o : List Bool),
    RL (.run .e0 ![xs ++ rest, rep c, [], rep d, rep xs.length, s5, s6, rep m, s8, rep a, o, s11])
      (.run .re1 ![rest, rep (c + xs.length), [], rep (d + min a xs.length), [], s5, s6, rep m, s8,
        rep (a - xs.length), ((xs.drop a).flatMap (wt m)).reverse ++ o, s11])
      (xs.length * (2 * m + 5) + 1)
  | [], c, d, a, o => by simp; cs
  | x :: xs, c, d, a + 1, o => by
    have h := ph_ent rest s5 s6 s8 s11 m xs (c + 1) (d + 1) a o
    have h0 : RL (.run .e0 ![x :: xs ++ rest, rep c, [], rep d, rep (x :: xs).length, s5, s6, rep m, s8,
        rep (a + 1), o, s11]) (.run .e0 ![xs ++ rest, rep (c + 1), [], rep (d + 1), rep xs.length, s5, s6,
        rep m, s8, rep a, o, s11]) 3 := by
      refine RL.trans (T₁ := 1) (T₂ := 2) (b := .run .e1 ![x :: xs ++ rest, rep (c + 1), [], rep d,
        rep xs.length, s5, s6, rep m, s8, rep (a + 1), o, s11]) (by simp only [List.length_cons]; cs) ?_
      refine RL.trans (T₁ := 1) (T₂ := 1) (b := .run .es ![x :: xs ++ rest, rep (c + 1), [], rep (d + 1),
        rep xs.length, s5, s6, rep m, s8, rep a, o, s11]) (by cs) (by cs)
    refine RL.mono ((h0.trans h).cast ?_) (by simp; nlinarith)
    simp only [List.length_cons, List.drop_succ_cons]
    congr 2 <;> (try simp) <;> (try omega)
  | x :: xs, c, d, 0, o => by
    have hx : RL (.run .e0 ![x :: xs ++ rest, rep c, [], rep d, rep (x :: xs).length, s5, s6, rep m, s8, [], o,
        s11]) (.run .e0 ![xs ++ rest, rep (c + 1), [], rep d, rep xs.length, s5, s6, rep m, s8, [],
        (wt m x).reverse ++ o, s11]) (2 * m + 5) := by
      refine RL.mono (T := 1 + (1 + (2 * m + 3))) ?_ (by omega)
      refine RL.trans (b := .run .e1 ![x :: xs ++ rest, rep (c + 1), [], rep d,
        rep xs.length, s5, s6, rep m, s8, [], o, s11]) (by simp only [List.length_cons]; cs) ?_
      refine RL.trans (b := .run .ee ![x :: xs ++ rest, rep (c + 1), [], rep d,
        rep xs.length, s5, s6, rep m, s8, [], o, s11]) (by cs) ?_
      cases x with
      | false =>
        rw [wt_false_rev]; refine RL.mono (T := 1) ?_ (by omega); cs
      | true =>
        rw [wt_true_rev]
        refine RL.mono (T := 1 + (2 * m + 2)) ?_ (by omega)
        refine RL.trans (b := .run (.em true) ![xs ++ rest, rep (c + 1), [], rep d,
          rep xs.length, s5, s6, rep m, s8, [], oR ++ o, s11]) (by cs) ?_
        exact (ph_emM true _ _ _ _ s5 s6 s8 [] s11 m _).cast (by simp)
    have h := ph_ent rest s5 s6 s8 s11 m xs (c + 1) d 0 ((wt m x).reverse ++ o)
    refine RL.mono ((hx.trans h).cast ?_) (by simp; nlinarith)
    simp only [List.length_cons, List.drop_zero, List.flatMap_cons, List.reverse_append, List.append_assoc,
      Nat.zero_sub, Nat.zero_min, Nat.add_zero, Nat.min_zero]
    congr 2 <;> (try simp) <;> (try omega)

/-! ## The end of a row -/

theorem ph_re1 (s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (x b : ℕ),
    RL (.run .re1 ![s0, rep x, s2, s3, rep b, s5, s6, s7, s8, s9, s10, s11])
      (.run .re2 ![s0, [], s2, s3, rep (b + x), s5, s6, s7, s8, s9, s10, s11]) (x + 1)
  | 0, b => by cs
  | x + 1, b => by
    refine RL.mono ((RL.trans (b := .run .re1 ![s0, rep x, s2, s3, rep (b + 1), s5, s6, s7, s8, s9, s10, s11])
      (by cs) (ph_re1 s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 x (b + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem ph_re2 (s0 s1 s2 s4 s5 s6 s7 s8 s10 s11 : List Bool) : ∀ (d a : ℕ),
    RL (.run .re2 ![s0, s1, s2, rep d, s4, s5, s6, s7, s8, rep a, s10, s11])
      (.run .rz ![s0, s1, s2, [], s4, s5, s6, s7, s8, rep (a + d + 1), s10, s11]) (d + 1)
  | 0, a => by cs
  | d + 1, a => by
    refine RL.mono ((RL.trans (b := .run .re2 ![s0, s1, s2, rep d, s4, s5, s6, s7, s8, rep (a + 1), s10, s11])
      (by cs) (ph_re2 s0 s1 s2 s4 s5 s6 s7 s8 s10 s11 d (a + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem ph_rz (s0 s1 s3 s4 s5 s6 s7 s9 s11 : List Bool) : ∀ (p y : ℕ) (o : List Bool),
    RL (.run .rz ![s0, s1, rep y, s3, s4, s5, s6, s7, rep p, s9, o, s11])
      (.run .rzb ![s0, s1, rep (y + p), s3, s4, s5, s6, s7, [], s9, zs p ++ o, s11]) (p + 1)
  | 0, y, o => by simp [zs]; cs
  | p + 1, y, o => by
    refine RL.mono ((RL.trans (b := .run .rz ![s0, s1, rep (y + 1), s3, s4, s5, s6, s7, rep p, s9, zR ++ o, s11])
      (by cs) (ph_rz s0 s1 s3 s4 s5 s6 s7 s9 s11 p (y + 1) _)).cast
      (by rw [zs_succ]; congr 2; ring_nf)) (by omega)

theorem ph_rzb (s0 s1 s3 s4 s5 s6 s7 s9 s10 s11 : List Bool) : ∀ (y p : ℕ),
    RL (.run .rzb ![s0, s1, rep y, s3, s4, s5, s6, s7, rep p, s9, s10, s11])
      (.run .r0 ![s0, s1, [], s3, s4, s5, s6, s7, rep (p + y), s9, s10, s11]) (y + 1)
  | 0, p => by cs
  | y + 1, p => by
    refine RL.mono ((RL.trans (b := .run .rzb ![s0, s1, rep y, s3, s4, s5, s6, s7, rep (p + 1), s9, s10, s11])
      (by cs) (ph_rzb s0 s1 s3 s4 s5 s6 s7 s9 s10 s11 y (p + 1))).cast (by congr 2; ring_nf)) (by omega)

/-- The output of one table row `i`: its entries from `i` on, then `p` zeros. -/
def rowOut (m p i : ℕ) (row : List Bool) : List Bool :=
  (row.drop i).flatMap (wt m) ++ (List.replicate p false).flatMap (wt m)

theorem ph_row (rest s6 s11 : List Bool) (n m p r i : ℕ) (row : List Bool) (hr : row.length = n) (hi : i ≤ n)
    (o : List Bool) :
    RL (.run .r0 ![row ++ rest, [], [], [], rep n, rep (r + 1), s6, rep m, rep p, rep i, o, s11])
      (.run .r0 ![rest, [], [], [], rep n, rep r, s6, rep m, rep p, rep (i + 1), (rowOut m p i row).reverse ++ o,
        s11]) (n * (2 * m + 5) + 2 * n + 2 * p + 7) := by
  subst hr
  have h1 := ph_ent rest (rep r) s6 (rep p) s11 m row 0 0 i o
  have h2 := ph_re1 rest [] (rep (0 + min i row.length)) (rep r) s6 (rep m) (rep p) (rep (i - row.length))
    (((row.drop i).flatMap (wt m)).reverse ++ o) s11 (0 + row.length) 0
  have h3 := ph_re2 rest [] [] (rep (0 + (0 + row.length))) (rep r) s6 (rep m) (rep p)
    (((row.drop i).flatMap (wt m)).reverse ++ o) s11 (0 + min i row.length) (i - row.length)
  have h4 := ph_rz rest [] [] (rep (0 + (0 + row.length))) (rep r) s6 (rep m)
    (rep (i - row.length + (0 + min i row.length) + 1)) s11 p 0 (((row.drop i).flatMap (wt m)).reverse ++ o)
  have h5 := ph_rzb rest [] [] (rep (0 + (0 + row.length))) (rep r) s6 (rep m)
    (rep (i - row.length + (0 + min i row.length) + 1)) (zs p ++ (((row.drop i).flatMap (wt m)).reverse ++ o))
    s11 (0 + p) 0
  have h0 : RL (.run .r0 ![row ++ rest, [], [], [], rep row.length, rep (r + 1), s6, rep m, rep p, rep i, o, s11])
      (.run .e0 ![row ++ rest, rep 0, [], rep 0, rep row.length, rep r, s6, rep m, rep p, rep i, o, s11]) 1 := by
    cs
  refine RL.mono ((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).cast ?_) (by omega)
  simp only [rowOut, List.reverse_append, zeros_rev, List.append_assoc, Nat.zero_add]
  congr 2 <;> (try simp) <;> omega

/-- The output of rows `i, …, i+r-1` of a table with rows of length `n`. -/
def rowsF (n m p : ℕ) : ℕ → ℕ → List Bool → List Bool
  | _, 0, _ => []
  | i, r + 1, ws => rowOut m p i (ws.take n) ++ rowsF n m p (i + 1) r (ws.drop n)

theorem ph_rows (rest s6 s11 : List Bool) (n m p : ℕ) : ∀ (r i : ℕ) (ws o : List Bool),
    ws.length = r * n → i + r ≤ n →
    RL (.run .r0 ![ws ++ rest, [], [], [], rep n, rep r, s6, rep m, rep p, rep i, o, s11])
      (.run .r0 ![rest, [], [], [], rep n, [], s6, rep m, rep p, rep (i + r), (rowsF n m p i r ws).reverse ++ o,
        s11]) (r * (n * (2 * m + 5) + 2 * n + 2 * p + 7))
  | 0, i, ws, o, hw, hi => by
    have : ws = [] := List.length_eq_zero_iff.1 (by simpa using hw)
    subst this; simpa [rowsF] using RL.refl _
  | r + 1, i, ws, o, hw, hi => by
    have hl : (ws.take n).length = n := by simp; nlinarith
    have h1 := ph_row (ws.drop n ++ rest) s6 s11 n m p r i (ws.take n) hl (by omega) o
    rw [← List.append_assoc, List.take_append_drop] at h1
    have h2 := ph_rows rest s6 s11 n m p r (i + 1) (ws.drop n) ((rowOut m p i (ws.take n)).reverse ++ o)
      (by simp [hw]; ring_nf; omega) (by omega)
    refine RL.mono ((h1.trans h2).cast ?_) (by nlinarith)
    simp only [rowsF, List.reverse_append, List.append_assoc]
    congr 2 <;> (try simp) <;> omega

/-! ## Padding rows -/

theorem ph_pz (s0 s1 s3 s4 s5 s6 s7 s9 s11 : List Bool) : ∀ (p y : ℕ) (o : List Bool),
    RL (.run .pz ![s0, s1, rep y, s3, s4, s5, s6, s7, rep p, s9, o, s11])
      (.run .pzb ![s0, s1, rep (y + p), s3, s4, s5, s6, s7, [], s9, zs p ++ o, s11]) (p + 1)
  | 0, y, o => by simp [zs]; cs
  | p + 1, y, o => by
    refine RL.mono ((RL.trans (b := .run .pz ![s0, s1, rep (y + 1), s3, s4, s5, s6, s7, rep p, s9, zR ++ o, s11])
      (by cs) (ph_pz s0 s1 s3 s4 s5 s6 s7 s9 s11 p (y + 1) _)).cast
      (by rw [zs_succ]; congr 2; ring_nf)) (by omega)

theorem ph_pzb (s0 s1 s3 s4 s5 s6 s7 s9 s10 s11 : List Bool) : ∀ (y p : ℕ),
    RL (.run .pzb ![s0, s1, rep y, s3, s4, s5, s6, s7, rep p, s9, s10, s11])
      (.run .pd0 ![s0, s1, [], s3, s4, s5, s6, s7, rep (p + y), s9, s10, s11]) (y + 1)
  | 0, p => by cs
  | y + 1, p => by
    refine RL.mono ((RL.trans (b := .run .pzb ![s0, s1, rep y, s3, s4, s5, s6, s7, rep (p + 1), s9, s10, s11])
      (by cs) (ph_pzb s0 s1 s3 s4 s5 s6 s7 s9 s10 s11 y (p + 1))).cast (by congr 2; ring_nf)) (by omega)

/-- The output of the padding rows when `q` are left: a loop, then `q - 1` zeros, and so on. -/
def padF (m : ℕ) : ℕ → List Bool
  | 0 => []
  | q + 1 => wt m true ++ (List.replicate q false).flatMap (wt m) ++ padF m q

theorem ph_pad (s0 s3 s4 s5 s6 s9 s11 : List Bool) (m : ℕ) : ∀ (q : ℕ) (o : List Bool),
    RL (.run .pd0 ![s0, [], [], s3, s4, s5, s6, rep m, rep q, s9, o, s11])
      (.run .d1 ![s0, [], [], s3, s4, s5, s6, rep m, [], s9, (padF m q).reverse ++ o, s11])
      (q * (2 * m + 2 * q + 6) + 1)
  | 0, o => by simp [padF]; cs
  | q + 1, o => by
    have h0 : RL (.run .pd0 ![s0, [], [], s3, s4, s5, s6, rep m, rep (q + 1), s9, o, s11])
        (.run (.em false) ![s0, [], [], s3, s4, s5, s6, rep m, rep q, s9, oR ++ o, s11]) 1 := by cs
    have h1 := ph_emM false s0 [] s3 s4 s5 s6 (rep q) s9 s11 m (oR ++ o)
    have h2 := ph_pz s0 [] s3 s4 s5 s6 (rep m) s9 s11 q 0 ([false, true] ++ rep (2 * m) ++ (oR ++ o))
    simp only [Bool.false_eq_true, if_false] at h1
    have h3 := ph_pzb s0 [] s3 s4 s5 s6 (rep m) s9 (zs q ++ ([false, true] ++ rep (2 * m) ++ (oR ++ o))) s11
      (0 + q) 0
    rw [show 0 + (0 + q) = q by omega] at h3
    have h4 := ph_pad s0 s3 s4 s5 s6 s9 s11 m q (zs q ++ ([false, true] ++ rep (2 * m) ++ (oR ++ o)))
    refine RL.mono (((((h0.trans h1).trans h2).trans h3).trans h4).cast ?_) (by nlinarith)
    simp only [padF, List.reverse_append, zeros_rev, wt_true_rev, List.append_assoc]

/-! ## Drain and flush -/

theorem ph_d1 (s0 s1 s2 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ a : ℕ,
    RL (.run .d1 ![s0, s1, s2, s3, rep a, s5, s6, s7, s8, s9, s10, s11])
      (.run .d2 ![s0, s1, s2, s3, [], s5, s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0 => by cs
  | a + 1 => RL.mono (RL.trans (by cs) (ph_d1 s0 s1 s2 s3 s5 s6 s7 s8 s9 s10 s11 a)) (by omega)

theorem ph_d2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s10 s11 : List Bool) : ∀ a : ℕ,
    RL (.run .d2 ![s0, s1, s2, s3, s4, s5, s6, s7, s8, rep a, s10, s11])
      (.run .d3 ![s0, s1, s2, s3, s4, s5, s6, s7, s8, [], s10, s11]) (a + 1)
  | 0 => by cs
  | a + 1 => RL.mono (RL.trans (by cs) (ph_d2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s10 s11 a)) (by omega)

theorem ph_d3 (s0 s1 s2 s3 s4 s5 s6 s8 s9 s10 s11 : List Bool) : ∀ a : ℕ,
    RL (.run .d3 ![s0, s1, s2, s3, s4, s5, s6, rep a, s8, s9, s10, s11])
      (.run .fl ![s0, s1, s2, s3, s4, s5, s6, [], s8, s9, s10, s11]) (a + 1)
  | 0 => by cs
  | a + 1 => RL.mono (RL.trans (by cs) (ph_d3 s0 s1 s2 s3 s4 s5 s6 s8 s9 s10 s11 a)) (by omega)

theorem ph_fl : ∀ (o u : List Bool),
    RL (.run .fl ![[], [], [], [], [], [], [], [], [], [], o, u])
      (.done (Function.update (fun _ => []) 11 (o.reverse ++ u))) (o.length + 1)
  | [], u => by
    apply RL.single
    simp [step, popS, spec]
    funext k; fin_cases k <;> simp
  | b :: o, u => by
    refine RL.mono ((RL.trans (b := .run .fl ![[], [], [], [], [], [], [], [], [], [], o, b :: u]) (by cs)
      (ph_fl o (b :: u))).cast (by simp)) (by simp <;> omega)

end MCB
