import Closure.MUCMachine

/-!
# O155 reader C, Min-UnCut converter: the table pass (run 2026-12-05T0228Z)
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MUC

theorem tk_rev (k : ℕ) : (tk k).reverse = [false, true] ++ rep (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tk, List.reverse_cons, ih, List.append_assoc]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp [List.replicate_succ']

theorem rep2 (a : ℕ) (h : List Bool) :
    [false, true] ++ rep (2 * a) ++ true :: true :: h = [false, true] ++ rep (2 * (a + 1)) ++ h := by
  rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring]
  simp [List.replicate_succ']

/-- A piece of the stream: an edge `(u, v)`. -/
def pc (e : ℕ × ℕ) : List Bool := tk e.1 ++ tk e.2

/-- The edges of a row from column `c0` on, the first `a` entries skipped. -/
def entL (u : ℕ) : ℕ → ℕ → List Bool → List (ℕ × ℕ)
  | _, _, [] => []
  | c0, a + 1, _ :: xs => entL u (c0 + 1) a xs
  | c0, 0, x :: xs => (if x then [(u, c0)] else []) ++ entL u (c0 + 1) 0 xs

/-! ## Emitting one edge -/

theorem q_eU (s0 s1 s3 s4 s5 s7 s8 s10 s11 : List Bool) : ∀ (a b : ℕ) (h : List Bool),
    RL (.run .eU ![s0, s1, rep b, s3, s4, s5, rep a, s7, s8, h, s10, s11])
      (.run .eUb ![s0, s1, rep (b + a), s3, s4, s5, [], s7, s8, [false, true] ++ rep (2 * a) ++ h, s10, s11])
      (a + 1)
  | 0, b, h => by cs
  | a + 1, b, h => by
    refine RL.mono ((RL.trans (b := .run .eU ![s0, s1, rep (b + 1), s3, s4, s5, rep a, s7, s8, true :: true :: h,
      s10, s11]) (by cs) (q_eU s0 s1 s3 s4 s5 s7 s8 s10 s11 a (b + 1) (true :: true :: h))).cast
      (by rw [rep2, show b + 1 + a = b + (a + 1) by ring])) (by omega)

theorem q_eUb (s0 s1 s3 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RL (.run .eUb ![s0, s1, rep a, s3, s4, s5, rep b, s7, s8, s9, s10, s11])
      (.run .eV ![s0, s1, [], s3, s4, s5, rep (b + a), s7, s8, s9, s10, s11]) (a + 1)
  | 0, b => by cs
  | a + 1, b => by
    refine RL.mono ((RL.trans (b := .run .eUb ![s0, s1, rep a, s3, s4, s5, rep (b + 1), s7, s8, s9, s10,
      s11]) (by cs) (q_eUb s0 s1 s3 s4 s5 s7 s8 s9 s10 s11 a (b + 1))).cast (by congr 2 <;> ring_nf)) (by omega)

theorem q_eV (s0 s3 s4 s5 s6 s7 s8 s10 s11 : List Bool) : ∀ (a b : ℕ) (h : List Bool),
    RL (.run .eV ![s0, rep a, rep b, s3, s4, s5, s6, s7, s8, h, s10, s11])
      (.run .eVb ![s0, [], rep (b + a), s3, s4, s5, s6, s7, s8, [false, true] ++ rep (2 * a) ++ h, s10, s11])
      (a + 1)
  | 0, b, h => by cs
  | a + 1, b, h => by
    refine RL.mono ((RL.trans (b := .run .eV ![s0, rep a, rep (b + 1), s3, s4, s5, s6, s7, s8, true :: true :: h,
      s10, s11]) (by cs) (q_eV s0 s3 s4 s5 s6 s7 s8 s10 s11 a (b + 1) (true :: true :: h))).cast
      (by rw [rep2, show b + 1 + a = b + (a + 1) by ring])) (by omega)

theorem q_eVb (s0 s3 s4 s5 s6 s7 s9 s10 s11 : List Bool) (e : ℕ) : ∀ (a b : ℕ),
    RL (.run .eVb ![s0, rep b, rep a, s3, s4, s5, s6, s7, rep e, s9, s10, s11])
      (.run .col ![s0, rep (b + a + 1), [], s3, s4, s5, s6, s7, rep (e + 1), s9, s10, s11]) (a + 1)
  | 0, b => by cs
  | a + 1, b => by
    refine RL.mono ((RL.trans (b := .run .eVb ![s0, rep (b + 1), rep a, s3, s4, s5, s6, s7, rep e, s9, s10,
      s11]) (by cs) (q_eVb s0 s3 s4 s5 s6 s7 s9 s10 s11 e a (b + 1))).cast (by congr 2 <;> ring_nf)) (by omega)

/-- Emitting the edge `(u, c0)` from state `eU`. -/
theorem q_emit (s0 s3 s4 s5 s7 s10 s11 : List Bool) (u c0 e : ℕ) (h : List Bool) :
    RL (.run .eU ![s0, rep c0, [], s3, s4, s5, rep u, s7, rep e, h, s10, s11])
      (.run .col ![s0, rep (c0 + 1), [], s3, s4, s5, rep u, s7, rep (e + 1), (pc (u, c0)).reverse ++ h, s10, s11])
      (2 * u + 2 * c0 + 4) := by
  have h1 := q_eU s0 (rep c0) s3 s4 s5 s7 (rep e) s10 s11 u 0 h
  have h2 := q_eUb s0 (rep c0) s3 s4 s5 s7 (rep e) ([false, true] ++ rep (2 * u) ++ h) s10 s11 (0 + u) 0
  have h3 := q_eV s0 s3 s4 s5 (rep (0 + (0 + u))) s7 (rep e) s10 s11 c0 0 ([false, true] ++ rep (2 * u) ++ h)
  have h4 := q_eVb s0 s3 s4 s5 (rep (0 + (0 + u))) s7 ([false, true] ++ rep (2 * c0) ++ ([false, true] ++
    rep (2 * u) ++ h)) s10 s11 e (0 + c0) 0
  refine RL.mono ((((h1.trans h2).trans h3).trans h4).cast ?_) (by omega)
  simp only [pc, List.reverse_append, tk_rev, Nat.zero_add, List.append_assoc]

/-! ## The column loop -/

theorem q_col (rest s5 s10 s11 : List Bool) (n u : ℕ) : ∀ (xs : List Bool) (c0 a e : ℕ) (h : List Bool),
    RL (.run .col ![xs ++ rest, rep c0, [], rep a, rep n, s5, rep u, rep xs.length, rep e, h, s10, s11])
      (.run .re ![rest, rep (c0 + xs.length), [], rep (a - xs.length), rep n, s5, rep u, [],
        rep (e + (entL u c0 a xs).length), ((entL u c0 a xs).flatMap pc).reverse ++ h, s10, s11])
      (xs.length * (2 * u + 2 * (c0 + xs.length) + 8) + 1)
  | [], c0, a, e, h => by simp [entL]; cs
  | x :: xs, c0, a + 1, e, h => by
    have h1 : RL (.run .col ![(x :: xs) ++ rest, rep c0, [], rep (a + 1), rep n, s5, rep u,
        rep (x :: xs).length, rep e, h, s10, s11])
        (.run .col ![xs ++ rest, rep (c0 + 1), [], rep a, rep n, s5, rep u, rep xs.length, rep e, h, s10, s11]) 3 :=
      RL.mono ((RL.trans (b := .run .sk ![(x :: xs) ++ rest, rep c0, [], rep (a + 1), rep n, s5, rep u,
        rep xs.length, rep e, h, s10, s11]) (by cs) (RL.trans (b := .run .skr ![(x :: xs) ++ rest, rep c0, [],
        rep a, rep n, s5, rep u, rep xs.length, rep e, h, s10, s11]) (by cs) (by cs)))) (by omega)
    have h2 := q_col rest s5 s10 s11 n u xs (c0 + 1) a e h
    refine RL.mono ((h1.trans h2).cast ?_) ?_
    · simp only [entL, List.length_cons]
      congr 2 <;> (try simp) <;> omega
    · simp only [List.length_cons]; nlinarith
  | x :: xs, c0, 0, e, h => by
    cases x with
    | false =>
      have h1 : RL (.run .col ![(false :: xs) ++ rest, rep c0, [], rep 0, rep n, s5, rep u,
          rep (false :: xs).length, rep e, h, s10, s11])
          (.run .col ![xs ++ rest, rep (c0 + 1), [], rep 0, rep n, s5, rep u, rep xs.length, rep e, h, s10, s11])
          3 :=
        RL.mono ((RL.trans (b := .run .sk ![(false :: xs) ++ rest, rep c0, [], rep 0, rep n, s5, rep u,
          rep xs.length, rep e, h, s10, s11]) (by cs) (RL.trans (b := .run .rd ![(false :: xs) ++ rest, rep c0, [],
          rep 0, rep n, s5, rep u, rep xs.length, rep e, h, s10, s11]) (by cs) (by cs)))) (by omega)
      have h2 := q_col rest s5 s10 s11 n u xs (c0 + 1) 0 e h
      refine RL.mono ((h1.trans h2).cast ?_) ?_
      · simp only [entL, List.length_cons]
        congr 2 <;> (try simp) <;> omega
      · simp only [List.length_cons]; nlinarith
    | true =>
      have h1 : RL (.run .col ![(true :: xs) ++ rest, rep c0, [], rep 0, rep n, s5, rep u,
          rep (true :: xs).length, rep e, h, s10, s11])
          (.run .eU ![xs ++ rest, rep c0, [], rep 0, rep n, s5, rep u, rep xs.length, rep e, h, s10, s11]) 3 :=
        RL.mono ((RL.trans (b := .run .sk ![(true :: xs) ++ rest, rep c0, [], rep 0, rep n, s5, rep u,
          rep xs.length, rep e, h, s10, s11]) (by cs) (RL.trans (b := .run .rd ![(true :: xs) ++ rest, rep c0, [],
          rep 0, rep n, s5, rep u, rep xs.length, rep e, h, s10, s11]) (by cs) (by cs)))) (by omega)
      have hE := q_emit (xs ++ rest) (rep 0) (rep n) s5 (rep xs.length) s10 s11 u c0 e h
      have h2 := q_col rest s5 s10 s11 n u xs (c0 + 1) 0 (e + 1) ((pc (u, c0)).reverse ++ h)
      refine RL.mono (((h1.trans hE).trans h2).cast ?_) ?_
      · simp only [entL, List.length_cons, ite_true, List.flatMap_append, List.reverse_append, List.append_assoc,
          List.singleton_append, List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_singleton]
        congr 2 <;> (try simp) <;> omega
      · simp only [List.length_cons]; nlinarith

theorem q_re (s0 s2 s3 s4 s5 s7 s8 s9 s10 s11 : List Bool) (u : ℕ) : ∀ a : ℕ,
    RL (.run .re ![s0, rep a, s2, s3, s4, s5, rep u, s7, s8, s9, s10, s11])
      (.run .rs ![s0, [], s2, s3, s4, s5, rep (u + 1), s7, s8, s9, s10, s11]) (a + 1)
  | 0 => by cs
  | a + 1 => RL.mono ((RL.trans (b := .run .re ![s0, rep a, s2, s3, s4, s5, rep u, s7, s8, s9, s10, s11])
      (by cs) (q_re s0 s2 s3 s4 s5 s7 s8 s9 s10 s11 u a))) (by omega)

/-- The edges of rows `u, …, u+r-1`. -/
def rowsL (n : ℕ) : ℕ → ℕ → List Bool → List (ℕ × ℕ)
  | _, 0, _ => []
  | u, r + 1, ws => entL u 0 (u + 1) (ws.take n) ++ rowsL n (u + 1) r (ws.drop n)

theorem q_row (rest s10 s11 : List Bool) (n r u e : ℕ) (row : List Bool) (hr : row.length = n) (hu : u + 1 ≤ n)
    (h : List Bool) :
    RL (.run .rs ![row ++ rest, [], [], [], rep n, rep (r + 1), rep u, [], rep e, h, s10, s11])
      (.run .rs ![rest, [], [], [], rep n, rep r, rep (u + 1), [], rep (e + (entL u 0 (u + 1) row).length),
        ((entL u 0 (u + 1) row).flatMap pc).reverse ++ h, s10, s11]) (n * (2 * u + 4 * n + 12) + 2 * u + 7) := by
  subst hr
  have h1 := q_setup (row ++ rest) [] (rep e) h s10 s11 row.length r u
  have h2 := q_col rest (rep r) s10 s11 row.length u row 0 (u + 1) e h
  have h3 := q_re rest [] (rep (u + 1 - row.length)) (rep row.length) (rep r) [] (rep (e + (entL u 0 (u + 1)
    row).length)) (((entL u 0 (u + 1) row).flatMap pc).reverse ++ h) s10 s11 u (0 + row.length)
  have hz : u + 1 - row.length = 0 := by omega
  refine RL.mono (((h1.trans h2).trans h3).cast ?_) (by nlinarith)
  simp [hz]

theorem q_rows (rest s10 s11 : List Bool) (n : ℕ) : ∀ (r u e : ℕ) (ws h : List Bool),
    ws.length = r * n → u + r ≤ n →
    RL (.run .rs ![ws ++ rest, [], [], [], rep n, rep r, rep u, [], rep e, h, s10, s11])
      (.run .rs ![rest, [], [], [], rep n, [], rep (u + r), [], rep (e + (rowsL n u r ws).length),
        ((rowsL n u r ws).flatMap pc).reverse ++ h, s10, s11]) (r * (n * (6 * n + 12) + 2 * n + 7))
  | 0, u, e, ws, h, hw, hi => by
    have : ws = [] := List.length_eq_zero_iff.1 (by simpa using hw)
    subst this; simpa [rowsL] using RL.refl _
  | r + 1, u, e, ws, h, hw, hi => by
    have hl : (ws.take n).length = n := by simp; nlinarith
    have h1 := q_row (ws.drop n ++ rest) s10 s11 n r u e (ws.take n) hl (by omega) h
    rw [← List.append_assoc, List.take_append_drop] at h1
    have h2 := q_rows rest s10 s11 n r (u + 1) (e + (entL u 0 (u + 1) (ws.take n)).length) (ws.drop n)
      (((entL u 0 (u + 1) (ws.take n)).flatMap pc).reverse ++ h) (by simp [hw]; ring_nf; omega) (by omega)
    have hb : n * (2 * u + 4 * n + 12) ≤ n * (6 * n + 12) := Nat.mul_le_mul_left _ (by omega)
    refine RL.mono ((h1.trans h2).cast ?_) (by nlinarith)
    simp only [rowsL, List.flatMap_append, List.reverse_append, List.append_assoc, List.length_append]
    congr 2 <;> (try simp) <;> omega

end MUC
