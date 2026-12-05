import Closure.MUAMachine

/-!
# O155 reader A, Min-UnCut: the generator's rows, tail copy, drain, flush and assembly (run 2026-12-05T0228Z)
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MUA

def eU (e : ℕ × ℕ) : List Bool := entryU e.1 e.2

theorem entryU_rev (u v : ℕ) : (entryU u v).reverse = (tk v).reverse ++ (tk u).reverse ++ [true, false] := by
  simp [entryU, lits]

theorem q_ent (rest s5 s7 s8 s11 : List Bool) (u : ℕ) : ∀ (xs : List Bool) (c0 d a : ℕ) (o : List Bool),
    RLU (.run .e0 ![xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, s7, s8, rep a, o, s11])
      (.run .re1 ![rest, rep (c0 + xs.length), [], rep (d + min a xs.length), [], s5, rep u, s7, s8,
        rep (a - xs.length), ((entP u c0 a xs).flatMap eU).reverse ++ o, s11])
      (xs.length * (2 * u + 2 * (c0 + xs.length) + 13) + 1)
  | [], c0, d, a, o => by simp [entP]; csu
  | x :: xs, c0, d, a + 1, o => by
    have h := q_ent rest s5 s7 s8 s11 u xs (c0 + 1) (d + 1) a o
    have h0 : RLU (.run .e0 ![x :: xs ++ rest, rep c0, [], rep d, rep (x :: xs).length, s5, rep u, s7, s8,
        rep (a + 1), o, s11]) (.run .e0 ![xs ++ rest, rep (c0 + 1), [], rep (d + 1), rep xs.length, s5, rep u,
        s7, s8, rep a, o, s11]) 3 := by
      refine RLU.trans (T₁ := 1) (T₂ := 2) (b := .run .e1 ![x :: xs ++ rest, rep c0, [], rep d,
        rep xs.length, s5, rep u, s7, s8, rep (a + 1), o, s11]) (by simp only [List.length_cons]; csu) ?_
      refine RLU.trans (T₁ := 1) (T₂ := 1) (b := .run .es ![x :: xs ++ rest, rep c0, [], rep (d + 1),
        rep xs.length, s5, rep u, s7, s8, rep a, o, s11]) (by csu) (by csu)
    refine RLU.mono ((h0.trans h).cast ?_) (by simp; nlinarith)
    simp only [List.length_cons, entP]
    congr 2 <;> (try simp) <;> (try omega)
  | x :: xs, c0, d, 0, o => by
    have hx : RLU (.run .e0 ![x :: xs ++ rest, rep c0, [], rep d, rep (x :: xs).length, s5, rep u, s7, s8,
        [], o, s11]) (.run .e0 ![xs ++ rest, rep (c0 + 1), [], rep d, rep xs.length, s5, rep u, s7, s8, [],
        ((if x then [(u, c0)] else []).flatMap eU).reverse ++ o, s11]) (2 * u + 2 * c0 + 13) := by
      have h0 : RLU (.run .e0 ![x :: xs ++ rest, rep c0, [], rep d, rep (x :: xs).length, s5, rep u, s7, s8,
          [], o, s11]) (.run .ee ![x :: xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, s7, s8,
          [], o, s11]) 2 :=
        RLU.trans (T₁ := 1) (T₂ := 1) (b := .run .e1 ![x :: xs ++ rest, rep c0, [], rep d,
          rep xs.length, s5, rep u, s7, s8, [], o, s11]) (by simp only [List.length_cons]; csu) (by csu)
      cases x with
      | false =>
        have h1 : RLU (.run .ee ![false :: xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, s7, s8,
            [], o, s11]) (.run .e0 ![xs ++ rest, rep (c0 + 1), [], rep d, rep xs.length, s5, rep u, s7, s8,
            [], o, s11]) 1 := by csu
        refine RLU.mono ((h0.trans h1).cast (by simp)) (by omega)
      | true =>
        have h1 : RLU (.run .ee ![true :: xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, s7, s8,
            [], o, s11]) (.run .cu ![xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, s7, s8,
            [], [true, false] ++ o, s11]) 2 :=
          RLU.trans (T₁ := 1) (T₂ := 1) (b := .run .ent0 ![xs ++ rest, rep c0, [], rep d,
            rep xs.length, s5, rep u, s7, s8, [], o, s11]) (by csu) (by csu)
        have h2 := q_cu (xs ++ rest) (rep c0) (rep d) (rep xs.length) s5 s7 s8 [] s11 u 0 ([true, false] ++ o)
        have h3 := q_cub (xs ++ rest) (rep c0) (rep d) (rep xs.length) s5 s7 s8 []
          ((tk u).reverse ++ ([true, false] ++ o)) s11 (0 + u) 0
        have h4 := q_cc (xs ++ rest) (rep d) (rep xs.length) s5 (rep (0 + (0 + u))) s7 s8 [] s11
          c0 0 ((tk u).reverse ++ ([true, false] ++ o))
        have h5 := q_ccb (xs ++ rest) (rep d) (rep xs.length) s5 (rep (0 + (0 + u))) s7 s8 []
          ((tk c0).reverse ++ ((tk u).reverse ++ ([true, false] ++ o))) s11 (0 + c0) 0
        refine RLU.mono (((((h0.trans h1).trans h2).trans h3).trans h4).trans h5 |>.cast
          (by simp [eU, entryU_rev])) (by omega)
    have h := q_ent rest s5 s7 s8 s11 u xs (c0 + 1) d 0 (((if x then [(u, c0)] else []).flatMap eU).reverse ++ o)
    refine RLU.mono ((hx.trans h).cast ?_) (by simp; nlinarith)
    simp only [List.length_cons, entP, List.flatMap_append, List.reverse_append, List.append_assoc]
    congr 2 <;> (try simp) <;> (try omega)

theorem q_re1 (s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (x b : ℕ),
    RLU (.run .re1 ![s0, rep x, s2, s3, rep b, s5, s6, s7, s8, s9, s10, s11])
      (.run .re2 ![s0, [], s2, s3, rep (b + x), s5, s6, s7, s8, s9, s10, s11]) (x + 1)
  | 0, b => by csu
  | x + 1, b => by
    refine RLU.mono ((RLU.trans (b := .run .re1 ![s0, rep x, s2, s3, rep (b + 1), s5, s6, s7, s8, s9, s10, s11])
      (by csu) (q_re1 s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 x (b + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem q_re2 (s0 s1 s2 s4 s5 s7 s8 s10 s11 : List Bool) (u : ℕ) : ∀ (d a : ℕ),
    RLU (.run .re2 ![s0, s1, s2, rep d, s4, s5, rep u, s7, s8, rep a, s10, s11])
      (.run .r0 ![s0, s1, s2, [], s4, s5, rep (u + 1), s7, s8, rep (a + d + 1), s10, s11]) (d + 1)
  | 0, a => by csu
  | d + 1, a => by
    refine RLU.mono ((RLU.trans (b := .run .re2 ![s0, s1, s2, rep d, s4, s5, rep u, s7, s8, rep (a + 1), s10,
      s11]) (by csu) (q_re2 s0 s1 s2 s4 s5 s7 s8 s10 s11 u d (a + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem q_row (rest s7 s8 s11 : List Bool) (n r u : ℕ) (row : List Bool) (hr : row.length = n) (hu : u + 1 ≤ n)
    (o : List Bool) :
    RLU (.run .r0 ![row ++ rest, [], [], [], rep n, rep (r + 1), rep u, s7, s8, rep (u + 1), o, s11])
      (.run .r0 ![rest, [], [], [], rep n, rep r, rep (u + 1), s7, s8, rep (u + 2),
        ((entP u 0 (u + 1) row).flatMap eU).reverse ++ o, s11]) (n * (2 * u + 2 * n + 13) + 2 * n + 6) := by
  subst hr
  have h0 : RLU (.run .r0 ![row ++ rest, [], [], [], rep row.length, rep (r + 1), rep u, s7, s8, rep (u + 1),
      o, s11]) (.run .e0 ![row ++ rest, rep 0, [], rep 0, rep row.length, rep r, rep u, s7, s8, rep (u + 1),
      o, s11]) 1 := by csu
  have h1 := q_ent rest (rep r) s7 s8 s11 u row 0 0 (u + 1) o
  have h2 := q_re1 rest [] (rep (0 + min (u + 1) row.length)) (rep r) (rep u) s7 s8
    (rep (u + 1 - row.length)) (((entP u 0 (u + 1) row).flatMap eU).reverse ++ o) s11 (0 + row.length) 0
  have h3 := q_re2 rest [] [] (rep (0 + (0 + row.length))) (rep r) s7 s8
    (((entP u 0 (u + 1) row).flatMap eU).reverse ++ o) s11 u (0 + min (u + 1) row.length) (u + 1 - row.length)
  have hmin := Nat.min_le_right (u + 1) row.length
  refine RLU.mono ((((h0.trans h1).trans h2).trans h3).cast ?_) (by simp only [Nat.zero_add]; nlinarith)
  congr 2 <;> (try simp) <;> omega

theorem q_rows (rest s7 s8 s11 : List Bool) (n : ℕ) : ∀ (r u : ℕ) (ws o : List Bool),
    ws.length = r * n → u + r ≤ n →
    RLU (.run .r0 ![ws ++ rest, [], [], [], rep n, rep r, rep u, s7, s8, rep (u + 1), o, s11])
      (.run .r0 ![rest, [], [], [], rep n, [], rep (u + r), s7, s8, rep (u + r + 1),
        ((rowsP n u r ws).flatMap eU).reverse ++ o, s11]) (r * (n * (4 * n + 13) + 2 * n + 6))
  | 0, u, ws, o, hw, hi => by
    have : ws = [] := List.length_eq_zero_iff.1 (by simpa using hw)
    subst this; simpa [rowsP] using RLU.refl _
  | r + 1, u, ws, o, hw, hi => by
    have hl : (ws.take n).length = n := by simp; nlinarith
    have h1 := q_row (ws.drop n ++ rest) s7 s8 s11 n r u (ws.take n) hl (by omega) o
    rw [← List.append_assoc, List.take_append_drop] at h1
    have h2 := q_rows rest s7 s8 s11 n r (u + 1) (ws.drop n) (((entP u 0 (u + 1) (ws.take n)).flatMap eU).reverse ++ o)
      (by simp [hw]; ring_nf; omega) (by omega)
    have hb : n * (2 * u + 2 * n + 13) ≤ n * (4 * n + 13) := Nat.mul_le_mul_left _ (by omega)
    refine RLU.mono ((h1.trans h2).cast ?_) (by nlinarith)
    simp only [rowsP, List.flatMap_append, List.reverse_append, List.append_assoc]
    congr 2 <;> (try simp) <;> omega

/-! ## Tail copy, drain, flush -/

theorem q_cp (s1 s2 s3 s4 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (x o : List Bool),
    RLU (.run .cp ![x, s1, s2, s3, s4, s5, s6, s7, s8, s9, o, s11])
      (.run .d1 ![[], s1, s2, s3, s4, s5, s6, s7, s8, s9, (lits x).reverse ++ o, s11]) (x.length + 1)
  | [], o => by simp [lits]; csu
  | b :: x, o => by
    refine RLU.mono ((RLU.trans (b := .run .cp ![x, s1, s2, s3, s4, s5, s6, s7, s8, s9, b :: false :: o, s11])
      (by csu) (q_cp s1 s2 s3 s4 s5 s6 s7 s8 s9 s11 x _)).cast (by simp [lits])) (by simp; omega)

theorem q_d1 (s0 s1 s2 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ a : ℕ,
    RLU (.run .d1 ![s0, s1, s2, s3, rep a, s5, s6, s7, s8, s9, s10, s11])
      (.run .d2 ![s0, s1, s2, s3, [], s5, s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0 => by csu
  | a + 1 => RLU.mono (RLU.trans (by csu) (q_d1 s0 s1 s2 s3 s5 s6 s7 s8 s9 s10 s11 a)) (by omega)

theorem q_d2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s10 s11 : List Bool) : ∀ a : ℕ,
    RLU (.run .d2 ![s0, s1, s2, s3, s4, s5, s6, s7, s8, rep a, s10, s11])
      (.run .d3 ![s0, s1, s2, s3, s4, s5, s6, s7, s8, [], s10, s11]) (a + 1)
  | 0 => by csu
  | a + 1 => RLU.mono (RLU.trans (by csu) (q_d2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s10 s11 a)) (by omega)

theorem q_d4 (s0 s1 s2 s3 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ a : ℕ,
    RLU (.run .d4 ![s0, s1, s2, s3, s4, s5, rep a, s7, s8, s9, s10, s11])
      (.run .fl ![s0, s1, s2, s3, s4, s5, [], s7, s8, s9, s10, s11]) (a + 1)
  | 0 => by csu
  | a + 1 => RLU.mono (RLU.trans (by csu) (q_d4 s0 s1 s2 s3 s4 s5 s7 s8 s9 s10 s11 a)) (by omega)

theorem q_fl : ∀ (o u : List Bool),
    RLU (.run .fl ![[], [], [], [], [], [], [], [], [], [], o, u])
      (.done (Function.update (fun _ => []) 11 (o.reverse ++ u))) (o.length + 1)
  | [], u => by
    apply RLU.single
    simp [step, popS, specU]
    funext k; fin_cases k <;> simp
  | b :: o, u => by
    refine RLU.mono ((RLU.trans (b := .run .fl ![[], [], [], [], [], [], [], [], [], [], o, b :: u]) (by csu)
      (q_fl o (b :: u))).cast (by simp)) (by simp <;> omega)

end MUA
