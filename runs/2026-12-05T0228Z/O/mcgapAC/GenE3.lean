import Closure.MCEGen2

/-!
# O155 readers A and C: the edge-list generator's rows, padding loops, drain and flush (run 2026-12-05T0228Z)
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MCBE

variable {κ : Bool}

theorem entry_rev (c : Bool) (m u v : ℕ) :
    (entry c m u v).reverse = (tk m).reverse ++ mid ++ (tk v).reverse ++ (tk u).reverse ++ lt c := by
  cases c <;> simp [entry, lits, mid, lt, tk]

/-- The entries of a row from column `c0` on, the first `a` of them skipped. -/
def entF (c : Bool) (m u : ℕ) : ℕ → ℕ → List Bool → List Bool
  | _, _, [] => []
  | c0, a + 1, _ :: xs => entF c m u (c0 + 1) a xs
  | c0, 0, x :: xs => (if x then entry c m u c0 else []) ++ entF c m u (c0 + 1) 0 xs

theorem q_ent (rest s5 s8 s11 : List Bool) (m u : ℕ) : ∀ (xs : List Bool) (c0 d a : ℕ) (o : List Bool),
    RLE κ (.run .e0 ![xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, rep m, s8, rep a, o, s11])
      (.run .re1 ![rest, rep (c0 + xs.length), [], rep (d + min a xs.length), [], s5, rep u, rep m, s8,
        rep (a - xs.length), (entF κ m u c0 a xs).reverse ++ o, s11])
      (xs.length * (2 * m + 2 * u + 2 * (c0 + xs.length) + 13) + 1)
  | [], c0, d, a, o => by simp [entF]; cse
  | x :: xs, c0, d, a + 1, o => by
    have h := q_ent rest s5 s8 s11 m u xs (c0 + 1) (d + 1) a o
    have h0 : RLE κ (.run .e0 ![x :: xs ++ rest, rep c0, [], rep d, rep (x :: xs).length, s5, rep u, rep m, s8,
        rep (a + 1), o, s11]) (.run .e0 ![xs ++ rest, rep (c0 + 1), [], rep (d + 1), rep xs.length, s5, rep u,
        rep m, s8, rep a, o, s11]) 3 := by
      refine RLE.trans (T₁ := 1) (T₂ := 2) (b := .run .e1 ![x :: xs ++ rest, rep c0, [], rep d,
        rep xs.length, s5, rep u, rep m, s8, rep (a + 1), o, s11]) (by simp only [List.length_cons]; cse) ?_
      refine RLE.trans (T₁ := 1) (T₂ := 1) (b := .run .es ![x :: xs ++ rest, rep c0, [], rep (d + 1),
        rep xs.length, s5, rep u, rep m, s8, rep a, o, s11]) (by cse) (by cse)
    refine RLE.mono ((h0.trans h).cast ?_) (by simp; nlinarith)
    simp only [List.length_cons, entF]
    congr 2 <;> (try simp) <;> (try omega)
  | x :: xs, c0, d, 0, o => by
    have hx : RLE κ (.run .e0 ![x :: xs ++ rest, rep c0, [], rep d, rep (x :: xs).length, s5, rep u, rep m, s8,
        [], o, s11]) (.run .e0 ![xs ++ rest, rep (c0 + 1), [], rep d, rep xs.length, s5, rep u, rep m, s8, [],
        (if x then entry κ m u c0 else []).reverse ++ o, s11]) (2 * m + 2 * u + 2 * c0 + 13) := by
      have h0 : RLE κ (.run .e0 ![x :: xs ++ rest, rep c0, [], rep d, rep (x :: xs).length, s5, rep u, rep m, s8,
          [], o, s11]) (.run .ee ![x :: xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, rep m, s8,
          [], o, s11]) 2 :=
        RLE.trans (T₁ := 1) (T₂ := 1) (b := .run .e1 ![x :: xs ++ rest, rep c0, [], rep d,
          rep xs.length, s5, rep u, rep m, s8, [], o, s11]) (by simp only [List.length_cons]; cse) (by cse)
      cases x with
      | false =>
        have h1 : RLE κ (.run .ee ![false :: xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, rep m, s8,
            [], o, s11]) (.run .e0 ![xs ++ rest, rep (c0 + 1), [], rep d, rep xs.length, s5, rep u, rep m, s8,
            [], o, s11]) 1 := by cse
        refine RLE.mono ((h0.trans h1).cast (by simp)) (by omega)
      | true =>
        have h1 : RLE κ (.run .ee ![true :: xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, rep m, s8,
            [], o, s11]) (.run .cu ![xs ++ rest, rep c0, [], rep d, rep xs.length, s5, rep u, rep m, s8,
            [], lt κ ++ o, s11]) 2 :=
          RLE.trans (T₁ := 1) (T₂ := 1) (b := .run .ent0 ![xs ++ rest, rep c0, [], rep d,
            rep xs.length, s5, rep u, rep m, s8, [], o, s11]) (by cse) (by cse)
        have h2 := q_cu (κ := κ) (xs ++ rest) (rep c0) (rep d) (rep xs.length) s5 (rep m) s8 [] s11 u 0 (lt κ ++ o)
        have h3 := q_cub (κ := κ) (xs ++ rest) (rep c0) (rep d) (rep xs.length) s5 (rep m) s8 []
          ((tk u).reverse ++ (lt κ ++ o)) s11 (0 + u) 0
        have h4 := q_cc (κ := κ) (xs ++ rest) (rep d) (rep xs.length) s5 (rep (0 + (0 + u))) (rep m) s8 [] s11
          c0 0 ((tk u).reverse ++ (lt κ ++ o))
        have h5 := q_ccb (κ := κ) (xs ++ rest) (rep d) (rep xs.length) s5 (rep (0 + (0 + u))) (rep m) s8 []
          ((tk c0).reverse ++ ((tk u).reverse ++ (lt κ ++ o))) s11 (0 + c0) 0
        have h6 : RLE κ (.run .ent2 ![xs ++ rest, rep (0 + (0 + c0)), [], rep d, rep xs.length, s5,
            rep (0 + (0 + u)), rep m, s8, [], (tk c0).reverse ++ ((tk u).reverse ++ (lt κ ++ o)), s11])
            (.run (.em .row) ![xs ++ rest, rep (0 + (0 + c0)), [], rep d, rep xs.length, s5,
            rep (0 + (0 + u)), rep m, s8, [], mid ++ ((tk c0).reverse ++ ((tk u).reverse ++ (lt κ ++ o))), s11])
            1 := by cse
        have h7 := q_copyM (κ := κ) .row (xs ++ rest) (rep (0 + (0 + c0))) (rep d) (rep xs.length) s5
          (rep (0 + (0 + u))) s8 [] s11 m (mid ++ ((tk c0).reverse ++ ((tk u).reverse ++ (lt κ ++ o))))
        have h8 : RLE κ (.run (.emb .row) ![xs ++ rest, rep (0 + (0 + c0)), [], rep d, rep xs.length, s5,
            rep (0 + (0 + u)), rep m, s8, [], (tk m).reverse ++ (mid ++ ((tk c0).reverse ++ ((tk u).reverse ++
            (lt κ ++ o)))), s11])
            (.run .e0 ![xs ++ rest, rep (c0 + 1), [], rep d, rep xs.length, s5,
            rep u, rep m, s8, [], (tk m).reverse ++ (mid ++ ((tk c0).reverse ++ ((tk u).reverse ++
            (lt κ ++ o)))), s11]) 1 := by cse
        refine RLE.mono ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans
          h7).trans h8 |>.cast (by simp [entry_rev])) (by omega)
    have h := q_ent rest s5 s8 s11 m u xs (c0 + 1) d 0 ((if x then entry κ m u c0 else []).reverse ++ o)
    refine RLE.mono ((hx.trans h).cast ?_) (by simp; nlinarith)
    simp only [List.length_cons, entF, List.reverse_append, List.append_assoc]
    congr 2 <;> (try simp) <;> (try omega)

/-! ## The end of a row -/

theorem q_re1 (s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (x b : ℕ),
    RLE κ (.run .re1 ![s0, rep x, s2, s3, rep b, s5, s6, s7, s8, s9, s10, s11])
      (.run .re2 ![s0, [], s2, s3, rep (b + x), s5, s6, s7, s8, s9, s10, s11]) (x + 1)
  | 0, b => by cse
  | x + 1, b => by
    refine RLE.mono ((RLE.trans (b := .run .re1 ![s0, rep x, s2, s3, rep (b + 1), s5, s6, s7, s8, s9, s10, s11])
      (by cse) (q_re1 s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 x (b + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem q_re2 (s0 s1 s2 s4 s5 s7 s8 s10 s11 : List Bool) (u : ℕ) : ∀ (d a : ℕ),
    RLE κ (.run .re2 ![s0, s1, s2, rep d, s4, s5, rep u, s7, s8, rep a, s10, s11])
      (.run .r0 ![s0, s1, s2, [], s4, s5, rep (u + 1), s7, s8, rep (a + d + 1), s10, s11]) (d + 1)
  | 0, a => by cse
  | d + 1, a => by
    refine RLE.mono ((RLE.trans (b := .run .re2 ![s0, s1, s2, rep d, s4, s5, rep u, s7, s8, rep (a + 1), s10,
      s11]) (by cse) (q_re2 s0 s1 s2 s4 s5 s7 s8 s10 s11 u d (a + 1))).cast (by congr 2; ring_nf)) (by omega)

/-- **One table row** `u` (`u + 1 ≤ n`): its edges `u < v`. -/
theorem q_row (rest s8 s11 : List Bool) (n m r u : ℕ) (row : List Bool) (hr : row.length = n) (hu : u + 1 ≤ n)
    (o : List Bool) :
    RLE κ (.run .r0 ![row ++ rest, [], [], [], rep n, rep (r + 1), rep u, rep m, s8, rep (u + 1), o, s11])
      (.run .r0 ![rest, [], [], [], rep n, rep r, rep (u + 1), rep m, s8, rep (u + 2),
        (entF κ m u 0 (u + 1) row).reverse ++ o, s11]) (n * (2 * m + 2 * u + 2 * n + 13) + 2 * n + 6) := by
  subst hr
  have h0 : RLE κ (.run .r0 ![row ++ rest, [], [], [], rep row.length, rep (r + 1), rep u, rep m, s8, rep (u + 1),
      o, s11]) (.run .e0 ![row ++ rest, rep 0, [], rep 0, rep row.length, rep r, rep u, rep m, s8, rep (u + 1),
      o, s11]) 1 := by cse
  have h1 := q_ent (κ := κ) rest (rep r) s8 s11 m u row 0 0 (u + 1) o
  have h2 := q_re1 (κ := κ) rest [] (rep (0 + min (u + 1) row.length)) (rep r) (rep u) (rep m) s8
    (rep (u + 1 - row.length)) ((entF κ m u 0 (u + 1) row).reverse ++ o) s11 (0 + row.length) 0
  have h3 := q_re2 (κ := κ) rest [] [] (rep (0 + (0 + row.length))) (rep r) (rep m) s8
    ((entF κ m u 0 (u + 1) row).reverse ++ o) s11 u (0 + min (u + 1) row.length) (u + 1 - row.length)
  have hmin := Nat.min_le_right (u + 1) row.length
  refine RLE.mono ((((h0.trans h1).trans h2).trans h3).cast ?_) (by simp only [Nat.zero_add]; nlinarith)
  congr 2 <;> (try simp) <;> omega

/-- The edges of rows `u, …, u+r-1`. -/
def rowsE (c : Bool) (n m : ℕ) : ℕ → ℕ → List Bool → List Bool
  | _, 0, _ => []
  | u, r + 1, ws => entF c m u 0 (u + 1) (ws.take n) ++ rowsE c n m (u + 1) r (ws.drop n)

theorem q_rows (rest s8 s11 : List Bool) (n m : ℕ) : ∀ (r u : ℕ) (ws o : List Bool),
    ws.length = r * n → u + r ≤ n →
    RLE κ (.run .r0 ![ws ++ rest, [], [], [], rep n, rep r, rep u, rep m, s8, rep (u + 1), o, s11])
      (.run .r0 ![rest, [], [], [], rep n, [], rep (u + r), rep m, s8, rep (u + r + 1),
        (rowsE κ n m u r ws).reverse ++ o, s11]) (r * (n * (2 * m + 4 * n + 13) + 2 * n + 6))
  | 0, u, ws, o, hw, hi => by
    have : ws = [] := List.length_eq_zero_iff.1 (by simpa using hw)
    subst this; simpa [rowsE] using RLE.refl _
  | r + 1, u, ws, o, hw, hi => by
    have hl : (ws.take n).length = n := by simp; nlinarith
    have h1 := q_row (κ := κ) (ws.drop n ++ rest) s8 s11 n m r u (ws.take n) hl (by omega) o
    rw [← List.append_assoc, List.take_append_drop] at h1
    have h2 := q_rows rest s8 s11 n m r (u + 1) (ws.drop n) ((entF κ m u 0 (u + 1) (ws.take n)).reverse ++ o)
      (by simp [hw]; ring_nf; omega) (by omega)
    have hb : n * (2 * m + 2 * u + 2 * n + 13) ≤ n * (2 * m + 4 * n + 13) := Nat.mul_le_mul_left _ (by omega)
    refine RLE.mono ((h1.trans h2).cast ?_) (by nlinarith)
    simp only [rowsE, List.reverse_append, List.append_assoc]
    congr 2 <;> (try simp) <;> omega

/-! ## Padding loops -/

/-- `q` loops `(n, n)` of weight `1/M`. -/
def padE (c : Bool) (m n q : ℕ) : List Bool := (List.replicate q (entry c m n n)).flatten

theorem q_pad (s0 s3 s5 s6 s9 s11 : List Bool) (n m : ℕ) : ∀ (q : ℕ) (o : List Bool),
    RLE κ (.run .pd0 ![s0, [], [], s3, rep n, s5, s6, rep m, rep q, s9, o, s11])
      (.run .fin0 ![s0, [], [], s3, rep n, s5, s6, rep m, [], s9, (padE κ m n q).reverse ++ o, s11])
      (q * (4 * n + 2 * m + 9) + 1)
  | 0, o => by simp [padE]; cse
  | q + 1, o => by
    have h0 : RLE κ (.run .pd0 ![s0, [], [], s3, rep n, s5, s6, rep m, rep (q + 1), s9, o, s11])
        (.run (.cn false) ![s0, [], [], s3, rep n, s5, s6, rep m, rep q, s9, lt κ ++ o, s11]) 2 :=
      RLE.trans (T₁ := 1) (T₂ := 1) (b := .run .pe0 ![s0, [], [], s3, rep n, s5, s6, rep m, rep q, s9, o, s11])
        (by cse) (by cse)
    have h1 := q_copyN (κ := κ) false s0 [] s3 s5 s6 (rep m) (rep q) s9 s11 n (lt κ ++ o)
    have h2 : RLE κ (.run (.cnb false) ![s0, [], [], s3, rep n, s5, s6, rep m, rep q, s9,
        (tk n).reverse ++ (lt κ ++ o), s11]) (.run (.cn true) ![s0, [], [], s3, rep n, s5, s6, rep m, rep q, s9,
        (tk n).reverse ++ (lt κ ++ o), s11]) 1 := by cse
    have h3 := q_copyN (κ := κ) true s0 [] s3 s5 s6 (rep m) (rep q) s9 s11 n ((tk n).reverse ++ (lt κ ++ o))
    have h4 : RLE κ (.run (.cnb true) ![s0, [], [], s3, rep n, s5, s6, rep m, rep q, s9,
        (tk n).reverse ++ ((tk n).reverse ++ (lt κ ++ o)), s11]) (.run (.em .pad) ![s0, [], [], s3, rep n, s5, s6,
        rep m, rep q, s9, mid ++ ((tk n).reverse ++ ((tk n).reverse ++ (lt κ ++ o))), s11]) 2 :=
      RLE.trans (T₁ := 1) (T₂ := 1) (b := .run .pe2 ![s0, [], [], s3, rep n, s5, s6, rep m, rep q, s9,
        (tk n).reverse ++ ((tk n).reverse ++ (lt κ ++ o)), s11]) (by cse) (by cse)
    have h5 := q_copyM (κ := κ) .pad s0 [] s3 (rep n) s5 s6 (rep q) s9 s11 m
      (mid ++ ((tk n).reverse ++ ((tk n).reverse ++ (lt κ ++ o))))
    have h6 : RLE κ (.run (.emb .pad) ![s0, [], [], s3, rep n, s5, s6, rep m, rep q, s9,
        (tk m).reverse ++ (mid ++ ((tk n).reverse ++ ((tk n).reverse ++ (lt κ ++ o)))), s11])
        (.run .pd0 ![s0, [], [], s3, rep n, s5, s6, rep m, rep q, s9,
        (entry κ m n n).reverse ++ o, s11]) 1 := by
      rw [entry_rev]; simp only [List.append_assoc]; cse
    have h7 := q_pad s0 s3 s5 s6 s9 s11 n m q ((entry κ m n n).reverse ++ o)
    refine RLE.mono (((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7 |>.cast ?_)
      (by nlinarith)
    simp [padE, List.replicate_succ, List.reverse_append, List.append_assoc]

/-! ## Drain and flush -/

theorem q_d1 (s0 s1 s2 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ a : ℕ,
    RLE κ (.run .d1 ![s0, s1, s2, s3, rep a, s5, s6, s7, s8, s9, s10, s11])
      (.run .d2 ![s0, s1, s2, s3, [], s5, s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0 => by cse
  | a + 1 => RLE.mono (RLE.trans (by cse) (q_d1 s0 s1 s2 s3 s5 s6 s7 s8 s9 s10 s11 a)) (by omega)

theorem q_d2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s10 s11 : List Bool) : ∀ a : ℕ,
    RLE κ (.run .d2 ![s0, s1, s2, s3, s4, s5, s6, s7, s8, rep a, s10, s11])
      (.run .d3 ![s0, s1, s2, s3, s4, s5, s6, s7, s8, [], s10, s11]) (a + 1)
  | 0 => by cse
  | a + 1 => RLE.mono (RLE.trans (by cse) (q_d2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s10 s11 a)) (by omega)

theorem q_d3 (s0 s1 s2 s3 s4 s5 s6 s8 s9 s10 s11 : List Bool) : ∀ a : ℕ,
    RLE κ (.run .d3 ![s0, s1, s2, s3, s4, s5, s6, rep a, s8, s9, s10, s11])
      (.run .d4 ![s0, s1, s2, s3, s4, s5, s6, [], s8, s9, s10, s11]) (a + 1)
  | 0 => by cse
  | a + 1 => RLE.mono (RLE.trans (by cse) (q_d3 s0 s1 s2 s3 s4 s5 s6 s8 s9 s10 s11 a)) (by omega)

theorem q_d4 (s0 s1 s2 s3 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ a : ℕ,
    RLE κ (.run .d4 ![s0, s1, s2, s3, s4, s5, rep a, s7, s8, s9, s10, s11])
      (.run .fl ![s0, s1, s2, s3, s4, s5, [], s7, s8, s9, s10, s11]) (a + 1)
  | 0 => by cse
  | a + 1 => RLE.mono (RLE.trans (by cse) (q_d4 s0 s1 s2 s3 s4 s5 s7 s8 s9 s10 s11 a)) (by omega)

theorem q_fl : ∀ (o u : List Bool),
    RLE κ (.run .fl ![[], [], [], [], [], [], [], [], [], [], o, u])
      (.done (Function.update (fun _ => []) 11 (o.reverse ++ u))) (o.length + 1)
  | [], u => by
    apply RLE.single
    simp [step, popS, specE]
    funext k; fin_cases k <;> simp
  | b :: o, u => by
    refine RLE.mono ((RLE.trans (b := .run .fl ![[], [], [], [], [], [], [], [], [], [], o, b :: u]) (by cse)
      (q_fl o (b :: u))).cast (by simp)) (by simp <;> omega)

end MCBE
