import Closure.MinUncutBOutMachine
import Closure.MinUncutBIface

/-!
# O155 reader B, Min-UnCut output bridge: `MinUncutB.outConv : MinUncutB.MUOutB`

`MinUncutBOut.outF` (the stack machine of `OutMachine.lean`, time `50 |w| + 41` on every word) sends the frozen
`MinUncut.Output.bits G` to reader B's `encGraph (toB G) ++ encNat G.threshold`. Proved by following the machine's
run phase by phase (adapted from reader B's Max-Cut converter, `runs/2026-12-04T1428Z/O/maxcutB/Conv.lean`).
-/

open StackMachine OAI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MinUncutBOut

def Reach (c c' : Cfg (Fin 12) CQ) : Prop := ∃ t, Runs spec c c' t

theorem Reach.trans {a b c : Cfg (Fin 12) CQ} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, h1.trans h2⟩

theorem Reach.refl (a : Cfg (Fin 12) CQ) : Reach a a := ⟨0, Runs.refl _ _⟩

theorem Reach.single {a b : Cfg (Fin 12) CQ} (h : step spec a = some b) : Reach a b := ⟨1, Runs.single h⟩

macro "cmu" : tactic => `(tactic| (
  apply MinUncutBOut.Reach.single
  simp [step, popS, spec, P, P2, P0, nextDr, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [P, P2, P0])))

abbrev rep (v : ℕ) : List Bool := List.replicate v true

/-- OpenAI's `frame`. -/
def frm : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frm bs

/-- Reader B's `encNat` on a bit list. -/
def encB (bs : List Bool) : List Bool := (bs.flatMap fun b => [b, b]) ++ [true, false]

/-! ## Phase 1: the frame of `n` -/

theorem ph_n : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool),
    Reach (.run .fA ![frm bs ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .fl0 ![s0, bs.reverse ++ s1, s2, s3, s4, s5, s6, s7, s8, s9, (encB bs).reverse ++ s10, s11])
  | [], s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by
    simp only [frm, encB]
    cmu
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by
    have h1 : Reach (.run .fA ![frm (b :: bs) ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
        (.run .fA ![frm bs ++ s0, b :: s1, s2, s3, s4, s5, s6, s7, s8, s9, b :: b :: s10, s11]) := by
      simp only [frm, List.cons_append]
      refine Reach.trans
        (b := .run .fB ![b :: (frm bs ++ s0), s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]) ?_ ?_
      · cmu
      · cmu
    refine h1.trans ((ph_n bs s0 (b :: s1) s2 s3 s4 s5 s6 s7 s8 s9 (b :: b :: s10) s11).trans ?_)
    simp [encB]
    exact Reach.refl _

/-! ## Phase 2: flip the rest -/

theorem ph_flip : ∀ (t s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool),
    Reach (.run .fl0 ![t, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![[], s1, s2, s3, t.reverse ++ s4, s5, s6, s7, s8, s9, s10, s11])
  | [], s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by cmu
  | x :: t, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by
    refine Reach.trans (b := .run .fl0 ![t, s1, s2, s3, x :: s4, s5, s6, s7, s8, s9, s10, s11]) (by cmu) ?_
    simpa using ph_flip t s1 s2 s3 (x :: s4) s5 s6 s7 s8 s9 s10 s11

/-! ## Phase 3: Horner's rule in unary, every tick paid by one entry -/

def horner : ℕ → List Bool → ℕ
  | v, [] => v
  | v, d :: ds => horner (2 * v + d.toNat) ds

def hcost : ℕ → List Bool → ℕ
  | _, [] => 0
  | v, d :: ds => (2 * v + d.toNat) + hcost (2 * v + d.toNat) ds

theorem ph_db (d : Bool) (s0 s1 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ) (l T' m : List Bool),
    l.length = 2 * a →
    Reach (.run (.db d) ![s0, s1, rep a, rep b, l ++ T', m, s6, s7, s8, s9, s10, s11])
      (.run (.ad d) ![s0, s1, [], rep (b + 2 * a), T', l.reverse ++ m, s6, s7, s8, s9, s10, s11])
  | 0, b, l, T', m, hl => by
    have e : l = [] := List.length_eq_zero_iff.1 (by simpa using hl)
    subst e; cmu
  | a + 1, b, l, T', m, hl => by
    match l, hl with
    | x1 :: x2 :: l', hl =>
      have h := ph_db d s0 s1 s6 s7 s8 s9 s10 s11 a (b + 2) l' T' (x2 :: x1 :: m) (by simp at hl; omega)
      refine Reach.trans (b := .run (.db d) ![s0, s1, rep a, rep (b + 2), l' ++ T', x2 :: x1 :: m, s6, s7, s8,
        s9, s10, s11]) ?_ ?_
      · refine Reach.trans (b := .run (.p1 d) ![s0, s1, rep a, rep b, x1 :: x2 :: l' ++ T', m, s6, s7, s8,
          s9, s10, s11]) (by cmu) ?_
        refine Reach.trans (b := .run (.p2 d) ![s0, s1, rep a, rep (b + 1), x2 :: l' ++ T', x1 :: m, s6, s7,
          s8, s9, s10, s11]) (by cmu) ?_
        cmu
      · rw [show b + 2 * (a + 1) = b + 2 + 2 * a by ring]; simpa using h

theorem ph_cb (s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    Reach (.run .cb ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![s0, s1, rep (a + b), [], s4, s5, s6, s7, s8, s9, s10, s11])
  | a, 0 => by cmu
  | a, b + 1 => by
    refine Reach.trans (b := .run .cb ![s0, s1, rep (a + 1), rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (by cmu) ?_
    rw [show a + (b + 1) = a + 1 + b by omega]; exact ph_cb s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 (a + 1) b

theorem ph_h (s0 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (ds : List Bool) (v : ℕ) (l T' m : List Bool),
    l.length = hcost v ds →
    Reach (.run .hR ![s0, ds, rep v, [], l ++ T', m, s6, s7, s8, s9, s10, s11])
      (.run .mv ![s0, [], rep (horner v ds), [], T', l.reverse ++ m, s6, s7, s8, s9, s10, s11])
  | [], v, l, T', m, hl => by
    have e : l = [] := List.length_eq_zero_iff.1 (by simpa [hcost] using hl)
    subst e; simp [horner]; cmu
  | d :: ds, v, l, T', m, hl => by
    simp only [hcost] at hl
    obtain ⟨l1, l2, rfl, h1⟩ : ∃ l1 l2, l = l1 ++ l2 ∧ l1.length = 2 * v :=
      ⟨l.take (2 * v), l.drop (2 * v), by simp, by simp; omega⟩
    have hl2 : l2.length = d.toNat + hcost (2 * v + d.toNat) ds := by simp at hl; omega
    have hdb := ph_db d s0 ds s6 s7 s8 s9 s10 s11 v 0 l1 (l2 ++ T') m h1
    refine Reach.trans (b := .run (.db d) ![s0, ds, rep v, [], l1 ++ l2 ++ T', m, s6, s7, s8, s9, s10, s11])
      (by cmu) ?_
    rw [List.append_assoc]
    refine Reach.trans (by simpa using hdb) ?_
    cases d with
    | false =>
      have hl2' : l2.length = hcost (2 * v) ds := by simpa using hl2
      refine Reach.trans (b := .run .cb ![s0, ds, [], rep (2 * v), l2 ++ T', l1.reverse ++ m, s6, s7, s8, s9,
        s10, s11]) (by cmu) ?_
      refine Reach.trans (ph_cb s0 ds _ _ s6 s7 s8 s9 s10 s11 0 (2 * v)) ?_
      have := ph_h s0 s6 s7 s8 s9 s10 s11 ds (2 * v) l2 T' (l1.reverse ++ m) hl2'
      simpa [horner] using this
    | true =>
      match l2, hl2 with
      | [], hl2 => simp at hl2; omega
      | x :: l3, hl2 =>
        have hl3 : l3.length = hcost (2 * v + 1) ds := by simp at hl2; omega
        refine Reach.trans (b := .run .cb ![s0, ds, [], rep (2 * v + 1), l3 ++ T', x :: (l1.reverse ++ m), s6,
          s7, s8, s9, s10, s11]) (by cmu) ?_
        refine Reach.trans (ph_cb s0 ds _ _ s6 s7 s8 s9 s10 s11 0 (2 * v + 1)) ?_
        have := ph_h s0 s6 s7 s8 s9 s10 s11 ds (2 * v + 1) l3 T' (x :: (l1.reverse ++ m)) hl3
        simpa [horner] using this

/-! ## Phase 4: the rest to `T2`; copy `n` into `X` and `Y` -/

theorem ph_mv (s0 s1 s2 s3 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (T m : List Bool),
    Reach (.run .mv ![s0, s1, s2, s3, T, m, s6, s7, s8, s9, s10, s11])
      (.run .cp ![s0, s1, s2, s3, [], T.reverse ++ m, s6, s7, s8, s9, s10, s11])
  | [], m => by cmu
  | x :: T, m => by
    refine Reach.trans (b := .run .mv ![s0, s1, s2, s3, T, x :: m, s6, s7, s8, s9, s10, s11]) (by cmu) ?_
    simpa using ph_mv s0 s1 s2 s3 s6 s7 s8 s9 s10 s11 T (x :: m)

theorem ph_cp (s0 s1 s3 s4 s5 s6 s7 s10 s11 : List Bool) : ∀ (a x y : ℕ),
    Reach (.run .cp ![s0, s1, rep a, s3, s4, s5, s6, s7, rep x, rep y, s10, s11])
      (.run .rc ![s0, s1, [], s3, s4, s5, true :: s6, s7, rep (x + a), rep (y + a), s10, s11])
  | 0, x, y => by cmu
  | a + 1, x, y => by
    refine Reach.trans (b := .run .cp ![s0, s1, rep a, s3, s4, s5, s6, s7, rep (x + 1), rep (y + 1), s10, s11])
      (by cmu) ?_
    rw [show x + (a + 1) = x + 1 + a by omega, show y + (a + 1) = y + 1 + a by omega]
    exact ph_cp s0 s1 s3 s4 s5 s6 s7 s10 s11 a (x + 1) (y + 1)

/-! ## Phase 5: the rows -/

theorem ph_ent (s0 s1 s2 s4 s9 s11 rest : List Bool) :
    ∀ (xs : List Bool) (x : Bool) (b k k' : ℕ) (o : List Bool),
    Reach (.run .e2 ![s0, s1, s2, rep b, s4, (x :: xs) ++ rest, rep k, rep k', rep xs.length, s9, o, s11])
      (.run .rb ![s0, s1, s2, rep (b + xs.length), s4, rest, rep (k - (xs.length + 1)),
        rep (k' + min k (xs.length + 1)), [], s9, ((x :: xs).drop k).reverse ++ o, s11])
  | [], x, b, k, k', o => by
    cases k with
    | zero =>
      refine Reach.trans (b := .run (.e3 x) ![s0, s1, s2, rep b, s4, rest, [], rep k', [], s9, o, s11])
        (by cmu) ?_
      refine Reach.trans (b := .run .e ![s0, s1, s2, rep b, s4, rest, [], rep k', [], s9, x :: o, s11])
        (by cmu) ?_
      cmu
    | succ k =>
      refine Reach.trans (b := .run (.e3 x) ![s0, s1, s2, rep b, s4, rest, rep (k + 1), rep k', [], s9, o, s11])
        (by cmu) ?_
      refine Reach.trans (b := .run .e ![s0, s1, s2, rep b, s4, rest, rep k, rep (k' + 1), [], s9, o, s11])
        (by cmu) ?_
      cmu
  | y :: ys, x, b, k, k', o => by
    cases k with
    | zero =>
      have h := ph_ent s0 s1 s2 s4 s9 s11 rest ys y (b + 1) 0 k' (x :: o)
      refine Reach.trans (b := .run (.e3 x) ![s0, s1, s2, rep b, s4, y :: ys ++ rest, [], rep k',
        rep (ys.length + 1), s9, o, s11]) (by cmu) ?_
      refine Reach.trans (b := .run .e ![s0, s1, s2, rep b, s4, y :: ys ++ rest, [], rep k',
        rep (ys.length + 1), s9, x :: o, s11]) (by cmu) ?_
      refine Reach.trans (b := .run .e2 ![s0, s1, s2, rep (b + 1), s4, y :: ys ++ rest, [], rep k',
        rep ys.length, s9, x :: o, s11]) (by cmu) ?_
      convert h using 2
      all_goals (try simp)
      all_goals omega
    | succ k =>
      have h := ph_ent s0 s1 s2 s4 s9 s11 rest ys y (b + 1) k (k' + 1) o
      refine Reach.trans (b := .run (.e3 x) ![s0, s1, s2, rep b, s4, y :: ys ++ rest, rep (k + 1), rep k',
        rep (ys.length + 1), s9, o, s11]) (by cmu) ?_
      refine Reach.trans (b := .run .e ![s0, s1, s2, rep b, s4, y :: ys ++ rest, rep k, rep (k' + 1),
        rep (ys.length + 1), s9, o, s11]) (by cmu) ?_
      refine Reach.trans (b := .run .e2 ![s0, s1, s2, rep (b + 1), s4, y :: ys ++ rest, rep k, rep (k' + 1),
        rep ys.length, s9, o, s11]) (by cmu) ?_
      convert h using 2
      all_goals (try simp)
      all_goals omega

theorem ph_rb (s0 s1 s2 s4 s5 s6 s7 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    Reach (.run .rb ![s0, s1, s2, rep b, s4, s5, s6, s7, rep a, s9, s10, s11])
      (.run .ri ![s0, s1, s2, [], s4, s5, s6, s7, rep (a + b), s9, s10, s11])
  | a, 0 => by cmu
  | a, b + 1 => by
    refine Reach.trans (b := .run .rb ![s0, s1, s2, rep b, s4, s5, s6, s7, rep (a + 1), s9, s10, s11])
      (by cmu) ?_
    rw [show a + (b + 1) = a + 1 + b by omega]; exact ph_rb s0 s1 s2 s4 s5 s6 s7 s9 s10 s11 (a + 1) b

theorem ph_ri (s0 s1 s2 s3 s4 s5 s8 s9 s10 s11 : List Bool) : ∀ (k k' : ℕ),
    Reach (.run .ri ![s0, s1, s2, s3, s4, s5, rep k, rep k', s8, s9, s10, s11])
      (.run .rc ![s0, s1, s2, s3, s4, s5, rep (k + k' + 1), [], s8, s9, s10, s11])
  | k, 0 => by cmu
  | k, k' + 1 => by
    refine Reach.trans (b := .run .ri ![s0, s1, s2, s3, s4, s5, rep (k + 1), rep k', s8, s9, s10, s11])
      (by cmu) ?_
    rw [show k + (k' + 1) + 1 = k + 1 + k' + 1 by omega]; exact ph_ri s0 s1 s2 s3 s4 s5 s8 s9 s10 s11 (k + 1) k'

theorem ph_row (s0 s1 s2 s4 s11 rest : List Bool) (m : ℕ) (row : List Bool) (hr : row.length = m + 1)
    (i y : ℕ) (hi : i ≤ m + 1) (o : List Bool) :
    Reach (.run .rc ![s0, s1, s2, [], s4, row ++ rest, rep i, [], rep (m + 1), rep (y + 1), o, s11])
      (.run .rc ![s0, s1, s2, [], s4, rest, rep (i + 1), [], rep (m + 1), rep y, (row.drop i).reverse ++ o,
        s11]) := by
  match row, hr with
  | x :: xs, hr =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    subst hr
    refine Reach.trans (b := .run .rs ![s0, s1, s2, [], s4, x :: xs ++ rest, rep i, [], rep (xs.length + 1),
      rep y, o, s11]) (by cmu) ?_
    refine Reach.trans (b := .run .e2 ![s0, s1, s2, rep 1, s4, x :: xs ++ rest, rep i, rep 0, rep xs.length,
      rep y, o, s11]) (by cmu) ?_
    refine Reach.trans (ph_ent s0 s1 s2 s4 (rep y) s11 rest xs x 1 i 0 o) ?_
    refine Reach.trans (ph_rb s0 s1 s2 s4 rest _ _ (rep y) _ s11 0 _) ?_
    refine Reach.trans (ph_ri s0 s1 s2 [] s4 rest _ (rep y) _ s11 _ _) ?_
    have e1 : i - (xs.length + 1) + (0 + min i (xs.length + 1)) + 1 = i + 1 := by omega
    rw [e1, show 0 + (1 + xs.length) = xs.length + 1 by omega]
    exact Reach.refl _

def emitRows : ℕ → List (List Bool) → List Bool
  | _, [] => []
  | i, r :: L => r.drop i ++ emitRows (i + 1) L

theorem ph_rows (s0 s1 s2 s4 s11 rest : List Bool) (n : ℕ) :
    ∀ (L : List (List Bool)) (i y : ℕ) (o : List Bool),
    (∀ r ∈ L, r.length = n) → 1 ≤ i → i + L.length ≤ n + 1 →
    Reach (.run .rc ![s0, s1, s2, [], s4, L.flatten ++ rest, rep i, [], rep n, rep (L.length + y), o, s11])
      (.run .rc ![s0, s1, s2, [], s4, rest, rep (i + L.length), [], rep n, rep y, (emitRows i L).reverse ++ o,
        s11])
  | [], i, y, o, _, _, _ => by simpa [emitRows] using Reach.refl _
  | r :: L, i, y, o, hL, h1, hi => by
    simp only [List.length_cons] at hi
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [List.flatten_cons, List.append_assoc]
    have hrow := ph_row s0 s1 s2 s4 s11 (L.flatten ++ rest) m r (hL r (by simp)) i (L.length + y)
      (by omega) o
    rw [show (r :: L).length + y = L.length + y + 1 by simp; omega]
    refine Reach.trans hrow ?_
    have := ph_rows s0 s1 s2 s4 s11 rest (m + 1) L (i + 1) y ((List.drop i r).reverse ++ o)
      (fun r hr => hL r (by simp [hr])) (by omega) (by omega)
    simpa [emitRows, Nat.add_assoc, Nat.add_comm 1] using this

/-! ## Phase 6: the threshold -/

theorem ph_t : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool),
    Reach (.run .tA ![s0, s1, s2, s3, s4, frm bs ++ s5, s6, s7, s8, s9, s10, s11])
      (.run (.dr 0) ![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, (encB bs).reverse ++ s10, s11])
  | [], s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by
    simp only [frm, encB]
    cmu
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by
    have h1 : Reach (.run .tA ![s0, s1, s2, s3, s4, frm (b :: bs) ++ s5, s6, s7, s8, s9, s10, s11])
        (.run .tA ![s0, s1, s2, s3, s4, frm bs ++ s5, s6, s7, s8, s9, b :: b :: s10, s11]) := by
      simp only [frm, List.cons_append]
      refine Reach.trans
        (b := .run .tB ![s0, s1, s2, s3, s4, b :: (frm bs ++ s5), s6, s7, s8, s9, s10, s11]) ?_ ?_
      · cmu
      · cmu
    refine h1.trans ((ph_t bs s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 (b :: b :: s10) s11).trans ?_)
    simp [encB]
    exact Reach.refl _

end MinUncutBOut

namespace MinUncutBOut

/-! ## Drain and flush -/

theorem dr_pop (j : Fin 10) : ∀ (l : List Bool) (S : Fin 12 → List Bool), S ⟨j.val, by omega⟩ = l →
    Reach (.run (.dr j) S) (.run (nextDr j) (Function.update S ⟨j.val, by omega⟩ []))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.head?_nil, List.tail_nil, Option.some.injEq, Cfg.run.injEq]
    constructor <;> (try trivial) <;> (funext k; simp [P0])
  | b :: l, S, h => by
    refine Reach.trans (b := .run (.dr j) (Function.update S ⟨j.val, by omega⟩ l)) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq]
      constructor <;> (try trivial) <;> (funext k; simp [P0])
    · have := dr_pop j l (Function.update S ⟨j.val, by omega⟩ l) (by simp)
      simpa using this

theorem drain_from : ∀ (r : ℕ) (j : ℕ) (hj : j < 10), j + r = 9 → ∀ S : Fin 12 → List Bool,
    (∀ k : Fin 12, k.val < j → S k = []) →
    Reach (.run (.dr ⟨j, hj⟩) S) (.run .fl (fun k => if k.val < 10 then [] else S k))
  | r, j, hj, hr, S, hS => by
    refine Reach.trans (dr_pop ⟨j, hj⟩ _ S rfl) ?_
    by_cases h : j + 1 < 10
    · have e : nextDr ⟨j, hj⟩ = .dr ⟨j + 1, h⟩ := by simp [nextDr, h]
      rw [e]
      have := drain_from (r - 1) (j + 1) h (by omega) (Function.update S ⟨j, by omega⟩ []) (by
        intro k hk
        by_cases hk' : k.val = j
        · rw [show k = ⟨j, by omega⟩ from Fin.ext hk']; simp
        · rw [Function.update_of_ne (fun e => hk' (by rw [e]))]; exact hS k (by omega))
      convert this using 2
      funext k; by_cases hk : k.val < 10
      · simp [hk]
      · have : k ≠ ⟨j, by omega⟩ := fun e => by rw [e] at hk; simp at hk; omega
        simp [hk, Function.update_of_ne this]
    · have e : nextDr ⟨j, hj⟩ = .fl := by simp [nextDr, h]
      rw [e]
      convert Reach.refl _ using 2
      funext k; by_cases hk : k.val < 10
      · simp only [hk, if_true]
        by_cases hk' : k.val = j
        · rw [show k = ⟨j, by omega⟩ from Fin.ext hk']; simp
        · rw [Function.update_of_ne (fun e => hk' (by rw [e]))]; exact (hS k (by omega)).symm
      · have : k ≠ ⟨j, by omega⟩ := fun e => by rw [e] at hk; simp at hk; omega
        simp [hk, Function.update_of_ne this]

theorem flush : ∀ (o out : List Bool) (S : Fin 12 → List Bool), (∀ k : Fin 12, k.val < 10 → S k = []) →
    S 10 = o → S 11 = out →
    Reach (.run .fl S) (.done (Function.update (fun _ => []) 11 (o.reverse ++ out)))
  | [], out, S, h0, h8, h9 => by
    apply Reach.single
    simp only [step, popS, spec, h8, List.head?_nil, Option.some.injEq, Cfg.done.injEq]
    funext k
    by_cases hk : k = 11
    · subst hk; simp [h9]
    · rw [Function.update_of_ne hk]
      by_cases hk8 : k = 10
      · subst hk8; simp [h8]
      · rw [Function.update_of_ne hk8]; exact h0 k (by fin_cases k <;> simp_all)
  | b :: o, out, S, h0, h8, h9 => by
    refine Reach.trans (b := .run .fl (fun k => P 11 [b] k ++ Function.update S 10 o k)) ?_ ?_
    · apply Reach.single
      simp [step, popS, spec, h8]
    · have := flush o (b :: out) (fun k => P 11 [b] k ++ Function.update S 10 o k)
        (fun k hk => by
          have h9' : k ≠ 11 := fun e => by subst e; simp at hk
          have h8' : k ≠ 10 := fun e => by subst e; simp at hk
          simp [P, h9', Function.update_of_ne h8', h0 k hk])
        (by simp [P]) (by simp [P, h9])
      simpa using this

/-! ## Arithmetic: Horner on `Nat.bits`, and the payment fits in the table -/

theorem horner_append : ∀ (v : ℕ) (l1 l2 : List Bool), horner v (l1 ++ l2) = horner (horner v l1) l2
  | v, [], l2 => rfl
  | v, d :: l1, l2 => horner_append _ l1 l2

theorem hcost_append : ∀ (v : ℕ) (l1 l2 : List Bool),
    hcost v (l1 ++ l2) = hcost v l1 + hcost (horner v l1) l2
  | v, [], l2 => by simp [hcost, horner]
  | v, d :: l1, l2 => by simp [hcost, horner, hcost_append _ l1 l2]; omega

theorem horner_bits (n : ℕ) : horner 0 n.bits.reverse = n ∧ hcost 0 n.bits.reverse ≤ 2 * n := by
  induction n using Nat.binaryRec with
  | zero => simp [horner, hcost]
  | bit b m ih =>
    by_cases h : m = 0 → b = true
    · rw [Nat.bits_append_bit m b h, List.reverse_cons, horner_append, hcost_append, ih.1]
      simp [horner, hcost, Nat.bit_val]
      omega
    · push Not at h
      obtain ⟨rfl, hb⟩ := h
      simp at hb; subst hb
      simp [horner, hcost]

theorem hcost_le (n : ℕ) : hcost 0 n.bits.reverse ≤ n * n := by
  induction n using Nat.binaryRec with
  | zero => simp [hcost]
  | bit b m ih =>
    by_cases h : m = 0 → b = true
    · rw [Nat.bits_append_bit m b h, List.reverse_cons, hcost_append, (horner_bits m).1]
      have h2 := (horner_bits m).2
      simp only [hcost, Nat.bit_val, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · cases b <;> simp [hcost]
      · nlinarith
    · push Not at h
      obtain ⟨rfl, hb⟩ := h
      simp at hb; subst hb
      simp [hcost]

/-! ## The strict upper triangle -/

def rowOf {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : List Bool := (List.finRange n).map (adj u)

theorem emitRows_eq {n : ℕ} (adj : Fin n → Fin n → Bool) : ∀ (us : List (Fin n)) (i : ℕ),
    (∀ k (h : k < us.length), (us[k]).val + 1 = i + k) →
    emitRows i (us.map (rowOf adj)) = us.flatMap (fun u => (rowOf adj u).drop (u.val + 1))
  | [], i, _ => rfl
  | u :: us, i, h => by
    have hu : u.val + 1 = i := by have := h 0 (by simp); simpa using this
    simp only [List.map_cons, emitRows, List.flatMap_cons, hu]
    rw [emitRows_eq adj us (i + 1) (fun k hk => by
      have := h (k + 1) (by simp; omega); simp at this; omega)]

theorem filter_lt_eq_drop (n : ℕ) (u : Fin n) :
    (List.finRange n).filter (fun j => decide (u < j)) = (List.finRange n).drop (u.val + 1) := by
  rw [← List.take_append_drop (u.val + 1) (List.finRange n), List.filter_append]
  rw [List.filter_eq_nil_iff.2, List.filter_eq_self.2]
  · simp
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    simp [Fin.lt_def] at hk ⊢; omega
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    simp [Fin.lt_def] at hk ⊢; omega

theorem triangle {n : ℕ} (adj : Fin n → Fin n → Bool) :
    emitRows 1 ((List.finRange n).map (rowOf adj)) =
      (ReaderB.pairsLt n).flatMap (fun p => [adj p.1 p.2]) := by
  rw [emitRows_eq adj _ 1 (fun k hk => by simp; omega)]
  simp only [ReaderB.pairsLt, List.flatMap_assoc, List.flatMap_map]
  congr 1; funext u
  rw [filter_lt_eq_drop, rowOf, ← List.map_drop]
  induction ((List.finRange n).drop (u.val + 1)) with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem frame_eq : ∀ l : List Bool, MinUncutGames.BinaryEncoding.frame l = frm l
  | [] => rfl
  | b :: l => by simp [MinUncutGames.BinaryEncoding.frame, frm, frame_eq l]

end MinUncutBOut

namespace MinUncutBOut

/-! ## The whole run on a frozen output -/

set_option maxHeartbeats 2000000 in
theorem run_valid (G : MinUncut.Output) :
    Reach (init G.bits) (.done (Function.update (fun _ => []) 11
      (ReaderB.encGraph (MinUncutB.toB G) ++ ReaderB.encNat G.threshold))) := by
  set n := G.vertices with hn
  set k := G.threshold with hk
  set tab := (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => G.adjacent u v)) with htab
  have hlen : tab.length = n * n := by simp [tab]
  set t := tab ++ frm k.bits with ht
  have e0 : init G.bits =
      .run .fA ![frm n.bits ++ t, [], [], [], [], [], [], [], [], [], [], []] := by
    simp only [init, MinUncut.Output.bits, MinUncutGames.BinaryEncoding.nameBits, frame_eq, List.append_assoc, t,
      tab, n, k]
    congr 1; funext j; fin_cases j <;> rfl
  rw [e0]
  set O0 := (encB n.bits).reverse ++ [] with hO0
  have h1 := ph_n n.bits t [] [] [] [] [] [] [] [] [] [] []
  have h3 := ph_flip t (n.bits.reverse ++ []) [] [] [] [] [] [] [] [] O0 []
  set c := hcost 0 n.bits.reverse with hc
  have hcl : c ≤ t.reverse.length := by
    simp only [List.length_reverse, t, List.length_append, hlen, hc]; have := hcost_le n; omega
  have h4 := ph_h [] [] [] [] [] O0 [] n.bits.reverse 0 (t.reverse.take c) (t.reverse.drop c) []
    (by rw [List.length_take, Nat.min_eq_left hcl])
  rw [(horner_bits n).1] at h4
  have h5 := ph_mv [] [] (rep n) [] [] [] [] [] O0 [] (t.reverse.drop c) ((t.reverse.take c).reverse ++ [])
  have e5 : (t.reverse.drop c).reverse ++ ((t.reverse.take c).reverse ++ []) = t := by
    rw [List.append_nil, ← List.reverse_append, List.take_append_drop, List.reverse_reverse]
  rw [e5] at h5
  have h6 := ph_cp [] [] [] [] t [] [] O0 [] n 0 0
  have h16 := h1.trans (h3.trans ((by simpa using h4 : Reach _ _).trans (h5.trans h6)))
  refine h16.trans ?_
  set L := (List.finRange n).map (rowOf G.adjacent) with hL
  have hLt : L.flatten = tab := by rw [htab, List.flatMap_def]; rfl
  have hLl : L.length = n := by simp [L]
  have h7 := ph_rows [] [] [] [] [] (frm k.bits) n L 1 0 O0
    (fun r hr => by simp [L, rowOf] at hr; obtain ⟨u, rfl⟩ := hr; simp [hn])
    (le_refl 1) (by omega)
  rw [hLt, hLl] at h7
  have h7' : Reach (.run .rc ![[], [], [], [], [], t, [] ++ [true], [], rep (0 + n), rep (0 + n), O0, []])
      (.run .rc ![[], [], [], [], [], frm k.bits, rep (1 + n), [], rep n, rep 0,
        (emitRows 1 L).reverse ++ O0, []]) := by
    simpa [t] using h7
  refine h7'.trans ?_
  set O1 := (emitRows 1 L).reverse ++ O0 with hO1
  refine Reach.trans (b := .run .tA ![[], [], [], [], [], frm k.bits ++ [], rep (1 + n), [], rep n, [], O1, []])
    (by simp only [List.append_nil]; cmu) ?_
  have h8 := ph_t k.bits [] [] [] [] [] [] (rep (1 + n)) [] (rep n) [] O1 []
  refine h8.trans ?_
  set O2 := (encB k.bits).reverse ++ O1 with hO2
  refine (drain_from 9 0 (by norm_num) (by norm_num) _ (fun j hj => by simp at hj)).trans ?_
  have hfl := flush O2 [] (fun j => if j.val < 10 then []
      else (![[], [], [], [], [], [], rep (1 + n), [], rep n, [], O2, []] : Fin 12 → List Bool) j)
    (fun j hj => by simp [hj]) (by simp) (by simp)
  have hw : ReaderB.encGraph (MinUncutB.toB G) ++ ReaderB.encNat G.threshold = O2.reverse ++ [] := by
    simp only [O2, O1, O0, List.reverse_append, List.reverse_reverse, List.append_nil, List.append_assoc]
    rw [hL, triangle]
    simp [ReaderB.encGraph, ReaderB.encNat, encB, MinUncutB.toB, n, k]
  rw [hw]
  exact hfl

end MinUncutBOut

namespace MinUncutB

/-- **The Min-UnCut output converter**: the frozen `Output.bits` of every output to reader B's graph-and-threshold
word of the same graph, by a polynomial-time TM2 machine (time `50 |w| + 41` on every word). -/
noncomputable def outConv : MUOutB where
  F := MinUncutBOut.outF
  spec G := by
    obtain ⟨t, h⟩ := MinUncutBOut.run_valid G
    exact MinUncutBOut.outF_eq _ _ t h
  comp := MinUncutBOut.computable
  fin := MinUncutBOut.computable_finite

end MinUncutB

#print axioms MinUncutB.outConv
