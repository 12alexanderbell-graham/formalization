import Closure.MaxCutBIface
import Closure.MaxCutBConvMachine

/-!
# O155 reader B: the converter `MaxCutB.conv : MaxCutB.Conv`

`MaxCutBConv.outF` (the stack machine of `ConvMachine.lean`, polynomial time on every word) sends the frozen
encoding `G.bits` of every scaled graph to reader B's `encWGraph (toWB G.graph)`. This file proves that by following
the machine's run on `G.bits`, phase by phase.
-/

open StackMachine OAI OAI.OptimalMaxCut MaxCutGames.BinaryEncoding

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MaxCutBConv

def Reach (c c' : Cfg (Fin 10) CQ) : Prop := ∃ t, Runs spec c c' t

theorem Reach.trans {a b c : Cfg (Fin 10) CQ} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, h1.trans h2⟩

theorem Reach.refl (a : Cfg (Fin 10) CQ) : Reach a a := ⟨0, Runs.refl _ _⟩

theorem Reach.single {a b : Cfg (Fin 10) CQ} (h : step spec a = some b) : Reach a b := ⟨1, Runs.single h⟩

macro "cs" : tactic => `(tactic| (
  apply Reach.single
  simp [step, popS, spec, P, P2, P0, nextDr, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [P, P2, P0])))

abbrev rep (v : ℕ) : List Bool := List.replicate v true

/-! ## Phase 1: the frame of `n` -/

def encB (bs : List Bool) : List Bool := (bs.flatMap fun b => [b, b]) ++ [true, false]

theorem ph_n : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool),
    Reach (.run .fA ![frame bs ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9])
      (.run .qA ![s0, bs.reverse ++ s1, s2, s3, s4, s5, s6, s7, (encB bs).reverse ++ s8, s9])
  | [], s0, s1, s2, s3, s4, s5, s6, s7, s8, s9 => by
    simp only [frame, encB]
    cs
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9 => by
    have h1 : Reach (.run .fA ![frame (b :: bs) ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9])
        (.run .fA ![frame bs ++ s0, b :: s1, s2, s3, s4, s5, s6, s7, b :: b :: s8, s9]) := by
      simp only [frame, List.cons_append]
      refine Reach.trans (b := .run .fB ![b :: (frame bs ++ s0), s1, s2, s3, s4, s5, s6, s7, s8, s9]) ?_ ?_
      · cs
      · cs
    refine h1.trans ((ph_n bs s0 (b :: s1) s2 s3 s4 s5 s6 s7 (b :: b :: s8) s9).trans ?_)
    simp [encB]
    exact Reach.refl _

/-! ## Phase 2: skip the frame of `Q`; phase 3: flip the table -/

theorem ph_q : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool),
    Reach (.run .qA ![frame bs ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9])
      (.run .fl0 ![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9])
  | [], s0, s1, s2, s3, s4, s5, s6, s7, s8, s9 => by simp only [frame]; cs
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9 => by
    refine Reach.trans (b := .run .qA ![frame bs ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]) ?_
      (ph_q bs s0 s1 s2 s3 s4 s5 s6 s7 s8 s9)
    simp only [frame, List.cons_append]
    exact Reach.trans (b := .run .qB ![b :: (frame bs ++ s0), s1, s2, s3, s4, s5, s6, s7, s8, s9])
      (by cs) (by cs)

theorem ph_flip : ∀ (t s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool),
    Reach (.run .fl0 ![t, s1, s2, s3, s4, s5, s6, s7, s8, s9])
      (.run .hR ![[], s1, s2, s3, t.reverse ++ s4, s5, s6, s7, s8, s9])
  | [], s1, s2, s3, s4, s5, s6, s7, s8, s9 => by cs
  | x :: t, s1, s2, s3, s4, s5, s6, s7, s8, s9 => by
    refine Reach.trans (b := .run .fl0 ![t, s1, s2, s3, x :: s4, s5, s6, s7, s8, s9]) (by cs) ?_
    simpa using ph_flip t s1 s2 s3 (x :: s4) s5 s6 s7 s8 s9

/-! ## Phase 4: Horner's rule in unary, every tick paid by one table entry -/

def horner : ℕ → List Bool → ℕ
  | v, [] => v
  | v, d :: ds => horner (2 * v + d.toNat) ds

def hcost : ℕ → List Bool → ℕ
  | _, [] => 0
  | v, d :: ds => (2 * v + d.toNat) + hcost (2 * v + d.toNat) ds

theorem ph_db (d : Bool) (s0 s1 s6 s7 s8 s9 : List Bool) : ∀ (a b : ℕ) (l T' m : List Bool),
    l.length = 2 * a →
    Reach (.run (.db d) ![s0, s1, rep a, rep b, l ++ T', m, s6, s7, s8, s9])
      (.run (.ad d) ![s0, s1, [], rep (b + 2 * a), T', l.reverse ++ m, s6, s7, s8, s9])
  | 0, b, l, T', m, hl => by
    have e : l = [] := List.length_eq_zero_iff.1 (by simpa using hl)
    subst e; cs
  | a + 1, b, l, T', m, hl => by
    match l, hl with
    | x1 :: x2 :: l', hl =>
      have h := ph_db d s0 s1 s6 s7 s8 s9 a (b + 2) l' T' (x2 :: x1 :: m) (by simp at hl; omega)
      refine Reach.trans (b := .run (.db d) ![s0, s1, rep a, rep (b + 2), l' ++ T', x2 :: x1 :: m, s6, s7, s8,
        s9]) ?_ ?_
      · refine Reach.trans (b := .run (.p1 d) ![s0, s1, rep a, rep b, x1 :: x2 :: l' ++ T', m, s6, s7, s8,
          s9]) (by cs) ?_
        refine Reach.trans (b := .run (.p2 d) ![s0, s1, rep a, rep (b + 1), x2 :: l' ++ T', x1 :: m, s6, s7,
          s8, s9]) (by cs) ?_
        cs
      · rw [show b + 2 * (a + 1) = b + 2 + 2 * a by ring]; simpa using h

theorem ph_cb (s0 s1 s4 s5 s6 s7 s8 s9 : List Bool) : ∀ (a b : ℕ),
    Reach (.run .cb ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9])
      (.run .hR ![s0, s1, rep (a + b), [], s4, s5, s6, s7, s8, s9])
  | a, 0 => by cs
  | a, b + 1 => by
    refine Reach.trans (b := .run .cb ![s0, s1, rep (a + 1), rep b, s4, s5, s6, s7, s8, s9]) (by cs) ?_
    rw [show a + (b + 1) = a + 1 + b by omega]; exact ph_cb s0 s1 s4 s5 s6 s7 s8 s9 (a + 1) b

theorem ph_h (s0 s6 s7 s8 s9 : List Bool) : ∀ (ds : List Bool) (v : ℕ) (l T' m : List Bool),
    l.length = hcost v ds →
    Reach (.run .hR ![s0, ds, rep v, [], l ++ T', m, s6, s7, s8, s9])
      (.run .mv ![s0, [], rep (horner v ds), [], T', l.reverse ++ m, s6, s7, s8, s9])
  | [], v, l, T', m, hl => by
    have e : l = [] := List.length_eq_zero_iff.1 (by simpa [hcost] using hl)
    subst e; simp [horner]; cs
  | d :: ds, v, l, T', m, hl => by
    simp only [hcost] at hl
    obtain ⟨l1, l2, rfl, h1⟩ : ∃ l1 l2, l = l1 ++ l2 ∧ l1.length = 2 * v :=
      ⟨l.take (2 * v), l.drop (2 * v), by simp, by simp; omega⟩
    have hl2 : l2.length = d.toNat + hcost (2 * v + d.toNat) ds := by simp at hl; omega
    have hdb := ph_db d s0 ds s6 s7 s8 s9 v 0 l1 (l2 ++ T') m h1
    refine Reach.trans (b := .run (.db d) ![s0, ds, rep v, [], l1 ++ l2 ++ T', m, s6, s7, s8, s9])
      (by cs) ?_
    rw [List.append_assoc]
    refine Reach.trans (by simpa using hdb) ?_
    cases d with
    | false =>
      have hl2' : l2.length = hcost (2 * v) ds := by simpa using hl2
      refine Reach.trans (b := .run .cb ![s0, ds, [], rep (2 * v), l2 ++ T', l1.reverse ++ m, s6, s7, s8, s9])
        (by cs) ?_
      refine Reach.trans (ph_cb s0 ds _ _ s6 s7 s8 s9 0 (2 * v)) ?_
      have := ph_h s0 s6 s7 s8 s9 ds (2 * v) l2 T' (l1.reverse ++ m) hl2'
      simpa [horner] using this
    | true =>
      match l2, hl2 with
      | [], hl2 => simp at hl2; omega
      | x :: l3, hl2 =>
        have hl3 : l3.length = hcost (2 * v + 1) ds := by simp at hl2; omega
        refine Reach.trans (b := .run .cb ![s0, ds, [], rep (2 * v + 1), l3 ++ T', x :: (l1.reverse ++ m), s6,
          s7, s8, s9]) (by cs) ?_
        refine Reach.trans (ph_cb s0 ds _ _ s6 s7 s8 s9 0 (2 * v + 1)) ?_
        have := ph_h s0 s6 s7 s8 s9 ds (2 * v + 1) l3 T' (x :: (l1.reverse ++ m)) hl3
        simpa [horner] using this

/-! ## Phase 5: the rest of the table to `T2` -/

theorem ph_mv (s0 s1 s2 s3 s6 s7 s8 s9 : List Bool) : ∀ (T m : List Bool),
    Reach (.run .mv ![s0, s1, s2, s3, T, m, s6, s7, s8, s9])
      (.run .rs ![s0, s1, s2, s3, [], T.reverse ++ m, s6, s7, s8, s9])
  | [], m => by cs
  | x :: T, m => by
    refine Reach.trans (b := .run .mv ![s0, s1, s2, s3, T, x :: m, s6, s7, s8, s9]) (by cs) ?_
    simpa using ph_mv s0 s1 s2 s3 s6 s7 s8 s9 T (x :: m)

/-! ## Phase 6: the rows -/

theorem ph_ent (s0 s1 s4 s9 rest : List Bool) : ∀ (xs : List Bool) (x : Bool) (b k k' : ℕ) (o : List Bool),
    Reach (.run .e2 ![s0, s1, rep xs.length, rep b, s4, (x :: xs) ++ rest, rep k, rep k', o, s9])
      (.run .rb ![s0, s1, [], rep (b + xs.length), s4, rest, rep (k - (xs.length + 1)),
        rep (k' + min k (xs.length + 1)), (((x :: xs).drop k).flatMap eqw).reverse ++ o, s9])
  | [], x, b, k, k', o => by
    cases k with
    | zero =>
      refine Reach.trans (b := .run (.e3 x) ![s0, s1, [], rep b, s4, rest, [], rep k', o, s9]) (by cs) ?_
      refine Reach.trans (b := .run .e ![s0, s1, [], rep b, s4, rest, [], rep k', (eqw x).reverse ++ o, s9])
        (by cs) ?_
      cs
    | succ k =>
      refine Reach.trans (b := .run (.e3 x) ![s0, s1, [], rep b, s4, rest, rep (k + 1), rep k', o, s9])
        (by cs) ?_
      refine Reach.trans (b := .run .e ![s0, s1, [], rep b, s4, rest, rep k, rep (k' + 1), o, s9]) (by cs) ?_
      cs
  | y :: ys, x, b, k, k', o => by
    cases k with
    | zero =>
      have h := ph_ent s0 s1 s4 s9 rest ys y (b + 1) 0 k' ((eqw x).reverse ++ o)
      refine Reach.trans (b := .run (.e3 x) ![s0, s1, rep (ys.length + 1), rep b, s4, y :: ys ++ rest, [],
        rep k', o, s9]) (by cs) ?_
      refine Reach.trans (b := .run .e ![s0, s1, rep (ys.length + 1), rep b, s4, y :: ys ++ rest, [],
        rep k', (eqw x).reverse ++ o, s9]) (by cs) ?_
      refine Reach.trans (b := .run .e2 ![s0, s1, rep ys.length, rep (b + 1), s4, y :: ys ++ rest, [],
        rep k', (eqw x).reverse ++ o, s9]) (by cs) ?_
      convert h using 2
      · rfl
      · simp only [List.length_cons, List.drop_zero, List.flatMap_cons, List.reverse_append, List.append_assoc]
        congr 2 <;> (try simp) <;> omega
    | succ k =>
      have h := ph_ent s0 s1 s4 s9 rest ys y (b + 1) k (k' + 1) o
      refine Reach.trans (b := .run (.e3 x) ![s0, s1, rep (ys.length + 1), rep b, s4, y :: ys ++ rest,
        rep (k + 1), rep k', o, s9]) (by cs) ?_
      refine Reach.trans (b := .run .e ![s0, s1, rep (ys.length + 1), rep b, s4, y :: ys ++ rest, rep k,
        rep (k' + 1), o, s9]) (by cs) ?_
      refine Reach.trans (b := .run .e2 ![s0, s1, rep ys.length, rep (b + 1), s4, y :: ys ++ rest, rep k,
        rep (k' + 1), o, s9]) (by cs) ?_
      convert h using 2
      simp only [List.length_cons, List.drop_succ_cons]
      congr 2 <;> (try simp) <;> omega

theorem ph_rb (s0 s1 s4 s5 s6 s7 s8 s9 : List Bool) : ∀ (a b : ℕ),
    Reach (.run .rb ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9])
      (.run .ri ![s0, s1, rep (a + b), [], s4, s5, s6, s7, s8, s9])
  | a, 0 => by cs
  | a, b + 1 => by
    refine Reach.trans (b := .run .rb ![s0, s1, rep (a + 1), rep b, s4, s5, s6, s7, s8, s9]) (by cs) ?_
    rw [show a + (b + 1) = a + 1 + b by omega]; exact ph_rb s0 s1 s4 s5 s6 s7 s8 s9 (a + 1) b

theorem ph_ri (s0 s1 s2 s3 s4 s5 s8 s9 : List Bool) : ∀ (k k' : ℕ),
    Reach (.run .ri ![s0, s1, s2, s3, s4, s5, rep k, rep k', s8, s9])
      (.run .rs ![s0, s1, s2, s3, s4, s5, rep (k + k' + 1), [], s8, s9])
  | k, 0 => by cs
  | k, k' + 1 => by
    refine Reach.trans (b := .run .ri ![s0, s1, s2, s3, s4, s5, rep (k + 1), rep k', s8, s9]) (by cs) ?_
    rw [show k + (k' + 1) + 1 = k + 1 + k' + 1 by omega]; exact ph_ri s0 s1 s2 s3 s4 s5 s8 s9 (k + 1) k'

theorem ph_row (s0 s1 s4 s9 rest : List Bool) (m : ℕ) (row : List Bool) (hr : row.length = m + 1) (i : ℕ)
    (hi : i ≤ m + 1) (o : List Bool) :
    Reach (.run .rs ![s0, s1, rep (m + 1), [], s4, row ++ rest, rep i, [], o, s9])
      (.run .rs ![s0, s1, rep (m + 1), [], s4, rest, rep (i + 1), [], ((row.drop i).flatMap eqw).reverse ++ o,
        s9]) := by
  match row, hr with
  | x :: xs, hr =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    subst hr
    refine Reach.trans (b := .run .e2 ![s0, s1, rep xs.length, rep 1, s4, x :: xs ++ rest, rep i, rep 0, o,
      s9]) (by cs) ?_
    refine Reach.trans (ph_ent s0 s1 s4 s9 rest xs x 1 i 0 o) ?_
    refine Reach.trans (ph_rb s0 s1 s4 rest _ _ _ s9 0 _) ?_
    refine Reach.trans (ph_ri s0 s1 _ [] s4 rest _ s9 _ _) ?_
    have e1 : i - (xs.length + 1) + (0 + min i (xs.length + 1)) + 1 = i + 1 := by omega
    rw [e1, show 0 + (1 + xs.length) = xs.length + 1 by omega]
    exact Reach.refl _

def emitRows : ℕ → List (List Bool) → List Bool
  | _, [] => []
  | i, r :: L => (r.drop i).flatMap eqw ++ emitRows (i + 1) L

theorem ph_rows (s0 s1 s4 s9 rest : List Bool) (m : ℕ) : ∀ (L : List (List Bool)) (i : ℕ) (o : List Bool),
    (∀ r ∈ L, r.length = m + 1) → i + L.length ≤ m + 1 →
    Reach (.run .rs ![s0, s1, rep (m + 1), [], s4, L.flatten ++ rest, rep i, [], o, s9])
      (.run .rs ![s0, s1, rep (m + 1), [], s4, rest, rep (i + L.length), [], (emitRows i L).reverse ++ o, s9])
  | [], i, o, _, _ => by simpa [emitRows] using Reach.refl _
  | r :: L, i, o, hL, hi => by
    simp only [List.flatten_cons, List.append_assoc]
    refine Reach.trans (ph_row s0 s1 s4 s9 _ m r (hL r (by simp)) i (by simp at hi; omega) o) ?_
    have := ph_rows s0 s1 s4 s9 rest m L (i + 1) ((List.flatMap eqw (List.drop i r)).reverse ++ o) (fun r hr => hL r (by simp [hr])) (by simp at hi; omega)
    simpa [emitRows, Nat.add_assoc, Nat.add_comm 1] using this

/-! ## Drain and flush -/

theorem dr_pop (j : Fin 8) : ∀ (l : List Bool) (S : Fin 10 → List Bool), S ⟨j.val, by omega⟩ = l →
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

theorem drain_from : ∀ (r : ℕ) (j : ℕ) (hj : j < 8), j + r = 7 → ∀ S : Fin 10 → List Bool,
    (∀ k : Fin 10, k.val < j → S k = []) →
    Reach (.run (.dr ⟨j, hj⟩) S) (.run .fl (fun k => if k.val < 8 then [] else S k))
  | r, j, hj, hr, S, hS => by
    refine Reach.trans (dr_pop ⟨j, hj⟩ _ S rfl) ?_
    by_cases h : j + 1 < 8
    · have e : nextDr ⟨j, hj⟩ = .dr ⟨j + 1, h⟩ := by simp [nextDr, h]
      rw [e]
      have := drain_from (r - 1) (j + 1) h (by omega) (Function.update S ⟨j, by omega⟩ []) (by
        intro k hk
        by_cases hk' : k.val = j
        · rw [show k = ⟨j, by omega⟩ from Fin.ext hk']; simp
        · rw [Function.update_of_ne (fun e => hk' (by rw [e]))]; exact hS k (by omega))
      convert this using 2
      funext k; by_cases hk : k.val < 8
      · simp [hk]
      · have : k ≠ ⟨j, by omega⟩ := fun e => by rw [e] at hk; simp at hk; omega
        simp [hk, Function.update_of_ne this]
    · have e : nextDr ⟨j, hj⟩ = .fl := by simp [nextDr, h]
      rw [e]
      convert Reach.refl _ using 2
      funext k; by_cases hk : k.val < 8
      · simp only [hk, if_true]
        by_cases hk' : k.val = j
        · rw [show k = ⟨j, by omega⟩ from Fin.ext hk']; simp
        · rw [Function.update_of_ne (fun e => hk' (by rw [e]))]; exact (hS k (by omega)).symm
      · have : k ≠ ⟨j, by omega⟩ := fun e => by rw [e] at hk; simp at hk; omega
        simp [hk, Function.update_of_ne this]

theorem flush : ∀ (o out : List Bool) (S : Fin 10 → List Bool), (∀ k : Fin 10, k.val < 8 → S k = []) →
    S 8 = o → S 9 = out →
    Reach (.run .fl S) (.done (Function.update (fun _ => []) 9 (o.reverse ++ out)))
  | [], out, S, h0, h8, h9 => by
    apply Reach.single
    simp only [step, popS, spec, h8, List.head?_nil, Option.some.injEq, Cfg.done.injEq]
    funext k
    by_cases hk : k = 9
    · subst hk; simp [h9]
    · rw [Function.update_of_ne hk]
      by_cases hk8 : k = 8
      · subst hk8; simp [h8]
      · rw [Function.update_of_ne hk8]; exact h0 k (by fin_cases k <;> simp_all)
  | b :: o, out, S, h0, h8, h9 => by
    refine Reach.trans (b := .run .fl (fun k => P 9 [b] k ++ Function.update S 8 o k)) ?_ ?_
    · apply Reach.single
      simp [step, popS, spec, h8]
    · have := flush o (b :: out) (fun k => P 9 [b] k ++ Function.update S 8 o k)
        (fun k hk => by
          have h9' : k ≠ 9 := fun e => by subst e; simp at hk
          have h8' : k ≠ 8 := fun e => by subst e; simp at hk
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

/-! ## The triangle -/

def rowOf {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : List Bool := (List.finRange n).map (adj u)

theorem emitRows_eq {n : ℕ} (adj : Fin n → Fin n → Bool) : ∀ (us : List (Fin n)) (i : ℕ),
    (∀ k (h : k < us.length), (us[k]).val = i + k) →
    emitRows i (us.map (rowOf adj)) = us.flatMap (fun u => ((rowOf adj u).drop u.val).flatMap eqw)
  | [], i, _ => rfl
  | u :: us, i, h => by
    have hu : u.val = i := by have := h 0 (by simp); simpa using this
    simp only [List.map_cons, emitRows, List.flatMap_cons, hu]
    rw [emitRows_eq adj us (i + 1) (fun k hk => by
      have := h (k + 1) (by simp; omega); simp at this; omega)]

theorem filter_le_eq_drop (n : ℕ) (u : Fin n) :
    (List.finRange n).filter (fun j => decide (u ≤ j)) = (List.finRange n).drop u.val := by
  rw [← List.take_append_drop u.val (List.finRange n), List.filter_append]
  rw [List.filter_eq_nil_iff.2, List.filter_eq_self.2]
  · simp
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    simp [Fin.le_def]
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    simp [Fin.le_def] at hk ⊢; omega

theorem encQ_w (x : Bool) : ReaderB.encQ (if x then (1 : ℚ) else 0) = eqw x := by
  cases x <;> simp [ReaderB.encQ, ReaderB.encNat, eqw]

theorem triangle (G : Graph) :
    emitRows 0 ((List.finRange G.vertices).map (rowOf G.adj)) =
      (ReaderB.pairsLe G.vertices).flatMap
        (fun p => ReaderB.encQ ((MaxCutB.toWB G).w p.1 p.2)) := by
  rw [emitRows_eq G.adj _ 0 (fun k hk => by simp)]
  simp only [ReaderB.pairsLe, List.flatMap_assoc, List.flatMap_map, MaxCutB.toWB]
  congr 1; funext u
  rw [filter_le_eq_drop, rowOf, ← List.map_drop, List.flatMap_map]
  congr 1; funext j
  exact (encQ_w _).symm

/-! ## The whole run on a frozen output -/

set_option maxHeartbeats 1000000 in
theorem run_valid (G : ScaledGraph) :
    Reach (init G.bits) (.done (Function.update (fun _ => []) 9 (ReaderB.encWGraph (MaxCutB.toWB G.graph)))) := by
  set n := G.graph.vertices with hn
  set tab := (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => G.graph.adj u v)) with htab
  have hlen : tab.length = n * n := by simp [tab]
  have e0 : init G.bits = .run .fA ![frame n.bits ++ (frame G.scale.bits ++ tab), [], [], [], [], [], [], [], [], []] := by
    simp only [init, ScaledGraph.bits, nameBits, List.append_assoc]
    congr 1; funext k; fin_cases k <;> rfl
  rw [e0]
  have h1 := ph_n n.bits (frame G.scale.bits ++ tab) [] [] [] [] [] [] [] [] []
  have h2 := ph_q G.scale.bits tab (n.bits.reverse ++ []) [] [] [] [] [] [] ((encB n.bits).reverse ++ []) []
  have h3 := ph_flip tab (n.bits.reverse ++ []) [] [] [] [] [] [] ((encB n.bits).reverse ++ []) []
  set c := hcost 0 n.bits.reverse with hc
  have hcl : c ≤ tab.reverse.length := by simp only [List.length_reverse, hlen, hc]; exact hcost_le n
  have h4 := ph_h [] [] [] ((encB n.bits).reverse ++ []) [] n.bits.reverse 0 (tab.reverse.take c)
    (tab.reverse.drop c) [] (by rw [List.length_take, Nat.min_eq_left hcl])
  rw [(horner_bits n).1] at h4
  have h5 := ph_mv [] [] (rep n) [] [] [] ((encB n.bits).reverse ++ []) [] (tab.reverse.drop c)
    ((tab.reverse.take c).reverse ++ [])
  have e5 : (tab.reverse.drop c).reverse ++ ((tab.reverse.take c).reverse ++ []) = tab := by
    rw [List.append_nil, ← List.reverse_append, List.take_append_drop, List.reverse_reverse]
  rw [e5] at h5
  have h15 := h1.trans (h2.trans (h3.trans ((by simpa using h4 : Reach _ _).trans h5)))
  refine h15.trans ?_
  -- the rows, then drain and flush
  have hfin : ∀ o : List Bool, Reach (.run (.dr 0) ![[], [], rep n, [], [], [], [], [], o, []])
      (.done (Function.update (fun _ => []) 9 o.reverse)) ∧
      ∀ a b i : ℕ, Reach (.run (.dr 0) ![[], [], rep a, rep b, [], [], rep i, [], o, []])
        (.done (Function.update (fun _ => []) 9 o.reverse)) := by
    intro o
    have key : ∀ S : Fin 10 → List Bool, S 8 = o → S 9 = [] →
        Reach (.run (.dr 0) S) (.done (Function.update (fun _ => []) 9 o.reverse)) := by
      intro S h8 h9
      refine (drain_from 7 0 (by norm_num) (by norm_num) S (fun k hk => by simp at hk)).trans ?_
      have := flush o [] (fun k => if k.val < 8 then [] else S k) (fun k hk => by simp [hk])
        (by simp [h8]) (by simp [h9])
      simpa using this
    exact ⟨key _ rfl rfl, fun a b i => key _ rfl rfl⟩
  by_cases hm : n = 0
  · -- no vertices: the table is empty, `A` is empty
    have hnil : List.finRange n = [] := List.eq_nil_of_length_eq_zero (by simp [hm])
    have ht : tab = [] := by simp [tab, hnil]
    rw [ht]
    refine Reach.trans (b := .run (.dr 0) ![[], [], rep n, [], [], [], [], [], (encB n.bits).reverse ++ [], []])
      (by rw [hm]; cs) ?_
    have hnil' : List.finRange G.graph.vertices = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_finRange, ← hn]; exact hm)
    have hw : ReaderB.encWGraph (MaxCutB.toWB G.graph) = encB n.bits := by
      simp only [ReaderB.encWGraph, ReaderB.pairsLe, MaxCutB.toWB, hnil', List.flatMap_nil, List.append_nil,
        ReaderB.encNat, encB]
      rfl
    rw [hw]
    have := (hfin ((encB n.bits).reverse ++ [])).1
    simp only [List.append_nil] at this ⊢; rw [List.reverse_reverse] at this; exact this
  · -- `m + 1` vertices: `m + 1` rows
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set L := (List.finRange n).map (rowOf G.graph.adj) with hL
    have hLt : L.flatten ++ [] = tab := by rw [List.append_nil, htab, List.flatMap_def]; rfl
    have hr := ph_rows [] [] [] [] [] m L 0 ((encB n.bits).reverse ++ [])
      (fun r hr => by simp [L, rowOf] at hr; obtain ⟨u, rfl⟩ := hr; simp; rw [← hn]; exact hm)
      (by simp only [L, List.length_map, List.length_finRange]; omega)
    rw [hLt] at hr
    have hA : rep n = rep (m + 1) := by rw [hm]
    rw [hA]
    refine hr.trans ?_
    refine Reach.trans (b := .run .e2 ![[], [], rep m, rep 1, [], [], rep (0 + L.length), [],
      (emitRows 0 L).reverse ++ ((encB n.bits).reverse ++ []), []]) (by cs) ?_
    refine Reach.trans (b := .run (.dr 0) ![[], [], rep m, rep 1, [], [], rep (0 + L.length), [],
      (emitRows 0 L).reverse ++ ((encB n.bits).reverse ++ []), []]) (by cs) ?_
    have hw : ReaderB.encWGraph (MaxCutB.toWB G.graph) = encB n.bits ++ emitRows 0 L := by
      rw [hL, triangle]
      simp [ReaderB.encWGraph, MaxCutB.toWB, ReaderB.encNat, encB, ← hn]
    rw [hw]
    have := (hfin ((emitRows 0 L).reverse ++ ((encB n.bits).reverse ++ []))).2 m 1 (0 + L.length)
    simp only [List.append_nil] at this ⊢
    rw [show ((emitRows 0 L).reverse ++ (encB n.bits).reverse).reverse = encB n.bits ++ emitRows 0 L by
      simp] at this
    exact this

end MaxCutBConv

namespace MaxCutB

/-- **The converter**: the frozen encoding of every scaled graph to reader B's encoding of the same graph, by a
polynomial-time TM2 machine (time `40 |w| + 31` on every word). -/
noncomputable def conv : Conv where
  F := MaxCutBConv.outF
  spec G := by
    obtain ⟨t, h⟩ := MaxCutBConv.run_valid G
    exact MaxCutBConv.outF_eq _ _ t h
  comp := MaxCutBConv.computable
  fin := MaxCutBConv.computable_finite

end MaxCutB

#print axioms MaxCutB.conv
