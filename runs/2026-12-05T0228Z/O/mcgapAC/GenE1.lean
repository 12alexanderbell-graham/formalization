import Closure.MCBGen5
import Closure.MCEIface

/-!
# O155 readers A and C, `reading_maxcut_gap`: the edge-list generator as a stack machine (run 2026-12-05T0228Z)

Same front phases as reader B's generator (`MCB.spec`, `Gen1.lean`: frames of `n` and `s`, Horner in unary, the table
counted (`E = count/2`), `M = max s E`, `P = s - E`), then the edge-list emission of `MCB.streamE c`:
`tk (n+1)`, `tk M` if `c`, row `u`: skip `u+1` entries, for each further entry `v` with bit `true` the entry
`entry c M u v` (copies of `U` (stack 6, `u`), `C` (stack 1, `v`), `M` (stack 7) through the scratch stack 2), then
`P` loops `entry c M n n` (two copies of `N`, stack 4), then `lits [false]` if not `c`; drain; flush.
Stacks: 0 table, 1 `C`, 2 scratch, 3 `D`, 4 `N`, 5 rows left, 6 `U`, 7 `M`, 8 `P`, 9 `I` (skip count `u+1`),
10 output reversed, 11 output.
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MCBE

inductive Ret | hdr | row | pad
  deriving DecidableEq

instance : Fintype Ret := ⟨{.hdr, .row, .pad}, by intro x; cases x <;> simp⟩

inductive EQ
  | fA (ph : Bool) | fB (ph : Bool) | hR (ph : Bool) | db (ph d : Bool) | ad (ph d : Bool) | cb (ph : Bool)
  | sp | ct (par : Bool) | bk | pm1 | pm2 | pmA | pmE | h1 | h2
  | em (r : Ret) | emb (r : Ret)
  | r0 | e0 | e1 | es | ee | ent0 | cu | cub | cc | ccb | ent2 | re1 | re2
  | pd0 | pe0 | cn (b : Bool) | cnb (b : Bool) | pe2 | fin0 | d1 | d2 | d3 | d4 | fl
  deriving DecidableEq, Fintype

/-- Reversed `lits [true]` (reader A only), reversed `lits [false] ++ tk 1`, reversed `lits [false]` (reader A). -/
def lt (c : Bool) : List Bool := if c then [] else [true, false]
def mid : List Bool := [false, true, true, true, false, false]
def lf (c : Bool) : List Bool := if c then [] else [false, false]

def specE (c : Bool) : Spec (Fin 12) EQ where
  rd q := match q with
    | .fA _ | .fB _ | .ct _ | .es | .ee => some 0
    | .hR _ | .re1 | .h2 | .cc => some 1
    | .db _ _ | .sp | .pm1 | .pmA | .emb _ | .cub | .ccb | .cnb _ => some 2
    | .ad _ _ | .ent0 | .ent2 | .pe0 | .pe2 | .fin0 => none
    | .cb _ | .bk | .re2 => some 3
    | .h1 | .e0 | .cn _ | .d1 => some 4
    | .r0 => some 5
    | .pm2 | .pmE | .cu | .d4 => some 6
    | .em _ | .d3 => some 7
    | .pd0 => some 8
    | .e1 | .d2 => some 9
    | .fl => some 10
  δ q o := match q, o with
    | .fA ph, some true => some (.fB ph, Pk0)
    | .fA ph, _ => some (.hR ph, Pk0)
    | .fB ph, some b => some (.fA ph, Pk 1 [b])
    | .fB ph, none => some (.hR ph, Pk0)
    | .hR ph, some d => some (.db ph d, Pk0)
    | .hR ph, none => some (if ph then .sp else .ct false, Pk0)
    | .db ph d, some _ => some (.db ph d, Pk 3 [true, true])
    | .db ph d, none => some (.ad ph d, Pk0)
    | .ad ph d, _ => some (.cb ph, if d then Pk 3 [true] else Pk0)
    | .cb ph, some _ => some (.cb ph, Pk 2 [true])
    | .cb ph, none => some (.hR ph, Pk0)
    | .sp, some _ => some (.sp, Pk2 4 [true] 5 [true])
    | .sp, none => some (.fA false, Pk0)
    | .ct par, some x => some (.ct (if x then !par else par), Pk2 3 [x] 6 (if x && par then [true] else []))
    | .ct _, none => some (.bk, Pk0)
    | .bk, some x => some (.bk, Pk 0 [x])
    | .bk, none => some (.pm1, Pk0)
    | .pm1, some _ => some (.pm2, Pk0)
    | .pm1, none => some (.pmE, Pk0)
    | .pm2, some _ => some (.pm1, Pk 7 [true])
    | .pm2, none => some (.pmA, Pk2 7 [true] 8 [true])
    | .pmA, some _ => some (.pmA, Pk2 7 [true] 8 [true])
    | .pmA, none => some (.h1, Pk0)
    | .pmE, some _ => some (.pmE, Pk 7 [true])
    | .pmE, none => some (.h1, Pk0)
    | .h1, some _ => some (.h1, Pk2 1 [true] 10 [true, true])
    | .h1, none => some (.h2, Pk 10 [false, true, true, true])
    | .h2, some _ => some (.h2, Pk 4 [true])
    | .h2, none => some (if c then .em .hdr else .r0, Pk 9 [true])
    | .em r, some _ => some (.em r, Pk2 2 [true] 10 [true, true])
    | .em r, none => some (.emb r, Pk 10 [false, true])
    | .emb r, some _ => some (.emb r, Pk 7 [true])
    | .emb .hdr, none => some (.r0, Pk0)
    | .emb .row, none => some (.e0, Pk 1 [true])
    | .emb .pad, none => some (.pd0, Pk0)
    | .r0, some _ => some (.e0, Pk0)
    | .r0, none => some (.pd0, Pk0)
    | .e0, some _ => some (.e1, Pk0)
    | .e0, none => some (.re1, Pk0)
    | .e1, some _ => some (.es, Pk 3 [true])
    | .e1, none => some (.ee, Pk0)
    | .es, _ => some (.e0, Pk 1 [true])
    | .ee, some true => some (.ent0, Pk0)
    | .ee, _ => some (.e0, Pk 1 [true])
    | .ent0, _ => some (.cu, Pk 10 (lt c))
    | .cu, some _ => some (.cu, Pk2 2 [true] 10 [true, true])
    | .cu, none => some (.cub, Pk 10 [false, true])
    | .cub, some _ => some (.cub, Pk 6 [true])
    | .cub, none => some (.cc, Pk0)
    | .cc, some _ => some (.cc, Pk2 2 [true] 10 [true, true])
    | .cc, none => some (.ccb, Pk 10 [false, true])
    | .ccb, some _ => some (.ccb, Pk 1 [true])
    | .ccb, none => some (.ent2, Pk0)
    | .ent2, _ => some (.em .row, Pk 10 mid)
    | .re1, some _ => some (.re1, Pk 4 [true])
    | .re1, none => some (.re2, Pk0)
    | .re2, some _ => some (.re2, Pk 9 [true])
    | .re2, none => some (.r0, Pk2 9 [true] 6 [true])
    | .pd0, some _ => some (.pe0, Pk0)
    | .pd0, none => some (.fin0, Pk0)
    | .pe0, _ => some (.cn false, Pk 10 (lt c))
    | .cn b, some _ => some (.cn b, Pk2 2 [true] 10 [true, true])
    | .cn b, none => some (.cnb b, Pk 10 [false, true])
    | .cnb b, some _ => some (.cnb b, Pk 4 [true])
    | .cnb b, none => some (if b then .pe2 else .cn true, Pk0)
    | .pe2, _ => some (.em .pad, Pk 10 mid)
    | .fin0, _ => some (.d1, Pk 10 (lf c))
    | .d1, some _ => some (.d1, Pk0)
    | .d1, none => some (.d2, Pk0)
    | .d2, some _ => some (.d2, Pk0)
    | .d2, none => some (.d3, Pk0)
    | .d3, some _ => some (.d3, Pk0)
    | .d3, none => some (.d4, Pk0)
    | .d4, some _ => some (.d4, Pk0)
    | .d4, none => some (.fl, Pk0)
    | .fl, some b => some (.fl, Pk 11 [b])
    | .fl, none => none

def RLE (c : Bool) (a b : Cfg (Fin 12) EQ) (T : ℕ) : Prop := ∃ t ≤ T, Runs (specE c) a b t

variable {κ : Bool}

theorem RLE.trans {a b d : Cfg (Fin 12) EQ} {T₁ T₂ : ℕ} (h1 : RLE κ a b T₁) (h2 : RLE κ b d T₂) :
    RLE κ a d (T₁ + T₂) := by
  obtain ⟨t1, ht1, h1⟩ := h1; obtain ⟨t2, ht2, h2⟩ := h2; exact ⟨_, by omega, h1.trans h2⟩

theorem RLE.refl (a : Cfg (Fin 12) EQ) : RLE κ a a 0 := ⟨0, le_rfl, Runs.refl _ _⟩

theorem RLE.single {a b : Cfg (Fin 12) EQ} (h : step (specE κ) a = some b) : RLE κ a b 1 :=
  ⟨1, le_rfl, Runs.single h⟩

theorem RLE.mono {a b : Cfg (Fin 12) EQ} {T T' : ℕ} (h : RLE κ a b T) (e : T ≤ T') : RLE κ a b T' := by
  obtain ⟨t, ht, h⟩ := h; exact ⟨t, by omega, h⟩

theorem RLE.cast {a b b' : Cfg (Fin 12) EQ} {T : ℕ} (h : RLE κ a b T) (e : b = b') : RLE κ a b' T := e ▸ h

macro "cse" : tactic => `(tactic| (
  apply RLE.single
  simp [step, popS, specE, Pk, Pk2, Pk0, lt, mid, lf, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [Pk, Pk2, Pk0, lt, mid, lf])))

/-! ## Phase 1: a frame, bits pushed on `R` -/

theorem q_frame (ph : Bool) : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool),
    RLE κ (.run (.fA ph) ![frm bs ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.hR ph) ![s0, bs.reverse ++ s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]) (2 * bs.length + 1)
  | [], s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by simp only [frm]; cse
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by
    have h := q_frame ph bs s0 (b :: s1) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    simp only [frm, List.cons_append]
    refine RLE.mono (((RLE.trans (b := .run (.fB ph) ![b :: (frm bs ++ s0), s1, s2, s3, s4, s5, s6, s7, s8, s9,
      s10, s11]) (by cse) (by cse)).trans h).cast (by simp)) (by simp; omega)

/-! ## Phase 2: Horner's rule in unary -/

theorem q_db (ph d : Bool) (s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RLE κ (.run (.db ph d) ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.ad ph d) ![s0, s1, [], rep (b + 2 * a), s4, s5, s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0, b => by cse
  | a + 1, b => by
    refine RLE.mono ((RLE.trans (b := .run (.db ph d) ![s0, s1, rep a, rep (b + 2), s4, s5, s6, s7, s8, s9, s10,
      s11]) (by cse) (q_db ph d s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 a (b + 2))).cast (by congr 2; ring_nf)) (by omega)

theorem q_cb (ph : Bool) (s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RLE κ (.run (.cb ph) ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.hR ph) ![s0, s1, rep (a + b), [], s4, s5, s6, s7, s8, s9, s10, s11]) (b + 1)
  | a, 0 => by cse
  | a, b + 1 => by
    refine RLE.mono ((RLE.trans (b := .run (.cb ph) ![s0, s1, rep (a + 1), rep b, s4, s5, s6, s7, s8, s9, s10,
      s11]) (by cse) (q_cb ph s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 (a + 1) b)).cast (by congr 2; ring_nf)) (by omega)

/-- One Horner digit. -/
theorem q_digit (ph d : Bool) (ds s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) (v : ℕ) :
    RLE κ (.run (.hR ph) ![s0, d :: ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.hR ph) ![s0, ds, rep (2 * v + d.toNat), [], s4, s5, s6, s7, s8, s9, s10, s11]) (3 * v + 5) := by
  have h1 : RLE κ (.run (.hR ph) ![s0, d :: ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.ad ph d) ![s0, ds, [], rep (2 * v), s4, s5, s6, s7, s8, s9, s10, s11]) (v + 2) :=
    RLE.mono ((RLE.trans (b := .run (.db ph d) ![s0, ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11]) (by cse)
      (q_db ph d s0 ds s4 s5 s6 s7 s8 s9 s10 s11 v 0)).cast (by simp)) (by omega)
  have h2 : RLE κ (.run (.ad ph d) ![s0, ds, [], rep (2 * v), s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.cb ph) ![s0, ds, [], rep (2 * v + d.toNat), s4, s5, s6, s7, s8, s9, s10, s11]) 1 := by
    cases d
    · simp only [Bool.toNat_false, Nat.add_zero]; cse
    · simp only [Bool.toNat_true]; cse
  refine RLE.mono (((h1.trans h2).trans (q_cb ph s0 ds s4 s5 s6 s7 s8 s9 s10 s11 0 (2 * v + d.toNat))).cast
    (by simp)) (by cases d <;> simp <;> omega)

theorem q_horner (ph : Bool) (s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (ds : List Bool) (v : ℕ),
    RLE κ (.run (.hR ph) ![s0, ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.hR ph) ![s0, [], rep (horner v ds), [], s4, s5, s6, s7, s8, s9, s10, s11])
      (ds.length * (3 * horner v ds + 5))
  | [], v => by simpa [horner] using RLE.refl _
  | d :: ds, v => by
    have h1 := q_digit (κ := κ) ph d ds s0 s4 s5 s6 s7 s8 s9 s10 s11 v
    have h2 := q_horner ph s0 s4 s5 s6 s7 s8 s9 s10 s11 ds (2 * v + d.toNat)
    have hv : 2 * v + d.toNat ≤ horner (2 * v + d.toNat) ds := horner_ge ds _
    refine RLE.mono (h1.trans h2) ?_
    simp only [horner, List.foldl_cons, List.length_cons] at hv ⊢
    have : 3 * v + 5 ≤ 3 * List.foldl (fun v d => 2 * v + d.toNat) (2 * v + d.toNat) ds + 5 := by omega
    nlinarith

/-! ## Phase 3: `n` to `N` and `Rc` -/

theorem q_sp (s0 s1 s3 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b c : ℕ),
    RLE κ (.run .sp ![s0, s1, rep a, s3, rep b, rep c, s6, s7, s8, s9, s10, s11])
      (.run (.fA false) ![s0, s1, [], s3, rep (b + a), rep (c + a), s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0, b, c => by cse
  | a + 1, b, c => by
    refine RLE.mono ((RLE.trans (b := .run .sp ![s0, s1, rep a, s3, rep (b + 1), rep (c + 1), s6, s7, s8, s9, s10,
      s11]) (by cse) (q_sp s0 s1 s3 s6 s7 s8 s9 s10 s11 a (b + 1) (c + 1))).cast (by congr 2 <;> ring_nf))
      (by omega)

/-! ## Phase 4: count, back -/

theorem q_ct (s1 s2 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (xs : List Bool) (par : Bool) (T : List Bool) (e : ℕ),
    RLE κ (.run (.ct par) ![xs, s1, s2, T, s4, s5, rep e, s7, s8, s9, s10, s11])
      (.run .bk ![[], s1, s2, xs.reverse ++ T, s4, s5, rep (e + cnt par xs), s7, s8, s9, s10, s11])
      (xs.length + 1)
  | [], par, T, e => by simp [cnt]; cse
  | x :: xs, par, T, e => by
    have h := q_ct s1 s2 s4 s5 s7 s8 s9 s10 s11 xs (if x then !par else par) (x :: T)
      (e + (if x && par then 1 else 0))
    have hs : RLE κ (.run (.ct par) ![x :: xs, s1, s2, T, s4, s5, rep e, s7, s8, s9, s10, s11])
        (.run (.ct (if x then !par else par)) ![xs, s1, s2, x :: T, s4, s5,
          rep (e + (if x && par then 1 else 0)), s7, s8, s9, s10, s11]) 1 := by
      apply RLE.single
      cases x <;> cases par <;> simp [step, popS, specE, Pk2] <;> (funext k; fin_cases k <;> simp [Pk2]) <;>
        simp [List.replicate_succ]
    refine RLE.mono ((hs.trans h).cast ?_) (by simp; omega)
    · simp [cnt, Nat.add_assoc]

theorem q_bk (s1 s2 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (T s0 : List Bool),
    RLE κ (.run .bk ![s0, s1, s2, T, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .pm1 ![T.reverse ++ s0, s1, s2, [], s4, s5, s6, s7, s8, s9, s10, s11]) (T.length + 1)
  | [], s0 => by cse
  | x :: T, s0 => by
    refine RLE.mono ((RLE.trans (b := .run .bk ![x :: s0, s1, s2, T, s4, s5, s6, s7, s8, s9, s10, s11]) (by cse)
      (q_bk s1 s2 s4 s5 s6 s7 s8 s9 s10 s11 T (x :: s0))).cast (by simp)) (by simp; omega)

/-! ## Phase 5: `M = max a e`, `P = a - e` -/

theorem q_pmA (s0 s1 s3 s4 s5 s9 s10 s11 : List Bool) : ∀ (a m p : ℕ),
    RLE κ (.run .pmA ![s0, s1, rep a, s3, s4, s5, [], rep m, rep p, s9, s10, s11])
      (.run .h1 ![s0, s1, [], s3, s4, s5, [], rep (m + a), rep (p + a), s9, s10, s11]) (a + 1)
  | 0, m, p => by cse
  | a + 1, m, p => by
    refine RLE.mono ((RLE.trans (b := .run .pmA ![s0, s1, rep a, s3, s4, s5, [], rep (m + 1), rep (p + 1), s9, s10,
      s11]) (by cse) (q_pmA s0 s1 s3 s4 s5 s9 s10 s11 a (m + 1) (p + 1))).cast (by congr 2 <;> ring_nf))
      (by omega)

theorem q_pmE (s0 s1 s3 s4 s5 s8 s9 s10 s11 : List Bool) : ∀ (e m : ℕ),
    RLE κ (.run .pmE ![s0, s1, [], s3, s4, s5, rep e, rep m, s8, s9, s10, s11])
      (.run .h1 ![s0, s1, [], s3, s4, s5, [], rep (m + e), s8, s9, s10, s11]) (e + 1)
  | 0, m => by cse
  | e + 1, m => by
    refine RLE.mono ((RLE.trans (b := .run .pmE ![s0, s1, [], s3, s4, s5, rep e, rep (m + 1), s8, s9, s10,
      s11]) (by cse) (q_pmE s0 s1 s3 s4 s5 s8 s9 s10 s11 e (m + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem q_pm (s0 s1 s3 s4 s5 s9 s10 s11 : List Bool) : ∀ (a e m p : ℕ),
    RLE κ (.run .pm1 ![s0, s1, rep a, s3, s4, s5, rep e, rep m, rep p, s9, s10, s11])
      (.run .h1 ![s0, s1, [], s3, s4, s5, [], rep (m + max a e), rep (p + (a - e)), s9, s10, s11])
      (2 * (a + e) + 3)
  | 0, e, m, p => by
    refine RLE.mono ((RLE.trans (b := .run .pmE ![s0, s1, [], s3, s4, s5, rep e, rep m, rep p, s9, s10, s11])
      (by cse) (q_pmE s0 s1 s3 s4 s5 _ s9 s10 s11 e m)).cast (by simp)) (by omega)
  | a + 1, 0, m, p => by
    refine RLE.mono ((RLE.trans (b := .run .pm2 ![s0, s1, rep a, s3, s4, s5, [], rep m, rep p, s9, s10, s11])
      (by cse) (RLE.trans (b := .run .pmA ![s0, s1, rep a, s3, s4, s5, [], rep (m + 1), rep (p + 1), s9, s10, s11])
        (by cse) (q_pmA s0 s1 s3 s4 s5 s9 s10 s11 a (m + 1) (p + 1)))).cast
        (by simp only [Nat.sub_zero, max_eq_left (Nat.zero_le _)]; congr 2 <;> ring_nf))
      (by omega)
  | a + 1, e + 1, m, p => by
    refine RLE.mono ((RLE.trans (b := .run .pm2 ![s0, s1, rep a, s3, s4, s5, rep (e + 1), rep m, rep p, s9, s10,
      s11]) (by cse) (RLE.trans (b := .run .pm1 ![s0, s1, rep a, s3, s4, s5, rep e, rep (m + 1), rep p, s9, s10,
        s11]) (by cse) (q_pm s0 s1 s3 s4 s5 s9 s10 s11 a e (m + 1) p))).cast
        (by congr 2 <;> simp <;> omega)) (by omega)


end MCBE
