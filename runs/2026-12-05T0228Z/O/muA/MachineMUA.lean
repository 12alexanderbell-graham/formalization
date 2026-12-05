import Closure.MCEGen5

/-!
# O155 reader A, `reading_minuncut_main`: the output generator as a stack machine (run 2026-12-05T0228Z)

OpenAI's frozen Min-UnCut output word is `frame n.bits ++ tbl ++ frame t.bits` (`MinUncut.Output.bits`: vertex count,
the `n × n` adjacency table row by row, the threshold). Reader A wants `encSGraph G ++ encNat t`
(`encGraphK`): `encNat n`, the flagged edge list `true :: encNat u ++ encNat v` per edge `u < v`, the list end
`false`, then `encNat t`. Reader A's `encNat k` is `frame k.bits`, so `n` and `t` could be copied; the edge names
are written as unary ticks and reader A's counting machine `UGA.ubAComp` turns them into `encNat`.

The generator writes the pair stream `streamU n tbl t = tk n ++ (edges as lits [true] ++ tk u ++ tk v) ++
lits [false] ++ lits (frm t.bits)`. Machine (12 stacks, the layout of `MCBE.specE`, run 2026-12-05T0228Z):
frame of `n`, Horner in unary, `n` to `N` and the row counter, header `tk n`, rows (skip `u+1` entries, copy `U`
and `C` for each `true` entry), the list end, then the rest of the input (the frame of `t`) copied as literals;
drain, flush. Typed domain `RawU` (only frozen output words are inputs).
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MUA

/-- The typed domain: a frozen Min-UnCut output word. -/
structure RawU where
  n : ℕ
  tbl : List Bool
  t : ℕ
  len : tbl.length = n * n

def RawU.enc (r : RawU) : List Bool := frm r.n.bits ++ r.tbl ++ frm r.t.bits

/-- One edge as a pair stream. -/
def entryU (u v : ℕ) : List Bool := lits [true] ++ tk u ++ tk v

/-- The edges of a row from column `c0` on, the first `a` entries skipped. -/
def entP (u : ℕ) : ℕ → ℕ → List Bool → List (ℕ × ℕ)
  | _, _, [] => []
  | c0, a + 1, _ :: xs => entP u (c0 + 1) a xs
  | c0, 0, x :: xs => (if x then [(u, c0)] else []) ++ entP u (c0 + 1) 0 xs

/-- The edges of rows `u, …, u+r-1`. -/
def rowsP (n : ℕ) : ℕ → ℕ → List Bool → List (ℕ × ℕ)
  | _, 0, _ => []
  | u, r + 1, ws => entP u 0 (u + 1) (ws.take n) ++ rowsP n (u + 1) r (ws.drop n)

/-- **The pair stream.** -/
def streamU (n : ℕ) (tbl : List Bool) (t : ℕ) : List Bool :=
  tk n ++ (rowsP n 0 n tbl).flatMap (fun e => entryU e.1 e.2) ++ lits [false] ++ lits (frm t.bits)

def RawU.out (r : RawU) : List Bool := streamU r.n r.tbl r.t

inductive UQ
  | fA | fB | hR | db (d : Bool) | ad (d : Bool) | cb | sp | h1 | h2
  | r0 | e0 | e1 | es | ee | ent0 | cu | cub | cc | ccb | re1 | re2
  | fin0 | cp | d1 | d2 | d3 | d4 | fl
  deriving DecidableEq, Fintype

def specU : Spec (Fin 12) UQ where
  rd q := match q with
    | .fA | .fB | .es | .ee | .cp => some 0
    | .hR | .re1 | .h2 | .cc => some 1
    | .db _ | .sp | .cub | .ccb => some 2
    | .ad _ | .ent0 | .fin0 => none
    | .cb | .re2 => some 3
    | .h1 | .e0 | .d1 => some 4
    | .r0 => some 5
    | .cu | .d4 => some 6
    | .d3 => some 7
    | .e1 | .d2 => some 9
    | .fl => some 10
  δ q o := match q, o with
    | .fA, some true => some (.fB, Pk0)
    | .fA, _ => some (.hR, Pk0)
    | .fB, some b => some (.fA, Pk 1 [b])
    | .fB, none => some (.hR, Pk0)
    | .hR, some d => some (.db d, Pk0)
    | .hR, none => some (.sp, Pk0)
    | .db d, some _ => some (.db d, Pk 3 [true, true])
    | .db d, none => some (.ad d, Pk0)
    | .ad d, _ => some (.cb, if d then Pk 3 [true] else Pk0)
    | .cb, some _ => some (.cb, Pk 2 [true])
    | .cb, none => some (.hR, Pk0)
    | .sp, some _ => some (.sp, Pk2 4 [true] 5 [true])
    | .sp, none => some (.h1, Pk0)
    | .h1, some _ => some (.h1, Pk2 1 [true] 10 [true, true])
    | .h1, none => some (.h2, Pk 10 [false, true])
    | .h2, some _ => some (.h2, Pk 4 [true])
    | .h2, none => some (.r0, Pk 9 [true])
    | .r0, some _ => some (.e0, Pk0)
    | .r0, none => some (.fin0, Pk0)
    | .e0, some _ => some (.e1, Pk0)
    | .e0, none => some (.re1, Pk0)
    | .e1, some _ => some (.es, Pk 3 [true])
    | .e1, none => some (.ee, Pk0)
    | .es, _ => some (.e0, Pk 1 [true])
    | .ee, some true => some (.ent0, Pk0)
    | .ee, _ => some (.e0, Pk 1 [true])
    | .ent0, _ => some (.cu, Pk 10 [true, false])
    | .cu, some _ => some (.cu, Pk2 2 [true] 10 [true, true])
    | .cu, none => some (.cub, Pk 10 [false, true])
    | .cub, some _ => some (.cub, Pk 6 [true])
    | .cub, none => some (.cc, Pk0)
    | .cc, some _ => some (.cc, Pk2 2 [true] 10 [true, true])
    | .cc, none => some (.ccb, Pk 10 [false, true])
    | .ccb, some _ => some (.ccb, Pk 1 [true])
    | .ccb, none => some (.e0, Pk 1 [true])
    | .re1, some _ => some (.re1, Pk 4 [true])
    | .re1, none => some (.re2, Pk0)
    | .re2, some _ => some (.re2, Pk 9 [true])
    | .re2, none => some (.r0, Pk2 9 [true] 6 [true])
    | .fin0, _ => some (.cp, Pk 10 [false, false])
    | .cp, some b => some (.cp, Pk 10 [b, false])
    | .cp, none => some (.d1, Pk0)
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

def RLU (a b : Cfg (Fin 12) UQ) (T : ℕ) : Prop := ∃ t ≤ T, Runs specU a b t

theorem RLU.trans {a b d : Cfg (Fin 12) UQ} {T₁ T₂ : ℕ} (h1 : RLU a b T₁) (h2 : RLU b d T₂) :
    RLU a d (T₁ + T₂) := by
  obtain ⟨t1, ht1, h1⟩ := h1; obtain ⟨t2, ht2, h2⟩ := h2; exact ⟨_, by omega, h1.trans h2⟩

theorem RLU.refl (a : Cfg (Fin 12) UQ) : RLU a a 0 := ⟨0, le_rfl, Runs.refl _ _⟩

theorem RLU.single {a b : Cfg (Fin 12) UQ} (h : step specU a = some b) : RLU a b 1 :=
  ⟨1, le_rfl, Runs.single h⟩

theorem RLU.mono {a b : Cfg (Fin 12) UQ} {T T' : ℕ} (h : RLU a b T) (e : T ≤ T') : RLU a b T' := by
  obtain ⟨t, ht, h⟩ := h; exact ⟨t, by omega, h⟩

theorem RLU.cast {a b b' : Cfg (Fin 12) UQ} {T : ℕ} (h : RLU a b T) (e : b = b') : RLU a b' T := e ▸ h

macro "csu" : tactic => `(tactic| (
  apply RLU.single
  simp [step, popS, specU, Pk, Pk2, Pk0, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [Pk, Pk2, Pk0])))

/-! ## Frame of `n`, Horner, `n` to `N` and the row counter -/

theorem q_frame : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool),
    RLU (.run .fA ![frm bs ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![s0, bs.reverse ++ s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]) (2 * bs.length + 1)
  | [], s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by simp only [frm]; csu
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by
    have h := q_frame bs s0 (b :: s1) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    simp only [frm, List.cons_append]
    refine RLU.mono (((RLU.trans (b := .run .fB ![b :: (frm bs ++ s0), s1, s2, s3, s4, s5, s6, s7, s8, s9,
      s10, s11]) (by csu) (by csu)).trans h).cast (by simp)) (by simp; omega)

theorem q_db (d : Bool) (s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RLU (.run (.db d) ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.ad d) ![s0, s1, [], rep (b + 2 * a), s4, s5, s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0, b => by csu
  | a + 1, b => by
    refine RLU.mono ((RLU.trans (b := .run (.db d) ![s0, s1, rep a, rep (b + 2), s4, s5, s6, s7, s8, s9, s10,
      s11]) (by csu) (q_db d s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 a (b + 2))).cast (by congr 2; ring_nf)) (by omega)

theorem q_cb (s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RLU (.run .cb ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![s0, s1, rep (a + b), [], s4, s5, s6, s7, s8, s9, s10, s11]) (b + 1)
  | a, 0 => by csu
  | a, b + 1 => by
    refine RLU.mono ((RLU.trans (b := .run .cb ![s0, s1, rep (a + 1), rep b, s4, s5, s6, s7, s8, s9, s10,
      s11]) (by csu) (q_cb s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 (a + 1) b)).cast (by congr 2; ring_nf)) (by omega)

theorem q_digit (d : Bool) (ds s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) (v : ℕ) :
    RLU (.run .hR ![s0, d :: ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![s0, ds, rep (2 * v + d.toNat), [], s4, s5, s6, s7, s8, s9, s10, s11]) (3 * v + 5) := by
  have h1 : RLU (.run .hR ![s0, d :: ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.ad d) ![s0, ds, [], rep (2 * v), s4, s5, s6, s7, s8, s9, s10, s11]) (v + 2) :=
    RLU.mono ((RLU.trans (b := .run (.db d) ![s0, ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11]) (by csu)
      (q_db d s0 ds s4 s5 s6 s7 s8 s9 s10 s11 v 0)).cast (by simp)) (by omega)
  have h2 : RLU (.run (.ad d) ![s0, ds, [], rep (2 * v), s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .cb ![s0, ds, [], rep (2 * v + d.toNat), s4, s5, s6, s7, s8, s9, s10, s11]) 1 := by
    cases d
    · simp only [Bool.toNat_false, Nat.add_zero]; csu
    · simp only [Bool.toNat_true]; csu
  refine RLU.mono (((h1.trans h2).trans (q_cb s0 ds s4 s5 s6 s7 s8 s9 s10 s11 0 (2 * v + d.toNat))).cast
    (by simp)) (by cases d <;> simp <;> omega)

theorem q_horner (s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (ds : List Bool) (v : ℕ),
    RLU (.run .hR ![s0, ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![s0, [], rep (horner v ds), [], s4, s5, s6, s7, s8, s9, s10, s11])
      (ds.length * (3 * horner v ds + 5))
  | [], v => by simpa [horner] using RLU.refl _
  | d :: ds, v => by
    have h1 := q_digit d ds s0 s4 s5 s6 s7 s8 s9 s10 s11 v
    have h2 := q_horner s0 s4 s5 s6 s7 s8 s9 s10 s11 ds (2 * v + d.toNat)
    have hv : 2 * v + d.toNat ≤ horner (2 * v + d.toNat) ds := horner_ge ds _
    refine RLU.mono (h1.trans h2) ?_
    simp only [horner, List.foldl_cons, List.length_cons] at hv ⊢
    have : 3 * v + 5 ≤ 3 * List.foldl (fun v d => 2 * v + d.toNat) (2 * v + d.toNat) ds + 5 := by omega
    nlinarith

theorem q_sp (s0 s1 s3 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b c : ℕ),
    RLU (.run .sp ![s0, s1, rep a, s3, rep b, rep c, s6, s7, s8, s9, s10, s11])
      (.run .h1 ![s0, s1, [], s3, rep (b + a), rep (c + a), s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0, b, c => by csu
  | a + 1, b, c => by
    refine RLU.mono ((RLU.trans (b := .run .sp ![s0, s1, rep a, s3, rep (b + 1), rep (c + 1), s6, s7, s8, s9, s10,
      s11]) (by csu) (q_sp s0 s1 s3 s6 s7 s8 s9 s10 s11 a (b + 1) (c + 1))).cast (by congr 2 <;> ring_nf))
      (by omega)

/-! ## Header `tk n` -/

theorem q_h1 (s0 s2 s3 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (a x : ℕ) (o : List Bool),
    RLU (.run .h1 ![s0, rep x, s2, s3, rep a, s5, s6, s7, s8, s9, o, s11])
      (.run .h2 ![s0, rep (x + a), s2, s3, [], s5, s6, s7, s8, s9, [false, true] ++ rep (2 * a) ++ o, s11]) (a + 1)
  | 0, x, o => by csu
  | a + 1, x, o => by
    refine RLU.mono ((RLU.trans (b := .run .h1 ![s0, rep (x + 1), s2, s3, rep a, s5, s6, s7, s8, s9,
      true :: true :: o, s11]) (by csu) (q_h1 s0 s2 s3 s5 s6 s7 s8 s9 s11 a (x + 1) _)).cast
      (by rw [List.append_assoc, rep2, ← List.append_assoc]; congr 2; ring_nf)) (by omega)

theorem q_h2 (s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (x b : ℕ),
    RLU (.run .h2 ![s0, rep x, s2, s3, rep b, s5, s6, s7, s8, s9, s10, s11])
      (.run .r0 ![s0, [], s2, s3, rep (b + x), s5, s6, s7, s8, true :: s9, s10, s11]) (x + 1)
  | 0, b => by csu
  | x + 1, b => by
    refine RLU.mono ((RLU.trans (b := .run .h2 ![s0, rep x, s2, s3, rep (b + 1), s5, s6, s7, s8, s9, s10, s11])
      (by csu) (q_h2 s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 x (b + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem q_header (s0 s3 s5 s6 s7 s8 s9 s11 : List Bool) (n : ℕ) (o : List Bool) :
    RLU (.run .h1 ![s0, [], [], s3, rep n, s5, s6, s7, s8, s9, o, s11])
      (.run .r0 ![s0, [], [], s3, rep n, s5, s6, s7, s8, true :: s9, (tk n).reverse ++ o, s11]) (2 * n + 2) := by
  have h := (q_h1 s0 [] s3 s5 s6 s7 s8 s9 s11 n 0 o).trans (q_h2 s0 [] s3 s5 s6 s7 s8 s9 _ s11 (0 + n) 0)
  refine RLU.mono (h.cast ?_) (by omega)
  rw [MCBE.tk_rev]
  simp only [Nat.zero_add, List.append_assoc]

/-! ## Copies of `U` and `C` -/

theorem q_cu (s0 s1 s3 s4 s5 s7 s8 s9 s11 : List Bool) : ∀ (m y : ℕ) (o : List Bool),
    RLU (.run .cu ![s0, s1, rep y, s3, s4, s5, rep m, s7, s8, s9, o, s11])
      (.run .cub ![s0, s1, rep (y + m), s3, s4, s5, [], s7, s8, s9, (tk m).reverse ++ o, s11]) (m + 1)
  | 0, y, o => by rw [MCBE.tk_rev]; csu
  | m + 1, y, o => by
    refine RLU.mono ((RLU.trans (b := .run .cu ![s0, s1, rep (y + 1), s3, s4, s5, rep m, s7, s8, s9,
      true :: true :: o, s11]) (by csu) (q_cu s0 s1 s3 s4 s5 s7 s8 s9 s11 m (y + 1) _)).cast
      (by rw [MCBE.tk_rev, MCBE.tk_rev, List.append_assoc, rep2, ← List.append_assoc]; congr 2; ring_nf))
      (by omega)

theorem q_cub (s0 s1 s3 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (y m : ℕ),
    RLU (.run .cub ![s0, s1, rep y, s3, s4, s5, rep m, s7, s8, s9, s10, s11])
      (.run .cc ![s0, s1, [], s3, s4, s5, rep (m + y), s7, s8, s9, s10, s11]) (y + 1)
  | 0, m => by csu
  | y + 1, m => by
    refine RLU.mono ((RLU.trans (b := .run .cub ![s0, s1, rep y, s3, s4, s5, rep (m + 1), s7, s8, s9, s10,
      s11]) (by csu) (q_cub s0 s1 s3 s4 s5 s7 s8 s9 s10 s11 y (m + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem q_cc (s0 s3 s4 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (m y : ℕ) (o : List Bool),
    RLU (.run .cc ![s0, rep m, rep y, s3, s4, s5, s6, s7, s8, s9, o, s11])
      (.run .ccb ![s0, [], rep (y + m), s3, s4, s5, s6, s7, s8, s9, (tk m).reverse ++ o, s11]) (m + 1)
  | 0, y, o => by rw [MCBE.tk_rev]; csu
  | m + 1, y, o => by
    refine RLU.mono ((RLU.trans (b := .run .cc ![s0, rep m, rep (y + 1), s3, s4, s5, s6, s7, s8, s9,
      true :: true :: o, s11]) (by csu) (q_cc s0 s3 s4 s5 s6 s7 s8 s9 s11 m (y + 1) _)).cast
      (by rw [MCBE.tk_rev, MCBE.tk_rev, List.append_assoc, rep2, ← List.append_assoc]; congr 2; ring_nf))
      (by omega)

theorem q_ccb (s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (y m : ℕ),
    RLU (.run .ccb ![s0, rep m, rep y, s3, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .e0 ![s0, rep (m + y + 1), [], s3, s4, s5, s6, s7, s8, s9, s10, s11]) (y + 1)
  | 0, m => by csu
  | y + 1, m => by
    refine RLU.mono ((RLU.trans (b := .run .ccb ![s0, rep (m + 1), rep y, s3, s4, s5, s6, s7, s8, s9, s10,
      s11]) (by csu) (q_ccb s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 y (m + 1))).cast (by congr 2; ring_nf)) (by omega)

end MUA
