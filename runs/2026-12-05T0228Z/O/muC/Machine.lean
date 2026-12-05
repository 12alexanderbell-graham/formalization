import Closure.MCBGen4
import Closure.MCEIface

/-!
# O155 reader C, Min-UnCut: the frozen `Output.bits` to a pair stream for reader C (run 2026-12-05T0228Z)

Input (typed): `frame n.bits ++ tbl ++ frame thr.bits` (`tbl` the `n × n` adjacency table, OpenAI's
`MinUncut.Output.bits`). Output: the pair stream `tk n ++ tk E ++ (per edge u < v) tk u ++ tk v ++ lits (tr thr.bits)`,
which reader C's counting machine `UGC.ubCComp` turns into `encVGraph G ++ encNum thr` (`tr l` is reader C's code of
the number with little-endian digits `l`).

Stacks: 0 input, 1 Horner digits then `V` (column), 2 Horner accumulator then scratch, 3 Horner scratch then `W`
(entries still to skip in the row), 4 `N`, 5 rows left, 6 `U` (row), 7 `J` (entries left in the row), 8 edge ticks,
9 hold (the edge part and the threshold, reversed), 10 output reversed, 11 output.
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MUC

/-- Reader C's code of the number with little-endian digits `l`. -/
def tr (l : List Bool) : List Bool := List.replicate l.length true ++ false :: l.reverse

inductive MQ
  | hA | hB | hR | db (d : Bool) | ad (d : Bool) | cb | sp
  | rs | cN | cNb | cU | cUb | col | sk | skr | rd | eU | eUb | eV | eVb | re
  | nA | nB | nR | hd | hd2 | mv1 | mv2 | dU | fl
  deriving DecidableEq, Fintype

def spec : Spec (Fin 12) MQ where
  rd q := match q with
    | .hA | .hB | .skr | .rd | .nA | .nB => some 0
    | .hR | .eV | .re => some 1
    | .db _ | .sp | .cNb | .cUb | .eUb | .eVb | .nR | .mv2 => some 2
    | .ad _ => none
    | .cb | .sk => some 3
    | .cN | .hd => some 4
    | .rs => some 5
    | .cU | .eU | .dU => some 6
    | .col => some 7
    | .hd2 => some 8
    | .mv1 => some 9
    | .fl => some 10
  δ q o := match q, o with
    | .hA, some true => some (.hB, Pk0)
    | .hA, _ => some (.hR, Pk0)
    | .hB, some b => some (.hA, Pk 1 [b])
    | .hB, none => some (.hR, Pk0)
    | .hR, some d => some (.db d, Pk0)
    | .hR, none => some (.sp, Pk0)
    | .db d, some _ => some (.db d, Pk 3 [true, true])
    | .db d, none => some (.ad d, Pk0)
    | .ad d, _ => some (.cb, if d then Pk 3 [true] else Pk0)
    | .cb, some _ => some (.cb, Pk 2 [true])
    | .cb, none => some (.hR, Pk0)
    | .sp, some _ => some (.sp, Pk2 4 [true] 5 [true])
    | .sp, none => some (.rs, Pk0)
    | .rs, some _ => some (.cN, Pk0)
    | .rs, none => some (.nA, Pk0)
    | .cN, some _ => some (.cN, Pk2 2 [true] 7 [true])
    | .cN, none => some (.cNb, Pk0)
    | .cNb, some _ => some (.cNb, Pk 4 [true])
    | .cNb, none => some (.cU, Pk0)
    | .cU, some _ => some (.cU, Pk2 2 [true] 3 [true])
    | .cU, none => some (.cUb, Pk0)
    | .cUb, some _ => some (.cUb, Pk 6 [true])
    | .cUb, none => some (.col, Pk 3 [true])
    | .col, some _ => some (.sk, Pk0)
    | .col, none => some (.re, Pk0)
    | .sk, some _ => some (.skr, Pk0)
    | .sk, none => some (.rd, Pk0)
    | .skr, _ => some (.col, Pk 1 [true])
    | .rd, some true => some (.eU, Pk0)
    | .rd, _ => some (.col, Pk 1 [true])
    | .eU, some _ => some (.eU, Pk2 2 [true] 9 [true, true])
    | .eU, none => some (.eUb, Pk 9 [false, true])
    | .eUb, some _ => some (.eUb, Pk 6 [true])
    | .eUb, none => some (.eV, Pk0)
    | .eV, some _ => some (.eV, Pk2 2 [true] 9 [true, true])
    | .eV, none => some (.eVb, Pk 9 [false, true])
    | .eVb, some _ => some (.eVb, Pk 1 [true])
    | .eVb, none => some (.col, Pk2 1 [true] 8 [true])
    | .re, some _ => some (.re, Pk0)
    | .re, none => some (.rs, Pk 6 [true])
    | .nA, some true => some (.nB, Pk0)
    | .nA, some false => some (.nR, Pk 9 [false, false])
    | .nA, none => some (.fl, Pk0)
    | .nB, some b => some (.nA, Pk2 9 [true, false] 2 [b])
    | .nB, none => some (.fl, Pk0)
    | .nR, some b => some (.nR, Pk 9 [b, false])
    | .nR, none => some (.hd, Pk0)
    | .hd, some _ => some (.hd, Pk 10 [true, true])
    | .hd, none => some (.hd2, Pk 10 [false, true])
    | .hd2, some _ => some (.hd2, Pk 10 [true, true])
    | .hd2, none => some (.mv1, Pk 10 [false, true])
    | .mv1, some b => some (.mv1, Pk 2 [b])
    | .mv1, none => some (.mv2, Pk0)
    | .mv2, some b => some (.mv2, Pk 10 [b])
    | .mv2, none => some (.dU, Pk0)
    | .dU, some _ => some (.dU, Pk0)
    | .dU, none => some (.fl, Pk0)
    | .fl, some b => some (.fl, Pk 11 [b])
    | .fl, none => none

def RL (a b : Cfg (Fin 12) MQ) (T : ℕ) : Prop := ∃ t ≤ T, Runs spec a b t

theorem RL.trans {a b d : Cfg (Fin 12) MQ} {T₁ T₂ : ℕ} (h1 : RL a b T₁) (h2 : RL b d T₂) : RL a d (T₁ + T₂) := by
  obtain ⟨t1, ht1, r1⟩ := h1; obtain ⟨t2, ht2, r2⟩ := h2; exact ⟨t1 + t2, by omega, r1.trans r2⟩

theorem RL.refl (a : Cfg (Fin 12) MQ) : RL a a 0 := ⟨0, le_rfl, Runs.refl _ _⟩

theorem RL.single {a b : Cfg (Fin 12) MQ} (h : step spec a = some b) : RL a b 1 := ⟨1, le_rfl, Runs.single h⟩

theorem RL.mono {a b : Cfg (Fin 12) MQ} {T T' : ℕ} (h : RL a b T) (e : T ≤ T') : RL a b T' := by
  obtain ⟨t, ht, h⟩ := h; exact ⟨t, by omega, h⟩

theorem RL.cast {a b b' : Cfg (Fin 12) MQ} {T : ℕ} (h : RL a b T) (e : b = b') : RL a b' T := e ▸ h

macro "cs" : tactic => `(tactic| (
  apply RL.single
  simp [step, popS, spec, Pk, Pk2, Pk0, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [Pk, Pk2, Pk0])))

/-! ## Horner -/

theorem q_frame : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool),
    RL (.run .hA ![frm bs ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![s0, bs.reverse ++ s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]) (2 * bs.length + 1)
  | [], s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by simp only [frm]; cs
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by
    have h := q_frame bs s0 (b :: s1) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    simp only [frm, List.cons_append]
    refine RL.mono (((RL.trans (b := .run .hB ![b :: (frm bs ++ s0), s1, s2, s3, s4, s5, s6, s7, s8, s9,
      s10, s11]) (by cs) (by cs)).trans h).cast (by simp)) (by simp; omega)

theorem q_db (d : Bool) (s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RL (.run (.db d) ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.ad d) ![s0, s1, [], rep (b + 2 * a), s4, s5, s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0, b => by cs
  | a + 1, b => by
    refine RL.mono ((RL.trans (b := .run (.db d) ![s0, s1, rep a, rep (b + 2), s4, s5, s6, s7, s8, s9, s10,
      s11]) (by cs) (q_db d s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 a (b + 2))).cast (by congr 2; ring_nf)) (by omega)

theorem q_cb (s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RL (.run .cb ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![s0, s1, rep (a + b), [], s4, s5, s6, s7, s8, s9, s10, s11]) (b + 1)
  | a, 0 => by cs
  | a, b + 1 => by
    refine RL.mono ((RL.trans (b := .run .cb ![s0, s1, rep (a + 1), rep b, s4, s5, s6, s7, s8, s9, s10,
      s11]) (by cs) (q_cb s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 (a + 1) b)).cast (by congr 2; ring_nf)) (by omega)

theorem q_digit (d : Bool) (ds s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) (v : ℕ) :
    RL (.run .hR ![s0, d :: ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![s0, ds, rep (2 * v + d.toNat), [], s4, s5, s6, s7, s8, s9, s10, s11]) (3 * v + 5) := by
  have h1 : RL (.run .hR ![s0, d :: ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.ad d) ![s0, ds, [], rep (2 * v), s4, s5, s6, s7, s8, s9, s10, s11]) (v + 2) :=
    RL.mono ((RL.trans (b := .run (.db d) ![s0, ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11]) (by cs)
      (q_db d s0 ds s4 s5 s6 s7 s8 s9 s10 s11 v 0)).cast (by simp)) (by omega)
  have h2 : RL (.run (.ad d) ![s0, ds, [], rep (2 * v), s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .cb ![s0, ds, [], rep (2 * v + d.toNat), s4, s5, s6, s7, s8, s9, s10, s11]) 1 := by
    cases d
    · simp only [Bool.toNat_false, Nat.add_zero]; cs
    · simp only [Bool.toNat_true]; cs
  refine RL.mono (((h1.trans h2).trans (q_cb s0 ds s4 s5 s6 s7 s8 s9 s10 s11 0 (2 * v + d.toNat))).cast
    (by simp)) (by cases d <;> simp <;> omega)

theorem q_horner (s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (ds : List Bool) (v : ℕ),
    RL (.run .hR ![s0, ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .hR ![s0, [], rep (horner v ds), [], s4, s5, s6, s7, s8, s9, s10, s11])
      (ds.length * (3 * horner v ds + 5))
  | [], v => by simpa [horner] using RL.refl _
  | d :: ds, v => by
    have h1 := q_digit d ds s0 s4 s5 s6 s7 s8 s9 s10 s11 v
    have h2 := q_horner s0 s4 s5 s6 s7 s8 s9 s10 s11 ds (2 * v + d.toNat)
    have hv : 2 * v + d.toNat ≤ horner (2 * v + d.toNat) ds := horner_ge ds _
    refine RL.mono (h1.trans h2) ?_
    simp only [horner, List.foldl_cons, List.length_cons] at hv ⊢
    have : 3 * v + 5 ≤ 3 * List.foldl (fun v d => 2 * v + d.toNat) (2 * v + d.toNat) ds + 5 := by omega
    nlinarith

theorem q_sp (s0 s1 s3 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b c : ℕ),
    RL (.run .sp ![s0, s1, rep a, s3, rep b, rep c, s6, s7, s8, s9, s10, s11])
      (.run .rs ![s0, s1, [], s3, rep (b + a), rep (c + a), s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0, b, c => by cs
  | a + 1, b, c => by
    refine RL.mono ((RL.trans (b := .run .sp ![s0, s1, rep a, s3, rep (b + 1), rep (c + 1), s6, s7, s8, s9, s10,
      s11]) (by cs) (q_sp s0 s1 s3 s6 s7 s8 s9 s10 s11 a (b + 1) (c + 1))).cast (by congr 2 <;> ring_nf))
      (by omega)

/-! ## Row set-up: `J := N`, `W := U + 1` -/

theorem q_cN (s0 s1 s3 s5 s6 s8 s9 s10 s11 : List Bool) : ∀ (a b c : ℕ),
    RL (.run .cN ![s0, s1, rep b, s3, rep a, s5, s6, rep c, s8, s9, s10, s11])
      (.run .cNb ![s0, s1, rep (b + a), s3, [], s5, s6, rep (c + a), s8, s9, s10, s11]) (a + 1)
  | 0, b, c => by cs
  | a + 1, b, c => by
    refine RL.mono ((RL.trans (b := .run .cN ![s0, s1, rep (b + 1), s3, rep a, s5, s6, rep (c + 1), s8, s9, s10,
      s11]) (by cs) (q_cN s0 s1 s3 s5 s6 s8 s9 s10 s11 a (b + 1) (c + 1))).cast (by congr 2 <;> ring_nf))
      (by omega)

theorem q_cNb (s0 s1 s3 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RL (.run .cNb ![s0, s1, rep a, s3, rep b, s5, s6, s7, s8, s9, s10, s11])
      (.run .cU ![s0, s1, [], s3, rep (b + a), s5, s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0, b => by cs
  | a + 1, b => by
    refine RL.mono ((RL.trans (b := .run .cNb ![s0, s1, rep a, s3, rep (b + 1), s5, s6, s7, s8, s9, s10,
      s11]) (by cs) (q_cNb s0 s1 s3 s5 s6 s7 s8 s9 s10 s11 a (b + 1))).cast (by congr 2 <;> ring_nf)) (by omega)

theorem q_cU (s0 s1 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b c : ℕ),
    RL (.run .cU ![s0, s1, rep b, rep c, s4, s5, rep a, s7, s8, s9, s10, s11])
      (.run .cUb ![s0, s1, rep (b + a), rep (c + a), s4, s5, [], s7, s8, s9, s10, s11]) (a + 1)
  | 0, b, c => by cs
  | a + 1, b, c => by
    refine RL.mono ((RL.trans (b := .run .cU ![s0, s1, rep (b + 1), rep (c + 1), s4, s5, rep a, s7, s8, s9, s10,
      s11]) (by cs) (q_cU s0 s1 s4 s5 s7 s8 s9 s10 s11 a (b + 1) (c + 1))).cast (by congr 2 <;> ring_nf))
      (by omega)

theorem q_cUb (s0 s1 s3 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RL (.run .cUb ![s0, s1, rep a, s3, s4, s5, rep b, s7, s8, s9, s10, s11])
      (.run .col ![s0, s1, [], true :: s3, s4, s5, rep (b + a), s7, s8, s9, s10, s11]) (a + 1)
  | 0, b => by cs
  | a + 1, b => by
    refine RL.mono ((RL.trans (b := .run .cUb ![s0, s1, rep a, s3, s4, s5, rep (b + 1), s7, s8, s9, s10,
      s11]) (by cs) (q_cUb s0 s1 s3 s4 s5 s7 s8 s9 s10 s11 a (b + 1))).cast (by congr 2 <;> ring_nf)) (by omega)

/-- Row set-up from `rs` with a row left. -/
theorem q_setup (s0 s1 s8 s9 s10 s11 : List Bool) (n r u : ℕ) :
    RL (.run .rs ![s0, s1, [], [], rep n, rep (r + 1), rep u, [], s8, s9, s10, s11])
      (.run .col ![s0, s1, [], rep (u + 1), rep n, rep r, rep u, rep n, s8, s9, s10, s11]) (2 * n + 2 * u + 5) := by
  have h0 : RL (.run .rs ![s0, s1, [], [], rep n, rep (r + 1), rep u, [], s8, s9, s10, s11])
      (.run .cN ![s0, s1, [], [], rep n, rep r, rep u, [], s8, s9, s10, s11]) 1 := by cs
  have h1 := q_cN s0 s1 [] (rep r) (rep u) s8 s9 s10 s11 n 0 0
  have h2 := q_cNb s0 s1 [] (rep r) (rep u) (rep (0 + n)) s8 s9 s10 s11 (0 + n) 0
  have h3 := q_cU s0 s1 (rep (0 + (0 + n))) (rep r) (rep (0 + n)) s8 s9 s10 s11 u 0 0
  have h4 := q_cUb s0 s1 (rep (0 + u)) (rep (0 + (0 + n))) (rep r) (rep (0 + n)) s8 s9 s10 s11 (0 + u) 0
  refine RL.mono ((((h0.trans h1).trans h2).trans h3).trans h4 |>.cast ?_) (by omega)
  simp [List.replicate_succ]

end MUC
