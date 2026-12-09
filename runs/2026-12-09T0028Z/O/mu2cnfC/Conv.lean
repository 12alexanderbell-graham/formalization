import Closure.MU2CnfC
import Closure.TM2Dup

/-!
# O155 reader C's `reading_minuncut_2cnf`: the converter `Conv2C` (run 2026-12-09T0028Z)

The one open link of run 2026-12-05T0228Z's glue (`GlueC2.lean`): a polynomial-time machine from the frozen
Min-UnCut output word `G.bits` to reader C's word of its 2CNF, `encTwoCNF (cnfC (toC G))`.

Machine (every stage word-level, composed with `TM2Compose.Poly'.compPoly`):

  `G.bits ↦ o = (orawOf G).out` (run 0228Z's `MUC.convComp`: the pair stream `tk n ++ tk E ++ edges ++ lits thr`)
  `↦ enc o ++ [ff, ff] ++ o` (`TM2Dup.dup`)
  `↦ tk (2E) ++ pos ++ neg` (one finite-state transducer `δ2`: on the pair-coded first copy it runs `tstep false true`
     (skip `n`, double `E`, mark every endpoint with the literal sign `false`, drop the threshold); on the second
     copy `tstep true false` (skip `n` and `E`, mark with `true`, drop the threshold))
  `↦ encTwoCNF (cnfC (toC G))` (reader C's counting machine `UGC.ubCComp`).

`cnfC` lists the positive clause of every edge, then the negative ones, which is exactly the order the two copies
produce.
-/

open Turing StackMachine UGB MCB OAI OAI.MinUncut

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MU2CC

/-- States of the pair-stream rewriter: `a0 a1` skip the vertex count, `b0 b1` the edge count, `c0` the start of an
endpoint (or of the threshold), `c1 cin` inside an endpoint, `d` the threshold (dropped). -/
inductive TS | a0 | a1 | b0 | b1 | c0 | c1 | cin | d
  deriving DecidableEq

/-- (written out: `deriving Fintype` on this enumeration fails at the pin) -/
instance : Fintype TS :=
  ⟨{.a0, .a1, .b0, .b1, .c0, .c1, .cin, .d}, by intro x; cases x <;> simp⟩

/-- One step of the rewriter: `m` is the sign bit written before every endpoint, `dbl` doubles the edge count
(first copy) or drops it (second copy). -/
def tstep (m dbl : Bool) : TS → Bool → TS × List Bool
  | .a0, _ => (.a1, [])
  | .a1, true => (.a0, [])
  | .a1, false => (.b0, [])
  | .b0, _ => (.b1, [])
  | .b1, true => (.b0, if dbl then [true, true, true, true] else [])
  | .b1, false => (.c0, if dbl then [true, false] else [])
  | .c0, true => (.c1, [false, m, true])
  | .c0, false => (.d, [])
  | .c1, b => (if b then .cin else .c0, [b])
  | .cin, b => (.c1, [b])
  | .d, _ => (.d, [])

/-- States of the whole transducer: `p1 s`/`p1b s` read the pair-coded first copy (`[true, b]` per bit), `sp` the
second bit of the separator `[false, false]`, `p2 s` the plain second copy. -/
inductive Q2 | p1 (s : TS) | p1b (s : TS) | sp | p2 (s : TS)
  deriving DecidableEq, Fintype

def δ2 : Q2 → Bool → Q2 × List Bool
  | .p1 s, true => (.p1b s, [])
  | .p1 _, false => (.sp, [])
  | .p1b s, b => (.p1 (tstep false true s b).1, (tstep false true s b).2)
  | .sp, _ => (.p2 .a0, [])
  | .p2 s, b => (.p2 (tstep true false s b).1, (tstep true false s b).2)

def fin2 : Q2 → List Bool := fun _ => []

/-- the rewriter's final output (none) -/
def fz : TS → List Bool := fun _ => []

theorem run_p2 : ∀ (s : TS) (w : List Bool), StackMachines.runT δ2 fin2 (.p2 s) w = StackMachines.runT (tstep true false) fz s w
  | s, [] => rfl
  | s, b :: w => by
    simp only [StackMachines.runT, δ2]
    rw [run_p2]

theorem run_p1 : ∀ (o : List Bool) (s : TS) (r : List Bool),
    StackMachines.runT δ2 fin2 (.p1 s) (TM2Keep.enc o ++ [false, false] ++ r) =
      StackMachines.runT (tstep false true) fz s o ++ StackMachines.runT (tstep true false) fz .a0 r
  | [], s, r => by
    simp [TM2Keep.enc, StackMachines.runT, δ2, fin2, fz, run_p2]
  | b :: o, s, r => by
    have ih := run_p1 o (tstep false true s b).1 r
    simp only [TM2Keep.enc, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    simp only [StackMachines.runT, δ2, List.nil_append, List.append_assoc] at ih ⊢
    rw [ih]

/-! ## The rewriter on the pair stream -/

theorem run_d (m dbl : Bool) : ∀ w : List Bool, StackMachines.runT (tstep m dbl) fz .d w = []
  | [] => rfl
  | b :: w => by simp only [StackMachines.runT, tstep, List.nil_append]; exact run_d m dbl w

theorem run_a (m dbl : Bool) : ∀ (n : ℕ) (w : List Bool), StackMachines.runT (tstep m dbl) fz .a0 (tk n ++ w) = StackMachines.runT (tstep m dbl) fz .b0 w
  | 0, w => by simp [tk, StackMachines.runT, tstep]
  | n + 1, w => by
    simp only [tk, List.cons_append, StackMachines.runT, tstep, List.nil_append]
    exact run_a m dbl n w

theorem tk_two_succ (E : ℕ) : tk (2 * (E + 1)) = true :: true :: true :: true :: tk (2 * E) := by
  rw [show 2 * (E + 1) = 2 * E + 1 + 1 by ring]; rfl

theorem run_b (m dbl : Bool) : ∀ (E : ℕ) (w : List Bool),
    StackMachines.runT (tstep m dbl) fz .b0 (tk E ++ w) = (if dbl then tk (2 * E) else []) ++ StackMachines.runT (tstep m dbl) fz .c0 w
  | 0, w => by cases dbl <;> simp [tk, StackMachines.runT, tstep]
  | E + 1, w => by
    simp only [tk, List.cons_append, StackMachines.runT, tstep, List.nil_append]
    rw [run_b m dbl E w, tk_two_succ]
    cases dbl <;> simp

theorem tk_cons (k : ℕ) : ∃ t, tk k = true :: t := by
  cases k <;> exact ⟨_, rfl⟩

theorem run_c1 (m dbl : Bool) : ∀ (k : ℕ) (w : List Bool),
    StackMachines.runT (tstep m dbl) fz .c1 ((tk k).tail ++ w) = (tk k).tail ++ StackMachines.runT (tstep m dbl) fz .c0 w
  | 0, w => by simp [tk, StackMachines.runT, tstep]
  | k + 1, w => by
    obtain ⟨t, ht⟩ := tk_cons k
    have ih := run_c1 m dbl k w
    rw [ht] at ih
    simp only [List.tail_cons] at ih
    simp only [tk, ht, List.tail_cons, List.cons_append, StackMachines.runT, tstep, if_true]
    rw [ih]; rfl

theorem run_num (m dbl : Bool) (k : ℕ) (w : List Bool) :
    StackMachines.runT (tstep m dbl) fz .c0 (tk k ++ w) = lits [m] ++ tk k ++ StackMachines.runT (tstep m dbl) fz .c0 w := by
  obtain ⟨t, ht⟩ := tk_cons k
  have h := run_c1 m dbl k w
  rw [ht] at h ⊢
  simp only [List.tail_cons] at h
  simp only [List.cons_append, StackMachines.runT, tstep, lits, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append]
  rw [h]

/-- an edge's two endpoints, each preceded by the literal sign `m` -/
def mk (m : Bool) (e : ℕ × ℕ) : List Bool := lits [m] ++ tk e.1 ++ lits [m] ++ tk e.2

theorem run_edges (m dbl : Bool) : ∀ (E : List (ℕ × ℕ)) (w : List Bool),
    StackMachines.runT (tstep m dbl) fz .c0 (E.flatMap MUC.pc ++ w) = E.flatMap (mk m) ++ StackMachines.runT (tstep m dbl) fz .c0 w
  | [], w => by simp
  | e :: E, w => by
    simp only [List.flatMap_cons, MUC.pc, List.append_assoc]
    rw [run_num, run_num, run_edges m dbl E w]
    simp [mk, List.append_assoc]

theorem run_thr (m dbl : Bool) (l : List Bool) : StackMachines.runT (tstep m dbl) fz .c0 (lits (MUC.tr l)) = [] := by
  have hne : MUC.tr l ≠ [] := by
    intro h; have := MUC.tr_len l; rw [h] at this; simp at this
  obtain ⟨b, x, hx⟩ := List.exists_cons_of_ne_nil hne
  rw [hx]
  simp only [lits, List.flatMap_cons, List.cons_append, List.nil_append, StackMachines.runT, tstep]
  exact run_d m dbl _

theorem run_out (m dbl : Bool) (r : MUC.ORaw) :
    StackMachines.runT (tstep m dbl) fz .a0 r.out = (if dbl then tk (2 * (edgesOf r.n r.tbl).length) else []) ++
      (edgesOf r.n r.tbl).flatMap (mk m) := by
  simp only [MUC.ORaw.out, List.append_assoc]
  rw [run_a, run_b, run_edges, run_thr]
  simp

/-! ## Decoding -/

theorem ub_mk (m : Bool) : ∀ (E : List (ℕ × ℕ)) (w : List Bool),
    UGC.ubC 0 (E.flatMap (mk m) ++ w) =
      E.flatMap (fun e => ReaderC.encLit ⟨e.1, m⟩ ++ ReaderC.encLit ⟨e.2, m⟩) ++ UGC.ubC 0 w
  | [], w => by simp
  | e :: E, w => by
    simp only [List.flatMap_cons, mk, List.append_assoc]
    rw [UGC.ubC_lits, UGC.ubC_tk, UGC.ubC_lits, UGC.ubC_tk, ub_mk m E w]
    simp [ReaderC.encLit, List.append_assoc]

/-- **The converter's function is reader C's word of `cnfC (toC G)`.** -/
theorem conv_spec (G : Output) :
    UGC.ubC 0 (StackMachines.runT δ2 fin2 (.p1 .a0)
      (TM2Keep.enc (MUC.orawOf G).out ++ [false, false] ++ (MUC.orawOf G).out)) =
      ReaderC.encTwoCNF (MU2C.cnfC (MUC.toC G)) := by
  have hm : ∀ (m : Bool) (E : List (ℕ × ℕ)), UGC.ubC 0 (E.flatMap (mk m)) =
      E.flatMap (fun e => ReaderC.encLit ⟨e.1, m⟩ ++ ReaderC.encLit ⟨e.2, m⟩) := fun m E => by
    simpa [UGC.ubC_nil] using ub_mk m E []
  rw [run_p1, run_out, run_out]
  simp only [Bool.false_eq_true, ite_true, ite_false, List.nil_append]
  rw [List.append_assoc, UGC.ubC_tk, ub_mk, hm]
  unfold ReaderC.encTwoCNF
  rw [MU2C.cnfC_length]
  simp only [MU2C.cnfC, List.flatMap_append, List.flatMap_map, List.append_assoc, MU2C.posC, MU2C.negC,
    Function.comp_def]
  rfl

/-! ## The machine -/

noncomputable def tdc : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (StackMachines.runT δ2 fin2 (.p1 .a0)) :=
  StackMachines.transducer δ2 fin2 (.p1 .a0) 4
    (by
      intro q b
      rcases q with s | s | _ | s <;> cases b <;> (try rcases s with _ | _ | _ | _ | _ | _ | _ | _) <;>
        simp [δ2, tstep])
    (by simp [fin2])

/-- **The converter**: the frozen output word to reader C's word of its 2CNF (the `comp` field of `MU2C.Conv2C`). -/
noncomputable def convComp2 :
    TM2ComputableInPolyTime Output.bits ReaderC.encTwoCNF (fun G => MU2C.cnfC (MUC.toC G)) :=
  MUC.retypeOut
    (TM2Compose.Poly'.compPoly
      (TM2Compose.Poly'.compPoly
        (TM2Compose.Poly'.compPoly (MUC.retypeIn MUC.convComp MUC.orawOf MUC.enc_orawOf) TM2Dup.dup) tdc)
      UGC.ubCComp)
    (fun G => conv_spec G)

/-- its tape alphabets are finite (the `fin` field) -/
theorem convComp2_fin : ∀ k, Finite (convComp2.tm.Γ k) :=
  MUC.cfin _ _
    (MUC.cfin _ _ (MUC.cfin _ _ MUC.convComp_fin (fun _ => by change Finite Bool; infer_instance))
      (fun _ => by change Finite Bool; infer_instance))
    UGC.ubCComp_fin

end MU2CC

#print axioms MU2CC.conv_spec
#print axioms MU2CC.convComp2
#print axioms MU2CC.convComp2_fin
