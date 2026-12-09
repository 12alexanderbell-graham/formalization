import Closure.MU2ACnf
import Closure.MUAGlue
import Closure.TM2Dup

/-!
# O155 reader A's `reading_minuncut_2cnf`: the converter (run 2026-12-09T0028Z)

A polynomial-time machine from the frozen Min-UnCut output word `G.bits` to reader A's word of its 2CNF,
`encFormula2 (cnfA (toSAU G))` (reader A's version of today's `mu2cnfC/Conv.lean`, reader C).

  `G.bits ↦ o = (rawOfU G).out` (run 0228Z's `MUA.genU`: the pair stream
     `tk n ++ edges.flatMap entryU ++ lits [false] ++ lits (frm thr)`, `entryU u v = lits [true] ++ tk u ++ tk v`)
  `↦ enc o ++ [ff, ff] ++ o` (`TM2Dup.dup`)
  `↦ pos ++ neg ++ lits [false]` (one finite-state transducer `δ2`: on the pair-coded first copy it runs `tstep false`,
     on the plain second copy `tstep true`; `tstep m` skips `n`, writes `lits [true] ++ tk u ++ lits [m] ++ tk v ++
     lits [m]` per edge, at the list end writes `lits [false]` iff `m` (only after the second copy), drops the
     threshold)
  `↦ encFormula2 (cnfA (toSAU G))` (reader A's counting machine `UGA.ubAComp`).

`cnfA` lists the positive clause of every edge, then the negative ones (a literal is `encNat var ++ [neg]`), which is
exactly the order the two copies produce.
-/

open Turing UGB MCB OAI OAI.MinUncut

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MU2AC

/-- Change the input encoding of a machine (same machine, same words). -/
noncomputable def retypeIn {α α' β : Type} {ea : α → List Bool} {ea' : α' → List Bool} {eb : β → List Bool}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (g : α' → α) (hg : ∀ a, ea (g a) = ea' a) :
    TM2ComputableInPolyTime ea' eb (f ∘ g) where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun a := by
    have := h.outputsFun (g a)
    rw [hg] at this
    exact this

/-- States of the pair-stream rewriter: `a0 a1` skip the vertex count, `c0 c1` the head of an entry (or of the list
end), `u0 u1` copy the first endpoint, `v0 v1` the second, `d` drop the rest (the threshold). -/
inductive TS | a0 | a1 | c0 | c1 | u0 | u1 | v0 | v1 | d
  deriving DecidableEq

/-- (written out: `deriving Fintype` on this enumeration fails at the pin, `enumList_nodup` type mismatch) -/
instance : Fintype TS :=
  ⟨{.a0, .a1, .c0, .c1, .u0, .u1, .v0, .v1, .d}, by intro x; cases x <;> simp⟩

/-- One step of the rewriter; `m` is the literal sign written after every endpoint, and the list end is written
(`lits [false]`) iff `m`. -/
def tstep (m : Bool) : TS → Bool → TS × List Bool
  | .a0, _ => (.a1, [])
  | .a1, true => (.a0, [])
  | .a1, false => (.c0, [])
  | .c0, _ => (.c1, [])
  | .c1, true => (.u0, [false, true])
  | .c1, false => (.d, if m then [false, false] else [])
  | .u0, _ => (.u1, [true])
  | .u1, true => (.u0, [true])
  | .u1, false => (.v0, [false, false, m])
  | .v0, _ => (.v1, [true])
  | .v1, true => (.v0, [true])
  | .v1, false => (.c0, [false, false, m])
  | .d, _ => (.d, [])

/-- States of the whole transducer: `p1 s`/`p1b s` read the pair-coded first copy (`[true, b]` per bit), `sp` the
second bit of the separator `[false, false]`, `p2 s` the plain second copy. -/
inductive Q2 | p1 (s : TS) | p1b (s : TS) | sp | p2 (s : TS)
  deriving DecidableEq, Fintype

def δ2 : Q2 → Bool → Q2 × List Bool
  | .p1 s, true => (.p1b s, [])
  | .p1 _, false => (.sp, [])
  | .p1b s, b => (.p1 (tstep false s b).1, (tstep false s b).2)
  | .sp, _ => (.p2 .a0, [])
  | .p2 s, b => (.p2 (tstep true s b).1, (tstep true s b).2)

def fin2 : Q2 → List Bool := fun _ => []

/-- the rewriter's final output (none) -/
def fz : TS → List Bool := fun _ => []

theorem run_p2 : ∀ (s : TS) (w : List Bool), StackMachines.runT δ2 fin2 (.p2 s) w = StackMachines.runT (tstep true) fz s w
  | s, [] => rfl
  | s, b :: w => by
    simp only [StackMachines.runT, δ2]
    rw [run_p2]

theorem run_p1 : ∀ (o : List Bool) (s : TS) (r : List Bool),
    StackMachines.runT δ2 fin2 (.p1 s) (TM2Keep.enc o ++ [false, false] ++ r) =
      StackMachines.runT (tstep false) fz s o ++ StackMachines.runT (tstep true) fz .a0 r
  | [], s, r => by
    simp [TM2Keep.enc, StackMachines.runT, δ2, fin2, fz, run_p2]
  | b :: o, s, r => by
    have ih := run_p1 o (tstep false s b).1 r
    simp only [TM2Keep.enc, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    simp only [StackMachines.runT, δ2, List.nil_append, List.append_assoc] at ih ⊢
    rw [ih]

/-! ## The rewriter on the pair stream -/

theorem run_d (m : Bool) : ∀ w : List Bool, StackMachines.runT (tstep m) fz .d w = []
  | [] => rfl
  | b :: w => by simp only [StackMachines.runT, tstep, List.nil_append]; exact run_d m w

theorem run_a (m : Bool) : ∀ (n : ℕ) (w : List Bool), StackMachines.runT (tstep m) fz .a0 (tk n ++ w) = StackMachines.runT (tstep m) fz .c0 w
  | 0, w => by simp [tk, StackMachines.runT, tstep]
  | n + 1, w => by
    simp only [tk, List.cons_append, StackMachines.runT, tstep, List.nil_append]
    exact run_a m n w

theorem run_v (m : Bool) : ∀ (k : ℕ) (w : List Bool), StackMachines.runT (tstep m) fz .v0 (tk k ++ w) = tk k ++ lits [m] ++ StackMachines.runT (tstep m) fz .c0 w
  | 0, w => by simp [tk, lits, StackMachines.runT, tstep]
  | k + 1, w => by
    simp only [tk, List.cons_append, StackMachines.runT, tstep, List.nil_append]
    rw [run_v m k w]
    try simp

theorem run_u (m : Bool) : ∀ (k : ℕ) (w : List Bool), StackMachines.runT (tstep m) fz .u0 (tk k ++ w) = tk k ++ lits [m] ++ StackMachines.runT (tstep m) fz .v0 w
  | 0, w => by simp [tk, lits, StackMachines.runT, tstep]
  | k + 1, w => by
    simp only [tk, List.cons_append, StackMachines.runT, tstep, List.nil_append]
    rw [run_u m k w]
    try simp

/-- a clause: `lits [true]` (an item of the list), the endpoints, each followed by the literal sign `m` -/
def mk (m : Bool) (e : ℕ × ℕ) : List Bool := lits [true] ++ tk e.1 ++ lits [m] ++ tk e.2 ++ lits [m]

theorem run_entry (m : Bool) (u v : ℕ) (w : List Bool) :
    StackMachines.runT (tstep m) fz .c0 (MUA.entryU u v ++ w) = mk m (u, v) ++ StackMachines.runT (tstep m) fz .c0 w := by
  have he : MUA.entryU u v ++ w = false :: true :: (tk u ++ (tk v ++ w)) := by
    simp [MUA.entryU, lits, List.append_assoc]
  rw [he]
  simp only [StackMachines.runT, tstep, List.nil_append]
  rw [run_u, run_v]
  simp [mk, lits, List.append_assoc]

theorem run_edges (m : Bool) : ∀ (E : List (ℕ × ℕ)) (w : List Bool),
    StackMachines.runT (tstep m) fz .c0 (E.flatMap (fun e => MUA.entryU e.1 e.2) ++ w) = E.flatMap (mk m) ++ StackMachines.runT (tstep m) fz .c0 w
  | [], w => by simp
  | e :: E, w => by
    simp only [List.flatMap_cons, List.append_assoc]
    rw [run_entry, run_edges m E w]

theorem run_end (m : Bool) (w : List Bool) :
    StackMachines.runT (tstep m) fz .c0 (lits [false] ++ w) = if m then lits [false] else [] := by
  simp only [lits, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    StackMachines.runT, tstep]
  rw [run_d]
  cases m <;> simp

theorem run_out (m : Bool) (r : MUA.RawU) :
    StackMachines.runT (tstep m) fz .a0 r.out = (edgesOf r.n r.tbl).flatMap (mk m) ++ (if m then lits [false] else []) := by
  simp only [MUA.RawU.out, MUA.streamU, MUA.rowsP_eq _ _ r.len, List.append_assoc]
  rw [run_a, run_edges, run_end]

theorem run_out_f (r : MUA.RawU) :
    StackMachines.runT (tstep false) fz .a0 r.out = (edgesOf r.n r.tbl).flatMap (mk false) := by
  simpa using run_out false r

theorem run_out_t (r : MUA.RawU) :
    StackMachines.runT (tstep true) fz .a0 r.out = (edgesOf r.n r.tbl).flatMap (mk true) ++ lits [false] := by
  simpa using run_out true r

/-! ## Decoding -/

theorem ub_mk (m : Bool) : ∀ (E : List (ℕ × ℕ)) (w : List Bool),
    UGA.ubA 0 (E.flatMap (mk m) ++ w) =
      E.flatMap (fun e => true :: (ReaderA.encLit ⟨e.1, m⟩ ++ ReaderA.encLit ⟨e.2, m⟩)) ++ UGA.ubA 0 w
  | [], w => by simp
  | e :: E, w => by
    simp only [List.flatMap_cons, mk, List.append_assoc]
    rw [UGA.ubA_lits, UGA.ubA_tk, UGA.ubA_lits, UGA.ubA_tk, UGA.ubA_lits, ub_mk m E w]
    simp [ReaderA.encLit, ReaderA.encBool, List.append_assoc]

theorem ubA_end : UGA.ubA 0 (lits [false]) = [false] := by
  simpa [UGA.ubA_nil] using UGA.ubA_lits 0 [false] []

/-- **The converter's function is reader A's word of `cnfA (toSAU G)`.** -/
theorem conv_spec (G : Output) :
    UGA.ubA 0 (StackMachines.runT δ2 fin2 (.p1 .a0)
      (TM2Keep.enc (MUA.rawOfU G).out ++ [false, false] ++ (MUA.rawOfU G).out)) =
      ReaderA.encFormula2 (MU2A.cnfA (MUA.toSAU G)) := by
  rw [run_p1, run_out_f, run_out_t, ub_mk, ub_mk, ubA_end]
  simp only [ReaderA.encFormula2, ReaderA.encList, MU2A.cnfA, List.flatMap_append, List.flatMap_map,
    List.append_assoc]
  rfl

/-! ## The machine -/

noncomputable def tdc : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (StackMachines.runT δ2 fin2 (.p1 .a0)) :=
  StackMachines.transducer δ2 fin2 (.p1 .a0) 3
    (by
      intro q b
      rcases q with s | s | _ | s <;> cases b <;> (try rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
        simp [δ2, tstep])
    (by simp [fin2])

/-- **The converter**: the frozen output word to reader A's word of its 2CNF. -/
noncomputable def convA :
    TM2ComputableInPolyTime Output.bits ReaderA.encFormula2 (fun G => MU2A.cnfA (MUA.toSAU G)) :=
  MUA.retypeO _
    (TM2Compose.Poly'.compPoly
      (TM2Compose.Poly'.compPoly
        (TM2Compose.Poly'.compPoly (retypeIn MUA.genU MUA.rawOfU MUA.enc_rawOfU) TM2Dup.dup) tdc)
      UGA.ubAComp)
    (fun G => (conv_spec G).symm)

/-- its tape alphabets are finite -/
theorem convA_fin : ∀ k, Finite (convA.tm.Γ k) :=
  MUA.compPoly_fin _ _
    (MUA.compPoly_fin _ _ (MUA.compPoly_fin _ _ MUA.genU_fin (fun _ => by change Finite Bool; infer_instance))
      (fun _ => by change Finite Bool; infer_instance))
    UGA.ubAComp_fin

end MU2AC

#print axioms MU2AC.conv_spec
#print axioms MU2AC.convA
#print axioms MU2AC.convA_fin
