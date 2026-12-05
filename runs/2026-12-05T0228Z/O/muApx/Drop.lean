import Closure.MUCGlue
import Closure.TM2Transducer
import Closure.TM2Compose

/-!
# O155 reader C, Min-UnCut approximation: the frozen graph in reader C's BARE graph code (run 2026-12-05T0228Z)

Reader C's algorithm reads `encVGraph G` (no threshold). Run 0228Z's converter `MUC.convComp` writes the pair stream
`tk n ++ tk E ++ edges ++ lits (tr thr.bits)`: every count is a `[true, _]` pair, the threshold the only `[false, _]`
pairs. A finite-state transducer that drops the `[false, b]` pairs (`δd`) leaves the bare graph stream, and reader C's
counting machine `UGC.ubCComp` writes `encVGraph (toC G)`.
-/

open Turing OAI OAI.MinUncut

namespace MUX

/-- States: `0` expects a pair head, `1` copies the payload of a `true` pair, `2` drops the payload of a `false` pair. -/
def δd : Fin 3 → Bool → Fin 3 × Option Bool
  | 0, true => (1, some true)
  | 0, false => (2, none)
  | 1, b => (0, some b)
  | 2, _ => (0, none)

theorem run_tk : ∀ (k : ℕ) (w : List Bool), TM2Transducer.run δd 0 (UGB.tk k ++ w) = UGB.tk k ++ TM2Transducer.run δd 0 w
  | 0, w => by simp [UGB.tk, TM2Transducer.run, δd]
  | k + 1, w => by simp [UGB.tk, TM2Transducer.run, δd, run_tk k w]

theorem run_lits : ∀ (x w : List Bool), TM2Transducer.run δd 0 (UGB.lits x ++ w) = TM2Transducer.run δd 0 w
  | [], w => by simp [UGB.lits]
  | b :: x, w => by
    have := run_lits x w
    simp only [UGB.lits] at this
    simp [UGB.lits, TM2Transducer.run, δd, this]

theorem run_pcs : ∀ (E : List (ℕ × ℕ)) (w : List Bool),
    TM2Transducer.run δd 0 (E.flatMap MUC.pc ++ w) = E.flatMap MUC.pc ++ TM2Transducer.run δd 0 w
  | [], w => by simp
  | e :: E, w => by
    simp only [List.flatMap_cons, List.append_assoc, MUC.pc]
    rw [run_tk, run_tk, run_pcs E w]

theorem drop_out (r : MUC.ORaw) :
    TM2Transducer.run δd 0 r.out =
      UGB.tk r.n ++ UGB.tk (MCB.edgesOf r.n r.tbl).length ++ (MCB.edgesOf r.n r.tbl).flatMap MUC.pc := by
  have h := run_lits (MUC.tr r.thr.bits) []
  simp only [List.append_nil] at h
  simp only [MUC.ORaw.out, List.append_assoc]
  rw [run_tk, run_tk, run_pcs, h]
  simp [TM2Transducer.run]

theorem ubC_bare (G : Output) :
    UGC.ubC 0 (TM2Transducer.run δd 0 (MUC.orawOf G).out) = ReaderC.encVGraph (MUC.toC G) := by
  rw [drop_out]
  have hE : ∀ E : List (ℕ × ℕ), ∀ w, UGC.ubC 0 (E.flatMap MUC.pc ++ w) =
      E.flatMap (fun e => ReaderC.encNum e.1 ++ ReaderC.encNum e.2) ++ UGC.ubC 0 w := by
    intro E; induction E with
    | nil => intro w; simp
    | cons e E ih => intro w; simp [List.flatMap_cons, MUC.pc, UGC.ubC_tk, ih, List.append_assoc]
  have := hE ((MCB.edgesOf (MUC.orawOf G).n (MUC.orawOf G).tbl)) []
  simp only [List.append_nil, UGC.ubC_nil] at this
  simp only [List.append_assoc, UGC.ubC_tk, this]
  simp [ReaderC.encVGraph, MUC.toC, MUC.orawOf]

/-- **Frozen Min-UnCut output word to reader C's bare graph code** (`ubC 0 ∘ drop ∘ convComp`). -/
noncomputable def convBare : TM2ComputableInPolyTime Output.bits ReaderC.encVGraph MUC.toC :=
  MUC.retypeOut
    (TM2Compose.Poly'.compPoly
      (TM2Compose.Poly'.compPoly (MUC.retypeIn MUC.convComp MUC.orawOf MUC.enc_orawOf)
        (TM2Transducer.computable δd 0))
      UGC.ubCComp)
    (fun G => ubC_bare G)

theorem convBare_fin : ∀ k, Finite (convBare.tm.Γ k) :=
  MUC.cfin _ _ (MUC.cfin _ _ MUC.convComp_fin (fun _ => by change Finite Bool; infer_instance)) UGC.ubCComp_fin

end MUX

#print axioms MUX.convBare
#print axioms MUX.convBare_fin
