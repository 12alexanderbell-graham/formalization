import Closure.MUXDrop
import Closure.MinUncutBCGlue
import Closure.MinUncutBCInT
import Closure.MinUncutBCChkU
import Closure.VCHCList
import Closure.VCHAGlue
import Closure.UGamesBridgeCLCB

/-!
# O155 reader C's `reading_minuncut_C` ("a C-approximation for Min-UnCut implies P = NP"): the glue (run 2026-12-05T0228Z)

As reader B's `MinUncutBC.inP_of_approx` (run 2026-12-04T1828Z), with reader C's algorithm, which returns one side of
the bipartition as a vertex LIST (repeats allowed). On a frozen binary-3SAT word `w`, with `K = max 2 ⌈C⌉₊`,
`ψ` the frozen formula reader B's total translator writes (`inT K`), `G = R.reduce K ψ`, `l = A (toC G)`:

  `G.bits ↦ enc G.bits ++ [ff,ff] ++ G.bits` (`TM2Dup.dup`)
  `↦ enc (ind l n) ++ [ff,ff] ++ G.bits` (`TM2Keep.keepT` of: `dup ; keepT (convBare ; A ; convList) ; IndM.indComp`)
  `↦ decide (G.uncut S ≤ K · threshold)` (reader B's uncut checker `chkU K`), `S v = (v ∈ l)`.

Reader C's guarantee holds on well-formed graphs (`MUC.toC_WF`) and gives `l`'s entries below `n`; the uncut count of
`l.toFinset` is the frozen uncut count of `S` (`MUC.uncut_toC`) and `optUncut (toC G) = G.opt` (`MUC.optUncut_toC`);
`ClosureMinUncut.approx_decides` and reader B's translator give the decision; `bridgeC_cookLevin` gives `P = NP`.
-/

open Turing OAI OAI.MinUncut OAI.MinUncutGames.BinaryFormula

namespace MUX

theorem indFrm_eq : ∀ l : List Bool, IndM.frm l = MinUncutGames.BinaryEncoding.frame l
  | [] => rfl
  | b :: l => by simp [IndM.frm, MinUncutGames.BinaryEncoding.frame, indFrm_eq l]

/-- The frozen output word after its vertex count. -/
def restOf (G : Output) : List Bool := MUC.tblOf G ++ MinUncutGames.BinaryEncoding.nameBits G.threshold

theorem bits_eq (G : Output) : G.bits = IndM.frm G.vertices.bits ++ restOf G := by
  rw [← MUC.enc_orawOf]
  simp [MUC.ORaw.enc, MUC.orawOf, restOf, MUC.frm_eq_frame, indFrm_eq, MinUncutGames.BinaryEncoding.nameBits]

theorem restOf_big (G : Output) : G.vertices ≤ (restOf G).length := by
  simp only [restOf, List.length_append, MUC.tblOf_length]
  have := Nat.le_mul_self G.vertices
  omega

theorem ind_eq (l : List ℕ) (n : ℕ) : IndM.ind l n = List.ofFn (fun v : Fin n => decide (v.val ∈ l.toFinset)) := by
  rw [List.ofFn_eq_map, IndM.ind, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  funext v
  simp

/-- **Binary 3SAT is in reader C's P, given reader C's `C`-approximation for Min-UnCut on well-formed graphs.** -/
theorem inP_of_approx (R : Reduction) {C : ℝ} (hC : 1 < C)
    (hA : ∃ A : ReaderC.VGraph → List ℕ, ReaderC.PolyTimeFinite ReaderC.encVGraph ReaderC.encList A ∧
      ∀ G : ReaderC.VGraph, G.WF → (∀ v ∈ A G, v < G.n) ∧
        (G.uncut (A G).toFinset : ℝ) ≤ C * (G.optUncut : ℝ)) :
    ReaderC.InP {w | OptimalMaxCut.binary3SAT w} := by
  obtain ⟨A, ⟨hAc, hAfin⟩, hAq'⟩ := hA
  have hAq : ∀ G : Output, (∀ v ∈ A (MUC.toC G), v < G.vertices) ∧
      ((MUC.toC G).uncut (A (MUC.toC G)).toFinset : ℝ) ≤ C * ((MUC.toC G).optUncut : ℝ) :=
    fun G => hAq' _ (MUC.toC_WF G)
  set K := max 2 ⌈C⌉₊ with hK
  let T := MinUncutBC.inT K
  let chk := MinUncutBC.chkU K
  -- the indicator of the algorithm's side, from the frozen output word
  let C1 := TM2Compose.Poly'.compPoly convBare hAc
  let AG := TM2Compose.Poly'.compPoly C1 VCHC.convList
  let Kp := TM2Keep.keepT AG
  let D : TM2ComputableInPolyTime Output.bits (TM2Keep.encK Output.bits) (fun G => (G, G.bits)) :=
    TM2Transducer.ofWord TM2Dup.dup (fun G => rfl)
  let DK := TM2Compose.Poly'.compPoly D Kp
  let inOf : Output → IndM.In := fun G =>
    ⟨A (MUC.toC G), G.vertices, restOf G, fun a ha => (hAq G).1 a ha, restOf_big G⟩
  let DKr : TM2ComputableInPolyTime Output.bits IndM.In.enc inOf := VCHA.retypeOut DK (by
    intro G
    simp [IndM.In.enc, inOf, VCHA.Lw_eq, bits_eq])
  let I := TM2Compose.Poly'.compPoly DKr IndM.indComp
  -- keep the frozen word beside the indicator, then the uncut checker
  let KI := TM2Keep.keepT I
  let D2 := TM2Compose.Poly'.compPoly D KI
  let P := TM2Compose.Poly'.compPoly D2 chk.comp
  let g : Output → Bool := fun G =>
    chk.F (TM2Keep.enc (IndM.ind (A (MUC.toC G)) G.vertices) ++ [false, false] ++ G.bits)
  let P' : TM2ComputableInPolyTime Output.bits (fun b : Bool => [b]) g := VCHA.retypeOut P (fun G => rfl)
  have fC1 : ∀ k, Finite (C1.tm.Γ k) := VCHA.compPoly_finite' _ _ convBare_fin hAfin
  have fAG : ∀ k, Finite (AG.tm.Γ k) := VCHA.compPoly_finite' _ _ fC1 VCHC.convList_fin
  have fKp : ∀ k, Finite (Kp.tm.Γ k) := TM2Keep.keepT_finite AG fAG
  have fD : ∀ k, Finite (D.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fDK : ∀ k, Finite (DK.tm.Γ k) := VCHA.compPoly_finite' _ _ fD fKp
  have fI : ∀ k, Finite (I.tm.Γ k) := VCHA.compPoly_finite' _ _ fDK IndM.indComp_fin
  have fKI : ∀ k, Finite (KI.tm.Γ k) := TM2Keep.keepT_finite I fI
  have fD2 : ∀ k, Finite (D2.tm.Γ k) := VCHA.compPoly_finite' _ _ fD fKI
  have fP : ∀ k, Finite (P.tm.Γ k) := VCHA.compPoly_finite' _ _ fD2 chk.fin
  -- the translator and the frozen machine at `K`
  let h1 : TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun ψ : Formula => inputBits (K, ψ)) (MinUncutBC.F1 T) :=
    TM2Transducer.ofWord T.comp (MinUncutBC.F1_spec T)
  let h12 := TM2Compose.Poly'.compPoly h1 (MinUncutB.frozenAt R K)
  have f12 : ∀ k, Finite (h12.tm.Γ k) :=
    MinUncutB.compPoly_fin h1 (MinUncutB.frozenAt R K) T.fin R.finiteAlphabet
  refine ⟨g ∘ (R.reduce K ∘ MinUncutBC.F1 T), fun w => ?_,
    ⟨TM2Compose.Poly'.compPoly h12 P', VCHA.compPoly_finite' _ _ f12 fP⟩⟩
  -- correctness
  set G := R.reduce K (MinUncutBC.F1 T w) with hG
  set l := A (MUC.toC G) with hl
  let S : Fin G.vertices → Bool := fun v => decide (v.val ∈ l.toFinset)
  have hval : (g ∘ (R.reduce K ∘ MinUncutBC.F1 T)) w = decide (G.uncut S ≤ K * G.threshold) := by
    show chk.F (TM2Keep.enc (IndM.ind l G.vertices) ++ [false, false] ++ G.bits) = _
    rw [ind_eq]
    exact chk.spec G S
  show (g ∘ (R.reduce K ∘ MinUncutBC.F1 T)) w = true ↔ OptimalMaxCut.binary3SAT w
  rw [hval, decide_eq_true_iff, ← MinUncutBC.F1_sat T w]
  refine (ClosureMinUncut.approx_decides R hC.le (MinUncutBC.F1 T w) (G.uncut S)
    (ClosureMinUncut.opt_le_uncut G S) ?_).symm
  have hCS := (hAq G).2
  rw [MUC.uncut_toC, MUC.optUncut_toC] at hCS
  exact hCS

/-- **Reader C's `reading_minuncut_C`**, from the frozen Min-UnCut reduction and Cook–Levin in reader C's model. -/
theorem closure_C_minuncut_C (hmain : Nonempty Reduction) : type_of% @ReaderC.reading_minuncut_C := by
  intro C hC hA
  obtain ⟨R⟩ := hmain
  exact UGamesBridgeCLCB.bridgeC_cookLevin (inP_of_approx R hC hA)

end MUX

#print axioms MUX.inP_of_approx
#print axioms MUX.closure_C_minuncut_C
