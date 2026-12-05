import Closure.MUAGlue
import Closure.MUXFit
import Closure.MinUncutBCGlue
import Closure.MinUncutBCInT
import Closure.MinUncutBCChkU
import Closure.VCHAKeep
import Closure.VCHAGlue
import Closure.UGamesBridgeCLA

/-!
# O155 reader A's `reading_minuncut_approx` ("a C-approximation for Min-UnCut implies P = NP"): glue (run 2026-12-05T0228Z)

As reader B's `MinUncutBC.inP_of_approx` (run 2026-12-04T1828Z), with reader A's algorithm, which returns a SIGN LIST
of any length whose side is `{v < n | l.getD v false}`. On a frozen binary-3SAT word `w`, `K = max 2 ⌈C⌉₊`, `ψ` the
frozen formula of reader B's total translator `inT K`, `G = R.reduce K ψ`, `l = A (toSAU G)`:

  `G.bits ↦ enc G.bits ++ [ff,ff] ++ G.bits` (`TM2Dup.dup`)
  `↦ enc (fit l n) ++ [ff,ff] ++ G.bits` (`TM2Keep.keepT` of: `dup ; keepT (convBareA ; A) ; MUXF.fitComp`)
  `↦ decide (G.uncut S ≤ K · threshold)` (reader B's `chkU K`), `S v = l.getD v false`.

`convBareA = ubA 0 ∘ cut ∘ genU`: run 0228Z's converter writes `tk n ++ edges ++ lits [false] ++ lits (frame thr)`;
the finite-state transducer `δt` stops after the list end `[false, false]`, so reader A's counting machine writes the
bare `encSGraph (toSAU G)`. `bridgeA_cookLevin` gives `P = NP`.
-/

open Turing OAI OAI.MinUncut OAI.MinUncutGames.BinaryFormula

namespace MUXA

noncomputable def retypeIn {α α' β : Type} {ea : α → List Bool} {ea' : α' → List Bool} {eb : β → List Bool}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (g : α' → α) (hg : ∀ a, ea (g a) = ea' a) :
    TM2ComputableInPolyTime ea' eb (f ∘ g) where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun a := by
    have := h.outputsFun (g a)
    rw [hg] at this
    exact this

/-- States: `0` pair head, `1` payload of a `true` pair, `2` payload of a `false` pair, `3` after the list end. -/
def δt : Fin 4 → Bool → Fin 4 × Option Bool
  | 0, true => (1, some true)
  | 0, false => (2, some false)
  | 1, b => (0, some b)
  | 2, true => (0, some true)
  | 2, false => (3, some false)
  | 3, _ => (3, none)

theorem run3 : ∀ w : List Bool, TM2Transducer.run δt 3 w = []
  | [] => rfl
  | b :: w => by simp [TM2Transducer.run, δt, run3 w]

theorem run_tk : ∀ (k : ℕ) (w : List Bool), TM2Transducer.run δt 0 (UGB.tk k ++ w) = UGB.tk k ++ TM2Transducer.run δt 0 w
  | 0, w => by simp [UGB.tk, TM2Transducer.run, δt]
  | k + 1, w => by simp [UGB.tk, TM2Transducer.run, δt, run_tk k w]

theorem run_entries : ∀ (L : List (ℕ × ℕ)) (w : List Bool),
    TM2Transducer.run δt 0 (L.flatMap (fun e => MUA.entryU e.1 e.2) ++ w) =
      L.flatMap (fun e => MUA.entryU e.1 e.2) ++ TM2Transducer.run δt 0 w
  | [], w => by simp
  | e :: L, w => by
    have ih := run_entries L w
    have he : MUA.entryU e.1 e.2 = false :: true :: (UGB.tk e.1 ++ UGB.tk e.2) := by
      simp [MUA.entryU, UGB.lits]
    rw [List.flatMap_cons, List.append_assoc, he, List.cons_append, List.cons_append, List.append_assoc]
    rw [TM2Transducer.run, TM2Transducer.run]
    simp only [δt, Option.toList_some, List.singleton_append]
    rw [run_tk, run_tk, ih]
    simp [List.flatMap_cons, he]

theorem cut_out (G : Output) :
    TM2Transducer.run δt 0 (MUA.rawOfU G).out =
      UGB.tk G.vertices ++ (MCB.edgesOf G.vertices (MUA.tableU G)).flatMap (fun e => MUA.entryU e.1 e.2) ++
        UGB.lits [false] := by
  simp only [MUA.RawU.out, MUA.rawOfU, MUA.streamU, MUA.rowsP_eq _ _ (MUA.tableU_length G), List.append_assoc]
  rw [run_tk, run_entries]
  simp [UGB.lits, TM2Transducer.run, δt, run3]

theorem ubA_bare (G : Output) :
    UGA.ubA 0 (TM2Transducer.run δt 0 (MUA.rawOfU G).out) = ReaderA.encSGraph (MUA.toSAU G) := by
  rw [cut_out]
  have hl : ∀ x, UGA.ubA 0 (UGB.lits x) = x := fun x => by simpa [UGA.ubA_nil] using UGA.ubA_lits 0 x []
  simp only [List.append_assoc]
  rw [UGA.ubA_tk, MUA.ubA_entries, hl]
  simp [ReaderA.encSGraph, ReaderA.encList, MUA.toSAU, List.append_assoc]

/-- **Frozen Min-UnCut output word to reader A's bare graph code.** -/
noncomputable def convBareA : TM2ComputableInPolyTime Output.bits ReaderA.encSGraph MUA.toSAU :=
  VCHA.retypeOut
    (TM2Compose.Poly'.compPoly
      (TM2Compose.Poly'.compPoly (retypeIn MUA.genU MUA.rawOfU MUA.enc_rawOfU)
        (TM2Transducer.computable δt 0))
      UGA.ubAComp)
    (fun G => ubA_bare G)

theorem convBareA_fin : ∀ k, Finite (convBareA.tm.Γ k) :=
  VCHA.compPoly_finite' _ _ (VCHA.compPoly_finite' _ _ MUA.genU_fin (fun _ => by change Finite Bool; infer_instance))
    UGA.ubAComp_fin

theorem fFrm_eq : ∀ l : List Bool, MUXF.frm l = MinUncutGames.BinaryEncoding.frame l
  | [] => rfl
  | b :: l => by simp [MUXF.frm, MinUncutGames.BinaryEncoding.frame, fFrm_eq l]

def restOf (G : Output) : List Bool := MUA.tableU G ++ MinUncutGames.BinaryEncoding.nameBits G.threshold

theorem bits_eq (G : Output) : G.bits = MUXF.frm G.vertices.bits ++ restOf G := by
  rw [← MUA.enc_rawOfU]
  simp [MUA.RawU.enc, MUA.rawOfU, restOf, MUA.frm_eq_frame, fFrm_eq, MinUncutGames.BinaryEncoding.nameBits]

theorem restOf_big (G : Output) : G.vertices ≤ (restOf G).length := by
  simp only [restOf, List.length_append, MUA.tableU_length]
  have := Nat.le_mul_self G.vertices
  omega

theorem wl_eq (l : List Bool) : MUXF.wl l = ReaderA.encList ReaderA.encBool l := by
  simp [MUXF.wl, ReaderA.encList, ReaderA.encBool]

theorem fit_eq (l : List Bool) (n : ℕ) : MUXF.fit l n = List.ofFn (fun v : Fin n => l.getD v.val false) := by
  rw [List.ofFn_eq_map, MUXF.fit, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- **Binary 3SAT is in reader A's P, given reader A's `C`-approximation for Min-UnCut.** -/
theorem inP_of_approx (R : Reduction) {C : ℝ} (hC : 1 < C) (hA : ReaderA.UncutApprox C) :
    ReaderA.InP {w | OptimalMaxCut.binary3SAT w} := by
  obtain ⟨A, ⟨hAc, hAfin⟩, hAq⟩ := hA
  set K := max 2 ⌈C⌉₊ with hK
  let T := MinUncutBC.inT K
  let chk := MinUncutBC.chkU K
  let AG := TM2Compose.Poly'.compPoly convBareA hAc
  let Kp := TM2Keep.keepT AG
  let D : TM2ComputableInPolyTime Output.bits (TM2Keep.encK Output.bits) (fun G => (G, G.bits)) :=
    TM2Transducer.ofWord TM2Dup.dup (fun G => rfl)
  let DK := TM2Compose.Poly'.compPoly D Kp
  let inOf : Output → MUXF.In := fun G => ⟨A (MUA.toSAU G), G.vertices, restOf G, restOf_big G⟩
  let DKr : TM2ComputableInPolyTime Output.bits MUXF.In.enc inOf := VCHA.retypeOut DK (by
    intro G
    simp [MUXF.In.enc, inOf, wl_eq, bits_eq])
  let I := TM2Compose.Poly'.compPoly DKr MUXF.fitComp
  let KI := TM2Keep.keepT I
  let D2 := TM2Compose.Poly'.compPoly D KI
  let P := TM2Compose.Poly'.compPoly D2 chk.comp
  let g : Output → Bool := fun G =>
    chk.F (TM2Keep.enc (MUXF.fit (A (MUA.toSAU G)) G.vertices) ++ [false, false] ++ G.bits)
  let P' : TM2ComputableInPolyTime Output.bits ReaderA.encBool g := VCHA.retypeOut P (fun G => rfl)
  have fAG : ∀ k, Finite (AG.tm.Γ k) := VCHA.compPoly_finite' _ _ convBareA_fin hAfin
  have fKp : ∀ k, Finite (Kp.tm.Γ k) := TM2Keep.keepT_finite AG fAG
  have fD : ∀ k, Finite (D.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fDK : ∀ k, Finite (DK.tm.Γ k) := VCHA.compPoly_finite' _ _ fD fKp
  have fI : ∀ k, Finite (I.tm.Γ k) := VCHA.compPoly_finite' _ _ fDK MUXF.fitComp_fin
  have fKI : ∀ k, Finite (KI.tm.Γ k) := TM2Keep.keepT_finite I fI
  have fD2 : ∀ k, Finite (D2.tm.Γ k) := VCHA.compPoly_finite' _ _ fD fKI
  have fP : ∀ k, Finite (P.tm.Γ k) := VCHA.compPoly_finite' _ _ fD2 chk.fin
  let h1 : TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun ψ : Formula => inputBits (K, ψ)) (MinUncutBC.F1 T) :=
    TM2Transducer.ofWord T.comp (MinUncutBC.F1_spec T)
  let h12 := TM2Compose.Poly'.compPoly h1 (MinUncutB.frozenAt R K)
  have f12 : ∀ k, Finite (h12.tm.Γ k) :=
    MinUncutB.compPoly_fin h1 (MinUncutB.frozenAt R K) T.fin R.finiteAlphabet
  refine ⟨g ∘ (R.reduce K ∘ MinUncutBC.F1 T),
    ⟨TM2Compose.Poly'.compPoly h12 P', VCHA.compPoly_finite' _ _ f12 fP⟩, fun w => ?_⟩
  set G := R.reduce K (MinUncutBC.F1 T w) with hG
  set l := A (MUA.toSAU G) with hl
  let S : Fin G.vertices → Bool := fun v => l.getD v.val false
  have hval : (g ∘ (R.reduce K ∘ MinUncutBC.F1 T)) w = decide (G.uncut S ≤ K * G.threshold) := by
    show chk.F (TM2Keep.enc (MUXF.fit l G.vertices) ++ [false, false] ++ G.bits) = _
    rw [fit_eq]
    exact chk.spec G S
  show OptimalMaxCut.binary3SAT w ↔ (g ∘ (R.reduce K ∘ MinUncutBC.F1 T)) w = true
  rw [hval, decide_eq_true_iff, ← MinUncutBC.F1_sat T w]
  refine (ClosureMinUncut.approx_decides R hC.le (MinUncutBC.F1 T w) (G.uncut S)
    (ClosureMinUncut.opt_le_uncut G S) ?_)
  have hCS := hAq (MUA.toSAU G)
  rw [MUA.uncut_toSAU, MUA.optUncut_toSAU] at hCS
  have hS : (fun u : Fin G.vertices => decide (u.val ∈ (MUA.toSAU G).sideSet l)) = S := by
    funext u
    simp [ReaderA.SGraph.sideSet, MUA.toSAU, S]
  rw [hS] at hCS
  exact hCS

/-- **Reader A's `reading_minuncut_approx`**, from the frozen Min-UnCut reduction and Cook–Levin in reader A's model. -/
theorem closure_A_minuncut_approx (hmain : Nonempty Reduction) : type_of% @ReaderA.reading_minuncut_approx := by
  intro C hC hA
  obtain ⟨R⟩ := hmain
  exact UGamesBridgeCLA.bridgeA_cookLevin (inP_of_approx R hC hA)

end MUXA

#print axioms MUXA.convBareA
#print axioms MUXA.inP_of_approx
#print axioms MUXA.closure_A_minuncut_approx
