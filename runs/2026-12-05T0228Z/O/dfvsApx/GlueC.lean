import Closure.DFXAGlue
import Closure.DFCGlue
import Closure.VCHCList
import Closure.UGamesBridgeCLC

/-!
# O155 reader C's `reading_dfvs_approx` (run 2026-12-05T0228Z)

As reader A's (`GlueA.lean`), with reader C's pieces:
* converter to reader C's digraph word `encDGraph (toC G)`: `zeroK` rewrites OpenAI's word `natBits k ++ G.bits` to
  `natBits 0 ++ G.bits`; run 0228Z's total lenient decoder `DFC.gComp` writes `encDGraphK (toC G, 0)
  = encDGraph (toC G) ++ [false]`; `dropLast` removes the last bit (both one-counter transducers, counter unused);
* reader C's algorithm returns its cover in reader C's list code; `VCHC.convList` rewrites it as reader A's, so the
  indicator machine `IndM.indComp` and the rest of reader A's pipeline apply unchanged;
* P ⊆ NP by the header stripper of `UGamesBridgeCLC` (certificate bound 0).
-/

open Turing OAI OAI.DirectedFeedback StackMachines

namespace DFXC

/-! ## zeroK: `natBits k ++ r ↦ natBits 0 ++ r` -/

def δz : Fin 2 → Bool → Bool → Fin 2 × List Bool × Op
  | 0, true, _ => (0, [], .keep)
  | 0, false, _ => (1, [false], .keep)
  | 1, b, _ => (1, [b], .keep)

def finz : Fin 2 → List Bool := fun _ => []

theorem z_copy : ∀ r : List Bool, runC δz finz 1 0 r = r
  | [] => rfl
  | b :: r => by simp [δz, Op.apply, z_copy r]

theorem z_spec (r : List Bool) : ∀ k : ℕ, runC δz finz 0 0 (natBits k ++ r) = natBits 0 ++ r
  | 0 => by simp [natBits, δz, Op.apply, z_copy]
  | k + 1 => by
    have := z_spec r k
    simp only [natBits, List.replicate_succ, List.cons_append, List.append_assoc] at this ⊢
    simpa [δz, Op.apply] using this

noncomputable def zeroK : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (runC δz finz 0 0) :=
  counterTransducer δz finz 0 1 (fun q b z => by fin_cases q <;> cases b <;> simp [δz]) (fun q => by simp [finz])

theorem zeroK_fin : ∀ k, Finite (zeroK.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

/-! ## dropLast -/

def sb (b : Bool) : Fin 3 := if b then 2 else 1

def δl : Fin 3 → Bool → Bool → Fin 3 × List Bool × Op
  | 0, b, _ => (sb b, [], .keep)
  | 1, b, _ => (sb b, [false], .keep)
  | 2, b, _ => (sb b, [true], .keep)

def finl : Fin 3 → List Bool := fun _ => []

theorem δl_sb (a b : Bool) : δl (sb a) b true = (sb b, [a], .keep) := by
  cases a <;> rfl

theorem l_buf (x : Bool) : ∀ (w : List Bool) (a : Bool), runC δl finl (sb a) 0 (w ++ [x]) = a :: w
  | [], a => by simp [δl_sb, Op.apply, finl]
  | b :: w, a => by
    have := l_buf x w b
    simp [δl_sb, Op.apply, this]

theorem l_spec (x : Bool) : ∀ w : List Bool, runC δl finl 0 0 (w ++ [x]) = w
  | [] => by simp [δl, Op.apply, finl]
  | b :: w => by
    have := l_buf x w b
    simp [δl, Op.apply, this]

noncomputable def dropLast : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (runC δl finl 0 0) :=
  counterTransducer δl finl 0 1 (fun q b z => by fin_cases q <;> cases b <;> simp [δl]) (fun q => by simp [finl])

theorem dropLast_fin : ∀ k, Finite (dropLast.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

/-! ## Reader C's digraph word from OpenAI's gap-instance word -/

theorem parse_zero (I : GapInstance) : DFC.parseD (natBits 0 ++ I.graph.bits) = (DFC.toC I.graph, 0) := by
  have h := DFC.parseD_bits I
  have e1 : ∀ k : ℕ, (DFC.blk (natBits k ++ I.graph.bits)).2 = I.graph.bits := fun k => by rw [DFC.blk_nat]
  have e2 : ∀ k : ℕ, (DFC.blk (natBits k ++ I.graph.bits)).1 = k := fun k => by rw [DFC.blk_nat]
  simp only [GapInstance.bits, DFC.parseD, DFC.parseN, DFC.parseA, DFC.parseM, DFC.restM, DFC.parseK, e1, e2,
    Prod.mk.injEq] at h ⊢
  exact ⟨h.1, trivial⟩

theorem encNum_zero : ReaderC.encNum 0 = [false] := by
  simp [ReaderC.encNum, ReaderC.binDigits]

theorem conv_word (I : GapInstance) :
    runC δl finl 0 0 (ReaderC.encDGraphK (DFC.parseD (runC δz finz 0 0 I.bits))) =
      ReaderC.encDGraph (DFC.toC I.graph) := by
  rw [GapInstance.bits, z_spec, parse_zero]
  simp only [ReaderC.encDGraphK, encNum_zero]
  exact l_spec false _

/-- **Every language in reader C's NP is in reader C's P**, given reader C's `A`-approximation for DFVS. -/
theorem inP_of_approx (hmain : MainStatement) {A : ℝ} (hA : 1 ≤ A)
    (hAp : ∃ B : ReaderC.DGraph → List ℕ, ReaderC.PolyTimeFinite ReaderC.encDGraph ReaderC.encList B ∧
      ∀ G : ReaderC.DGraph, G.WF → (∀ v ∈ B G, v < G.n) ∧ G.IsAcyclicAfter (B G).toFinset ∧
        ((B G).toFinset.card : ℝ) ≤ A * (G.dfvs : ℝ))
    (L : Set (List Bool)) (hL : ReaderC.InNP L) : ReaderC.InP L := by
  obtain ⟨alg, ⟨hac, hafin⟩, hq⟩ := hAp
  set c := ⌈A⌉₊ with hc
  obtain ⟨R⟩ := ClosureDirectedFeedback.gapReduction_ceil hmain hA (DFC.inNP_C L hL)
  -- reader C's digraph word from the frozen gap-instance word
  let c0 := TM2Compose.Poly'.compPoly zeroK DFC.gComp
  let c0' : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun w => ReaderC.encDGraphK (DFC.parseD (runC δz finz 0 0 w))) := DFC.retypeOut c0 (fun w => rfl)
  let c1 := TM2Compose.Poly'.compPoly c0' dropLast
  let conv : TM2ComputableInPolyTime GapInstance.bits ReaderC.encDGraph (fun I => DFC.toC I.graph) :=
    TM2Transducer.ofWord c1 (fun I => conv_word I)
  let AG0 := TM2Compose.Poly'.compPoly conv hac
  let AG := TM2Compose.Poly'.compPoly AG0 VCHC.convList
  let K := TM2Keep.keepT AG
  let D : TM2ComputableInPolyTime GapInstance.bits (TM2Keep.encK GapInstance.bits) (fun I => (I, I.bits)) :=
    TM2Transducer.ofWord TM2Dup.dup (fun I => rfl)
  let DK := TM2Compose.Poly'.compPoly D K
  let T := TM2Compose.Poly'.compPoly DK DFXA.toInd
  let U := TM2Compose.Poly'.compPoly T UGA.ubAComp
  have hlt0 : ∀ I : GapInstance, ∀ a ∈ alg (DFC.toC I.graph), a < I.graph.n :=
    fun I => (hq (DFC.toC I.graph) (DFC.toC_WF I.graph)).1
  let inOf : GapInstance → IndM.In := fun I =>
    ⟨alg (DFC.toC I.graph), I.graph.n, DFXA.restD I, hlt0 I, DFXA.restD_big I⟩
  let Ur : TM2ComputableInPolyTime GapInstance.bits IndM.In.enc inOf := VCHA.retypeOut U (by
    intro I
    show UGA.ubA 0 (runC DFXA.δi DFXA.fini 0 0 (TM2Keep.enc (ReaderA.encList ReaderA.encNat
      (alg (DFC.toC I.graph))) ++ [false, false] ++ I.bits)) = _
    rw [DFXA.bits_split, DFXA.i_spec, DFXA.ubA_toInd]
    simp [IndM.In.enc, inOf, VCHA.Lw_eq, VCHA.frm_eq_encNat])
  let Ind := TM2Compose.Poly'.compPoly Ur IndM.indComp
  let K2 := TM2Keep.keepT Ind
  let DK2 := TM2Compose.Poly'.compPoly D K2
  let P := TM2Compose.Poly'.compPoly DK2 (DFVSB.chk c).comp
  let g : GapInstance → Bool := fun I =>
    (DFVSB.chk c).F (TM2Keep.enc (IndM.ind (alg (DFC.toC I.graph)) I.graph.n) ++ [false, false] ++ I.bits)
  let P' : TM2ComputableInPolyTime GapInstance.bits (fun b : Bool => [b]) g := VCHA.retypeOut P (fun I => rfl)
  have fB : ∀ k, Finite ((TM2Dup.dup).tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fc0 : ∀ k, Finite (c0.tm.Γ k) := VCHA.compPoly_finite' _ _ zeroK_fin DFC.gComp_fin
  have fc1 : ∀ k, Finite (c1.tm.Γ k) := VCHA.compPoly_finite' c0' dropLast fc0 dropLast_fin
  have fAG0 : ∀ k, Finite (AG0.tm.Γ k) := VCHA.compPoly_finite' conv hac fc1 hafin
  have fAG : ∀ k, Finite (AG.tm.Γ k) := VCHA.compPoly_finite' _ _ fAG0 VCHC.convList_fin
  have fK : ∀ k, Finite (K.tm.Γ k) := TM2Keep.keepT_finite AG fAG
  have fDK : ∀ k, Finite (DK.tm.Γ k) := VCHA.compPoly_finite' D K fB fK
  have fT : ∀ k, Finite (T.tm.Γ k) := VCHA.compPoly_finite' _ _ fDK DFXA.toInd_fin
  have fU : ∀ k, Finite (U.tm.Γ k) := VCHA.compPoly_finite' _ _ fT UGA.ubAComp_fin
  have fInd : ∀ k, Finite (Ind.tm.Γ k) := VCHA.compPoly_finite' Ur IndM.indComp fU IndM.indComp_fin
  have fK2 : ∀ k, Finite (K2.tm.Γ k) := TM2Keep.keepT_finite Ind fInd
  have fDK2 : ∀ k, Finite (DK2.tm.Γ k) := VCHA.compPoly_finite' D K2 fB fK2
  have fP : ∀ k, Finite (P.tm.Γ k) := VCHA.compPoly_finite' _ _ fDK2 (DFVSB.chk c).fin
  refine ⟨g ∘ R.construct, fun w => ?_, TM2Compose.Poly'.compPoly R.computation P',
    VCHA.compPoly_finite' R.computation P' R.finiteAlphabet fP⟩
  obtain ⟨hlt, hacyc, hcard⟩ := hq (DFC.toC (R.construct w).graph) (DFC.toC_WF _)
  let F : Finset (Fin (R.construct w).graph.n) :=
    Finset.univ.filter (fun i => i.val ∈ alg (DFC.toC (R.construct w).graph))
  have hFmap : F.map Fin.valEmbedding = (alg (DFC.toC (R.construct w).graph)).toFinset := by
    ext v
    simp only [F, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      List.mem_toFinset]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hv; exact ⟨⟨v, hlt v hv⟩, hv, rfl⟩
  have hFc : F.card = (alg (DFC.toC (R.construct w).graph)).toFinset.card := by rw [← hFmap, Finset.card_map]
  have hfb : (R.construct w).graph.Feedback F := by
    refine (DFC.acyclic_iff _ F).1 ?_
    rw [hFmap]; exact hacyc
  have hval : (g ∘ R.construct) w = decide (F.card ≤ c * (R.construct w).k) := by
    show (DFVSB.chk c).F _ = _
    have hci := VCHA.count_ind (alg (DFC.toC (R.construct w).graph)) (R.construct w).graph.n
      (fun a ha => hlt a ha)
    rw [(DFVSB.chk c).spec, hci, hFc]
  rw [hval, decide_eq_true_iff]
  have hq' : (F.card : ℝ) ≤ A * ((R.construct w).graph.dfvs : ℝ) := by
    rw [hFc, ← DFC.dfvs_toC]; exact hcard
  exact (ClosureDirectedFeedback.approx_decides hA R w F hfb hq').symm

/-- **Reader C's "an `A`-approximation for DFVS gives P = NP"**, from OpenAI's frozen `main`. -/
theorem closure_C_dfvs_approx (hmain : MainStatement) : type_of% @ReaderC.reading_dfvs_approx := by
  intro A hA hAp
  ext L
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, heL, he, hefin⟩
    refine ⟨fun p => e (p.1 ++ p.2), 0, fun x => ?_, UGamesBridgeCL.ofWordIn
      (TM2Compose.Poly'.compPoly UGamesBridgeCLC.strip he)
      (fun p => by obtain ⟨x, c⟩ := p; simp only [Function.comp]; rw [UGamesBridgeCLC.runh_pair]), ?_⟩
    · rw [← heL x]
      constructor
      · intro h; exact ⟨[], by simp, by simpa using h⟩
      · rintro ⟨c, hc, h⟩
        have : c = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst this; simpa using h
    · exact UGamesBridgeCL.compPoly_finite UGamesBridgeCLC.strip he
        (fun _ => by change Finite Bool; infer_instance) hefin
  · intro hL
    exact inP_of_approx hmain hA hAp L hL

end DFXC

#print axioms DFXC.inP_of_approx
#print axioms DFXC.closure_C_dfvs_approx
