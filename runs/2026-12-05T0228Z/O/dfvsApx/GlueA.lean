import Closure.DFXMach
import Closure.VCHAGlue
import Closure.DFVSBChk
import Closure.DFVS

/-!
# O155 reader A's `reading_dfvs_approx` (run 2026-12-05T0228Z)

"A deterministic polynomial-time `A`-approximation for DFVS (`A ≥ 1`; on every digraph a list of vertices, possibly
with repeats, whose set is a feedback set of size at most `A · DFVS`) gives `P = NP`."

NP ⊆ P: for `L` in reader A's NP, `L` is in the challenge's NP (`DFVSA.inNP_A`); OpenAI's frozen `main` at the natural
factor `c = ⌈A⌉₊` gives a gap reduction `R`. On every word `w`, with `I = R.construct w`:

  `I.bits ↦ enc I.bits ++ ff ff ++ I.bits` (`dup`) `↦ enc (ind S n) ++ ff ff ++ I.bits` (`keepT` of the indicator
  pipeline) `↦ #true ≤ c · k` (reader B's checker `DFVSB.chk c`),

where the indicator pipeline is `dup ; keepT (conv ; alg) ; toInd ; ubAComp ; IndM.indComp` and `conv = DFVSA.comp ;
dropK ; ubAComp` writes reader A's digraph word. `#true (ind S n) = |S.toFinset|`, and
`ClosureDirectedFeedback.approx_decides` turns the comparison into `w ∈ L`. P ⊆ NP: the verifier ignores the
certificate (`UGamesBridgeCL.proj`). No Cook–Levin is needed: the frozen statement reduces every NP language.
-/

open Turing OAI OAI.DirectedFeedback StackMachines

namespace DFXA

/-- The frozen gap-instance word after `natBits k ++ natBits n`. -/
def restD (I : GapInstance) : List Bool :=
  (List.range I.graph.n).flatMap DFVSA.nb ++ (DFVSA.nb I.graph.arcs.length ++ DFVSA.arcsB (DFVSA.arcsN I.graph))

theorem bits_split (I : GapInstance) : I.bits = natBits I.k ++ (natBits I.graph.n ++ restD I) := by
  rw [DFVSA.bits_eq]; rfl

theorem restD_big (I : GapInstance) : I.graph.n ≤ (restD I).length := by
  have h : ∀ L : List ℕ, L.length ≤ (L.flatMap DFVSA.nb).length := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih => simp [List.flatMap_cons, DFVSA.nb, natBits]; omega
  have := h (List.range I.graph.n)
  simp only [List.length_range] at this
  simp only [restD, List.length_append]; omega

/-- **Every language in reader A's NP is in reader A's P**, given reader A's `A`-approximation for DFVS. -/
theorem inP_of_approx (hmain : MainStatement) {A : ℝ} (hA : 1 ≤ A) (hAp : ReaderA.DFVSApprox A)
    (L : Set (List Bool)) (hL : L ∈ ReaderA.ClassNP) : ReaderA.InP L := by
  obtain ⟨alg, ⟨hac, hafin⟩, hq⟩ := hAp
  set c := ⌈A⌉₊ with hc
  obtain ⟨R⟩ := ClosureDirectedFeedback.gapReduction_ceil hmain hA (DFVSA.inNP_A L hL)
  -- reader A's digraph word from the frozen gap-instance word
  let c1 := TM2Compose.Poly'.compPoly DFVSA.comp dropK
  let c2 := TM2Compose.Poly'.compPoly c1 UGA.ubAComp
  let conv : TM2ComputableInPolyTime GapInstance.bits ReaderA.encDigraph (fun I => DFVSA.toDA I.graph) :=
    VCHA.retypeOut c2 (fun I => by
      show UGA.ubA 0 (runC δd find 0 0 (DFVSA.streamD I)) = _
      rw [d_stream, ubA_streamG])
  let AG := TM2Compose.Poly'.compPoly conv hac
  let K := TM2Keep.keepT AG
  let D : TM2ComputableInPolyTime GapInstance.bits (TM2Keep.encK GapInstance.bits) (fun I => (I, I.bits)) :=
    TM2Transducer.ofWord TM2Dup.dup (fun I => rfl)
  let DK := TM2Compose.Poly'.compPoly D K
  let T := TM2Compose.Poly'.compPoly DK toInd
  let U := TM2Compose.Poly'.compPoly T UGA.ubAComp
  let inOf : GapInstance → IndM.In := fun I =>
    ⟨alg (DFVSA.toDA I.graph), I.graph.n, restD I, fun a ha => (hq (DFVSA.toDA I.graph)).1 a ha, restD_big I⟩
  let Ur : TM2ComputableInPolyTime GapInstance.bits IndM.In.enc inOf := VCHA.retypeOut U (by
    intro I
    show UGA.ubA 0 (runC δi fini 0 0 (TM2Keep.enc (ReaderA.encList ReaderA.encNat (alg (DFVSA.toDA I.graph))) ++
      [false, false] ++ I.bits)) = _
    rw [bits_split, i_spec, ubA_toInd]
    simp [IndM.In.enc, inOf, VCHA.Lw_eq, VCHA.frm_eq_encNat])
  let Ind := TM2Compose.Poly'.compPoly Ur IndM.indComp
  let K2 := TM2Keep.keepT Ind
  let DK2 := TM2Compose.Poly'.compPoly D K2
  let P := TM2Compose.Poly'.compPoly DK2 (DFVSB.chk c).comp
  let g : GapInstance → Bool := fun I =>
    (DFVSB.chk c).F (TM2Keep.enc (IndM.ind (alg (DFVSA.toDA I.graph)) I.graph.n) ++ [false, false] ++ I.bits)
  let P' : TM2ComputableInPolyTime GapInstance.bits ReaderA.encBool g := VCHA.retypeOut P (fun I => rfl)
  have fB : ∀ k, Finite ((TM2Dup.dup).tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fc1 : ∀ k, Finite (c1.tm.Γ k) := VCHA.compPoly_finite' _ _ DFVSA.comp_fin dropK_fin
  have fc2 : ∀ k, Finite (c2.tm.Γ k) := VCHA.compPoly_finite' _ _ fc1 UGA.ubAComp_fin
  have fAG : ∀ k, Finite (AG.tm.Γ k) := VCHA.compPoly_finite' conv hac fc2 hafin
  have fK : ∀ k, Finite (K.tm.Γ k) := TM2Keep.keepT_finite AG fAG
  have fDK : ∀ k, Finite (DK.tm.Γ k) := VCHA.compPoly_finite' D K fB fK
  have fT : ∀ k, Finite (T.tm.Γ k) := VCHA.compPoly_finite' _ _ fDK toInd_fin
  have fU : ∀ k, Finite (U.tm.Γ k) := VCHA.compPoly_finite' _ _ fT UGA.ubAComp_fin
  have fInd : ∀ k, Finite (Ind.tm.Γ k) := VCHA.compPoly_finite' Ur IndM.indComp fU IndM.indComp_fin
  have fK2 : ∀ k, Finite (K2.tm.Γ k) := TM2Keep.keepT_finite Ind fInd
  have fDK2 : ∀ k, Finite (DK2.tm.Γ k) := VCHA.compPoly_finite' D K2 fB fK2
  have fP : ∀ k, Finite (P.tm.Γ k) := VCHA.compPoly_finite' _ _ fDK2 (DFVSB.chk c).fin
  refine ⟨g ∘ R.construct, ⟨TM2Compose.Poly'.compPoly R.computation P',
    VCHA.compPoly_finite' R.computation P' R.finiteAlphabet fP⟩, fun w => ?_⟩
  set I := R.construct w with hI
  obtain ⟨hlt, hacyc, hcard⟩ := hq (DFVSA.toDA I.graph)
  let F : Finset (Fin I.graph.n) := Finset.univ.filter (fun i => i.val ∈ alg (DFVSA.toDA I.graph))
  have hFmap : F.map Fin.valEmbedding = (alg (DFVSA.toDA I.graph)).toFinset := by
    ext v
    simp only [F, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      List.mem_toFinset]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hv; exact ⟨⟨v, hlt v hv⟩, hv, rfl⟩
  have hFc : F.card = (alg (DFVSA.toDA I.graph)).toFinset.card := by rw [← hFmap, Finset.card_map]
  have hfb : I.graph.Feedback F := by
    refine (DFVSB.isFVS_toD _ F).1 ((DFVSA.acyc_iff _ F).1 ?_)
    rw [hFmap]; exact hacyc
  have hval : (g ∘ R.construct) w = decide (F.card ≤ c * I.k) := by
    show (DFVSB.chk c).F _ = _
    have hci := VCHA.count_ind (alg (DFVSA.toDA (R.construct w).graph)) (R.construct w).graph.n
      (fun a ha => hlt a ha)
    rw [(DFVSB.chk c).spec, hci, hFc]
  rw [hval, decide_eq_true_iff]
  have hq' : (F.card : ℝ) ≤ A * ((R.construct w).graph.dfvs : ℝ) := by
    rw [hFc, ← DFVSA.dfvs_toDA]; exact hcard
  exact ClosureDirectedFeedback.approx_decides hA R w F hfb hq'

/-- **Reader A's "an `A`-approximation for DFVS gives P = NP"**, from OpenAI's frozen `main`. -/
theorem closure_A_dfvs_approx (hmain : MainStatement) : type_of% @ReaderA.reading_dfvs_approx := by
  intro A hA hAp
  ext L
  simp only [ReaderA.ClassP, ReaderA.ClassNP, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, ⟨he, hefin⟩, heL⟩
    refine ⟨0, fun p => e p.1, ⟨UGamesBridgeCL.ofWordIn (TM2Compose.Poly'.compPoly UGamesBridgeCL.proj he)
      (fun p => by obtain ⟨x, c⟩ := p; simp only [Function.comp]; rw [UGamesBridgeCL.runT_pair]), ?_⟩,
      fun x => ?_⟩
    · exact UGamesBridgeCL.compPoly_finite UGamesBridgeCL.proj he
        (fun _ => by change Finite Bool; infer_instance) hefin
    · rw [heL x]
      exact ⟨fun h => ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro hL
    exact inP_of_approx hmain hA hAp L hL

end DFXA

#print axioms DFXA.inP_of_approx
#print axioms DFXA.closure_A_dfvs_approx
