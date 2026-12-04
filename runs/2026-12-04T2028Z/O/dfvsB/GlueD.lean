import Closure.DFVSBIface
import Closure.DFVSBNP
import Closure.DFVS
import Closure.TM2Dup
import Closure.UGamesBridgeCLB

/-!
# O155 reader B's DFVS readings from the frozen theorem and three machine interfaces (run 2026-12-04T2028Z)

* `closure_B_dfvs_main`: reader B's thm:main of the DFVS paper. For `L` in reader B's NP, `L` is in the challenge's
  NP (`inNP_D`); the frozen `main` at factor `A` gives a gap reduction `R`; reader B's map is `conv.F ∘ bits ∘
  R.construct`, its digraph `toD G` has the frozen DFVS (`dfvs_toD`).
* `closure_B_dfvs_approx`: reader B's "an `A`-approximation gives P = NP". Every `L` in reader B's NP is in reader
  B's P: the frozen reduction at the natural factor `⌈A⌉₊`, then `dup`, `keep (f ∘ conv.F)`, and the comparison
  `#F ≤ ⌈A⌉₊ · k` (`ClosureDirectedFeedback.approx_decides`); no Cook–Levin is needed, the frozen statement
  reduces every NP language. P ⊆ NP in reader B's model by the certificate-dropping projection of run 1228Z.
-/

open Turing OAI OAI.DirectedFeedback

namespace DFVSB

theorem count_ofFn (n : ℕ) (S : Finset (Fin n)) :
    (List.ofFn fun i : Fin n => decide (i ∈ S)).count true = S.card := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hnd : ((List.finRange n).filter ((fun x => x == true) ∘ fun i : Fin n => decide (i ∈ S))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i; simp

/-- **Reader B's thm:main of the DFVS paper**, from the frozen `main`, `inNP_D` and the converter. -/
theorem closure_B_dfvs_main (hmain : MainStatement) (conv : ConvGK) :
    type_of% @ReaderB.reading_dfvs_main := by
  intro A hA L hL
  obtain ⟨R⟩ := hmain A hA L (inNP_D L hL)
  let h2 : TM2ComputableInPolyTime GapInstance.bits (id : List Bool → List Bool)
      (fun I : GapInstance => conv.F I.bits) := TM2Transducer.ofWord conv.comp (fun _ => rfl)
  refine ⟨(fun I : GapInstance => conv.F I.bits) ∘ R.construct,
    ⟨TM2Compose.Poly'.compPoly R.computation h2,
      UGamesBridgeCL.compPoly_finite R.computation h2 R.finiteAlphabet conv.fin⟩, fun w => ?_⟩
  refine ⟨toD (R.construct w).graph, (R.construct w).k, conv.spec _, (R.construct w).k_pos,
    fun h => ?_, fun h => ?_⟩
  · rw [dfvs_toD]; exact R.completeness w h
  · rw [dfvs_toD]; exact R.soundness w h

/-- **Every language in reader B's NP is in reader B's P**, given reader B's `A`-approximation for DFVS. -/
theorem inP_of_approx (hmain : MainStatement) (conv : ConvG) (chk : ∀ c : ℕ, ChkK c)
    {A : ℝ} (hA : 1 ≤ A) (f : List Bool → List Bool)
    (hf : ReaderB.PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (hAp : ∀ G : ReaderB.Digraph, ∃ F : Finset (Fin G.n),
      f (ReaderB.encDigraph G) = List.ofFn (fun i => decide (i ∈ F)) ∧ ReaderB.IsFVS G F ∧
      (F.card : ℝ) ≤ A * (G.dfvs : ℝ))
    (L : List Bool → Prop) (hL : ReaderB.InNP L) : ReaderB.InP L := by
  obtain ⟨hfc, hffin⟩ := hf
  set c := ⌈A⌉₊ with hc
  obtain ⟨R⟩ := ClosureDirectedFeedback.gapReduction_ceil hmain hA (inNP_D L hL)
  let ck := chk c
  let M1 := TM2Compose.Poly'.compPoly TM2Dup.dup (TM2Keep.keep (TM2Compose.Poly'.compPoly conv.comp hfc))
  let M2 := TM2Compose.Poly'.compPoly M1 ck.comp
  have hM2fin : ∀ k, Finite (M2.tm.Γ k) := by
    refine UGamesBridgeCL.compPoly_finite M1 ck.comp ?_ ck.fin
    refine UGamesBridgeCL.compPoly_finite TM2Dup.dup _ (fun _ => by change Finite Bool; infer_instance) ?_
    exact TM2Keep.keep_finite _ (UGamesBridgeCL.compPoly_finite conv.comp hfc conv.fin hffin)
  let g : GapInstance → Bool := fun I =>
    ck.F (TM2Keep.kf (f ∘ conv.F) (TM2Keep.enc I.bits ++ [false, false] ++ I.bits))
  let M3 : TM2ComputableInPolyTime GapInstance.bits (fun b : Bool => [b]) g :=
    TM2Transducer.ofWord M2 (fun _ => rfl)
  refine ⟨g ∘ R.construct, ⟨TM2Compose.Poly'.compPoly R.computation M3,
    UGamesBridgeCL.compPoly_finite R.computation M3 R.finiteAlphabet hM2fin⟩, fun w => ?_⟩
  set I := R.construct w with hI
  obtain ⟨F, hF, hfvs, hq⟩ := hAp (toD I.graph)
  have hval : (g ∘ R.construct) w = decide (F.card ≤ c * I.k) := by
    show ck.F (TM2Keep.kf (f ∘ conv.F) (TM2Keep.enc I.bits ++ [false, false] ++ I.bits)) = _
    rw [TM2Keep.kf_enc, Function.comp_apply, conv.spec, hF, ck.spec, count_ofFn]
  rw [hval, decide_eq_true_iff]
  refine ClosureDirectedFeedback.approx_decides hA R w F ((isFVS_toD _ F).1 hfvs) ?_
  rw [← dfvs_toD]; exact hq

/-- **Reader B's "an `A`-approximation for DFVS gives P = NP"**, from the frozen `main` and the machines. -/
theorem closure_B_dfvs_approx (hmain : MainStatement) (conv : ConvG) (chk : ∀ c : ℕ, ChkK c) :
    type_of% @ReaderB.reading_dfvs_approx := by
  intro A hA f hf hAp L
  constructor
  · exact inP_of_approx hmain conv chk hA f hf hAp L
  · rintro ⟨e, ⟨he, hefin⟩, heL⟩
    refine ⟨fun p => e p.1, 0, ⟨UGamesBridgeCL.ofWordIn (TM2Compose.Poly'.compPoly UGamesBridgeCLB.proj he)
      (fun p => by obtain ⟨x, c⟩ := p; simp only [Function.comp]; rw [UGamesBridgeCLB.runT_pair]), ?_⟩,
      fun x => ?_⟩
    · exact UGamesBridgeCL.compPoly_finite UGamesBridgeCLB.proj he
        (fun _ => by change Finite Bool; infer_instance) hefin
    · rw [heL x]
      exact ⟨fun h => ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ => h⟩

end DFVSB

#print axioms DFVSB.closure_B_dfvs_main
#print axioms DFVSB.closure_B_dfvs_approx
