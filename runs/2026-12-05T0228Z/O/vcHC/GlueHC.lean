import Closure.VCHCList
import Closure.VCHAGlue
import Closure.VCCGlue
import Closure.UGamesBridgeCLCB

/-!
# O155 reader C's `reading_vc_hardness` and `reading_vc_2eps`: the glue (run 2026-12-05T0228Z)

As reader A's (`runs/2026-12-05T0228Z/O/vcHA/GlueHA.lean`), on any word `w`, with `m = mOf α` and
`G = R.construct w` for a frozen `GapReduction m`:

  `G.bits ↦ enc G.bits ++ [ff,ff] ++ G.bits` (`TM2Dup.dup`) `↦ enc (encList encNat (A (toSC G))) ++ [ff,ff] ++ G.bits`
  (`TM2Keep.keepT` of `convC ; A ; convList`) `↦ ind (A (toSC G)) G.n` (`IndM.indComp`) `↦ hb (m-1)` (`VCHPop.popCmp`).

`VCC.convC` writes reader C's graph code of the frozen graph, reader C's algorithm answers in reader C's list code,
`VCHC.convList` (`ListC.lean`) rewrites it in reader A's list code read by the general indicator machine. Reader C's
guarantee is only for well-formed graphs; `VCC.toSC_WF`. `UGamesBridgeCLCB.bridgeC_cookLevin` gives reader C's
`P = NP`.
-/

open Turing OAI OAI.VertexCover

namespace VCHC

theorem tau_le_card (G : ReaderC.VGraph) (S : Finset ℕ) (hS : S ⊆ Finset.range G.n) (h : G.IsCover S) :
    G.tau ≤ S.card := by
  unfold ReaderC.VGraph.tau
  exact Nat.sInf_le ⟨S, hS, h, rfl⟩

/-- **Binary 3SAT is in reader C's P, given reader C's `α`-approximation for vertex cover on well-formed graphs.** -/
theorem inP_of_approx (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (GapReduction m))
    {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2)
    (hA : ∃ A : ReaderC.VGraph → List ℕ, ReaderC.PolyTimeFinite ReaderC.encVGraph ReaderC.encList A ∧
      ∀ G : ReaderC.VGraph, G.WF → ReaderC.VCApprox α G (A G)) :
    ReaderC.InP {w | OptimalMaxCut.binary3SAT w} := by
  obtain ⟨A, ⟨hAc, hAfin⟩, hAq'⟩ := hA
  have hAq : ∀ G : ExplicitGraph, ReaderC.VCApprox α (VCC.toSC G) (A (VCC.toSC G)) :=
    fun G => hAq' _ (VCC.toSC_WF G)
  obtain ⟨hm4, hmα⟩ := VCHA.mOf_spec α h2
  set m := VCHA.mOf α with hmdef
  obtain ⟨R⟩ := hgap m hm4
  let C1 := TM2Compose.Poly'.compPoly VCC.convC hAc
  let AG := TM2Compose.Poly'.compPoly C1 convList
  let K := TM2Keep.keepT AG
  let D : TM2ComputableInPolyTime ExplicitGraph.bits (TM2Keep.encK ExplicitGraph.bits)
      (fun G => (G, G.bits)) := TM2Transducer.ofWord TM2Dup.dup (fun G => rfl)
  let DK := TM2Compose.Poly'.compPoly D K
  let inOf : ExplicitGraph → IndM.In := fun G =>
    ⟨A (VCC.toSC G), G.n, VCHA.restOf G, fun a ha => (hAq G).1 a ha, VCHA.restOf_big G⟩
  let DKr : TM2ComputableInPolyTime ExplicitGraph.bits IndM.In.enc inOf := VCHA.retypeOut DK (by
    intro G
    simp [IndM.In.enc, inOf, VCHA.Lw_eq, VCHA.bits_eq])
  let I := TM2Compose.Poly'.compPoly DKr IndM.indComp
  let P := TM2Compose.Poly'.compPoly I (VCHPop.popCmp (m - 1))
  let g : ExplicitGraph → Bool := fun G => VCHPop.hb (m - 1) (IndM.ind (A (VCC.toSC G)) G.n)
  let P' : TM2ComputableInPolyTime ExplicitGraph.bits (fun b : Bool => [b]) g := VCHA.retypeOut P (fun G => rfl)
  have fC1 : ∀ k, Finite (C1.tm.Γ k) := VCHA.compPoly_finite' _ _ VCC.convC_fin hAfin
  have fAG : ∀ k, Finite (AG.tm.Γ k) := VCHA.compPoly_finite' _ _ fC1 convList_fin
  have fK : ∀ k, Finite (K.tm.Γ k) := TM2Keep.keepT_finite AG fAG
  have fDK : ∀ k, Finite (DK.tm.Γ k) :=
    VCHA.compPoly_finite' _ _ (fun _ => by change Finite Bool; infer_instance) fK
  have fI : ∀ k, Finite (I.tm.Γ k) := VCHA.compPoly_finite' _ _ fDK IndM.indComp_fin
  have fP : ∀ k, Finite (P.tm.Γ k) := VCHA.compPoly_finite' _ _ fI (VCHPop.popCmp_finite _)
  refine ⟨g ∘ R.construct, fun w => ?_, ⟨TM2Compose.Poly'.compPoly R.computation P',
    VCHA.compPoly_finite' _ _ R.finiteAlphabet fP⟩⟩
  set G := R.construct w with hG
  obtain ⟨hlt, hcov, hq⟩ := hAq G
  set S := (A (VCC.toSC G)).toFinset with hSdef
  have hlt' : ∀ v ∈ A (VCC.toSC G), v < G.n := hlt
  have hSsub : S ⊆ Finset.range G.n := by
    intro v hv; simp only [hSdef, List.mem_toFinset] at hv; exact Finset.mem_range.2 (hlt' v hv)
  have hsn : S.card ≤ G.n := by simpa using Finset.card_le_card hSsub
  have htc : ((VCC.toSC G).tau : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast tau_le_card _ S hSsub hcov
  have hτ : ((VCC.toSC G).tau : ℝ) = (G.coverNumber : ℝ) := by rw [VCC.tau_toSC]
  have hval : (g ∘ R.construct) w = decide (S.card ≤ (m - 1) * (G.n - S.card)) := by
    show VCHPop.hb (m - 1) (IndM.ind (A (VCC.toSC G)) G.n) = _
    rw [VCHPop.hb, VCHA.count_ind _ _ hlt', VCHA.count_false_ind _ _ hlt']
  show (g ∘ R.construct) w = true ↔ w ∈ {w | OptimalMaxCut.binary3SAT w}
  rw [hval, Set.mem_setOf_eq, SameSATVC.binary3SAT_iff_vc, decide_eq_true_eq]
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hacc : S.card ≤ (m - 1) * (G.n - S.card) ↔ m * S.card ≤ (m - 1) * G.n := by
    constructor
    · intro h
      zify [hsn, hm1] at h ⊢
      linarith
    · intro h
      zify [hsn, hm1] at h ⊢
      linarith
  rw [hacc]
  constructor
  · intro hle
    by_contra hns
    have hc := R.soundness w hns
    rw [← hG] at hc
    have hs : (1 - 1 / (m : ℝ)) * G.n < (S.card : ℝ) := by linarith
    have hs' : ((m : ℝ) - 1) * G.n < (m : ℝ) * S.card := by
      have := mul_lt_mul_of_pos_left hs hmpos
      have e : (m : ℝ) * ((1 - 1 / (m : ℝ)) * G.n) = ((m : ℝ) - 1) * G.n := by
        field_simp
      linarith
    have : (((m - 1) * G.n : ℕ) : ℝ) < ((m * S.card : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hm1]; linarith
    have := (by exact_mod_cast this : (m - 1) * G.n < m * S.card)
    omega
  · intro hsat
    have hc := R.completeness w hsat
    rw [← hG] at hc
    have e1 : α * ((VCC.toSC G).tau : ℝ) < α * ((1 / 2 + 1 / (m : ℝ)) * G.n) :=
      mul_lt_mul_of_pos_left (hτ ▸ hc) (by linarith)
    have e2 : α * ((1 / 2 + 1 / (m : ℝ)) * G.n) ≤ (1 - 1 / (m : ℝ)) * G.n := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmα (Nat.cast_nonneg _)
    have hs : (S.card : ℝ) < (1 - 1 / (m : ℝ)) * G.n := by linarith
    have hs' : (m : ℝ) * S.card < ((m : ℝ) - 1) * G.n := by
      have := mul_lt_mul_of_pos_left hs hmpos
      have e : (m : ℝ) * ((1 - 1 / (m : ℝ)) * G.n) = ((m : ℝ) - 1) * G.n := by
        field_simp
      linarith
    have : ((m * S.card : ℕ) : ℝ) < (((m - 1) * G.n : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hm1]; linarith
    exact (by exact_mod_cast this : m * S.card < (m - 1) * G.n).le

/-- **Reader C's `reading_vc_hardness`.** -/
theorem closure_C_vc_hardness (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (GapReduction m)) :
    type_of% @ReaderC.reading_vc_hardness := by
  intro α h1 h2 hA
  exact UGamesBridgeCLCB.bridgeC_cookLevin (inP_of_approx hgap h1 h2 hA)

/-- **Reader C's `reading_vc_2eps`.** -/
theorem closure_C_vc_2eps (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (GapReduction m)) :
    type_of% @ReaderC.reading_vc_2eps := by
  intro ε hε hε1 hA
  exact UGamesBridgeCLCB.bridgeC_cookLevin (inP_of_approx hgap (by linarith) (by linarith) hA)

end VCHC

#print axioms VCHC.inP_of_approx
#print axioms VCHC.closure_C_vc_hardness
#print axioms VCHC.closure_C_vc_2eps
