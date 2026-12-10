import Readings.sidorenko
import ComparatorChallenges.SidorenkoCounterexample
import Closure.Sidorenko
import Closure.SidorenkoAmpLemmas

/-! # Target O, family O67: closures of the readers' Corollary part (i) (amplification) against the frozen
statement `OAI.SidorenkoCounterexample.main` (run 2026-12-10T0628Z). The frozen statement has no counterpart of
the corollary; it is proved here from the frozen host by tensor powers (`Closure.SidorenkoAmpLemmas.amp`), and
each reader's `H`, `t`, `p` is identified with the frozen one by the lemmas of `Closure.Sidorenko`. -/

namespace TargetO.SidorenkoAmp

open TargetO.Sidorenko

theorem closure_A_reading_corollary_amplification_i (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    type_of% @ReaderA.reading_corollary_amplification_i := by
  intro c hc
  obtain ⟨n, F, hn, hp, ht⟩ := Closure.SidorenkoAmpLemmas.amp hF c hc
  have htA : ReaderA.tDens ReaderA.H F =
      OAI.SidorenkoCounterexample.homDensity OAI.SidorenkoCounterexample.H F := by
    rw [HA]; rfl
  have hpA : ReaderA.pDens F = OAI.SidorenkoCounterexample.edgeDensity F := by
    simp [ReaderA.pDens, OAI.SidorenkoCounterexample.edgeDensity, ReaderA.numEdges, edgesA]
  exact ⟨Fin n, inferInstance, F, ⟨⟨0, hn⟩⟩, by rw [hpA]; exact hp, by rw [htA, hpA]; exact ht⟩

theorem closure_B_readingAmplification (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    type_of% @ReaderB.readingAmplification := by
  intro c hc
  obtain ⟨n, F, hn, hp, ht⟩ := Closure.SidorenkoAmpLemmas.amp hF c hc
  have htB : ReaderB.tDens ReaderB.H F =
      OAI.SidorenkoCounterexample.homDensity OAI.SidorenkoCounterexample.H F := by
    rw [HB]
    simp [ReaderB.tDens, OAI.SidorenkoCounterexample.homDensity, homB, Nat.card_eq_fintype_card]
  have hpB : ReaderB.pDens F = OAI.SidorenkoCounterexample.edgeDensity F := by
    simp [ReaderB.pDens, OAI.SidorenkoCounterexample.edgeDensity, Nat.card_eq_fintype_card]
  exact ⟨n, F, by rw [hpB]; exact hp, by rw [htB, hpB]; exact ht⟩

theorem closure_C_reading_cor_amplification_i (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    type_of% @ReaderC.reading_cor_amplification_i := by
  intro c hc
  obtain ⟨n, F, hn, hp, ht⟩ := Closure.SidorenkoAmpLemmas.amp hF c hc
  refine ⟨Fin n, inferInstance, F, ⟨⟨0, hn⟩⟩, hp, ?_⟩
  rw [HC]; exact ht

/-! ## Corollary part (ii): injective supersaturation fails (blow-ups of the frozen host) -/

open Filter Topology in
theorem closure_A_reading_corollary_amplification_ii (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    type_of% @ReaderA.reading_corollary_amplification_ii := by
  obtain ⟨p, hp0, hp1, δ, hδ, n, F, hn, hlim, hev⟩ := Closure.SidorenkoAmpLemmas.inj_fail hF
  have hd : ∀ s, ReaderA.edgeDensityBinom (F s) =
      (Nat.card (F s).edgeSet : ℝ) / ((n s).choose 2 : ℝ) := fun s => by
    simp [ReaderA.edgeDensityBinom, ReaderA.numEdges, edgesA]
  have hi : ∀ s, (ReaderA.injCount ReaderA.H (F s) : ℝ) =
      (Nat.card {f : OAI.SidorenkoCounterexample.PatternVertex → Fin (n s) //
        Function.Injective f ∧ ∀ a b, OAI.SidorenkoCounterexample.H.Adj a b → (F s).Adj (f a) (f b)} : ℝ) :=
    fun s => by rw [HA]; rfl
  refine ⟨p, ⟨hp0, hp1⟩, δ, hδ, n, F, hn, by simpa only [hd] using hlim, ?_⟩
  filter_upwards [hev] with s hs
  rw [hd, hi]; exact hs

open Filter Topology in
theorem closure_B_readingInjective (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    type_of% @ReaderB.readingInjective := by
  obtain ⟨p, hp0, hp1, δ, hδ, n, F, hn, hlim, hev⟩ := Closure.SidorenkoAmpLemmas.inj_fail hF
  have hi : ∀ s, (ReaderB.inj ReaderB.H (F s) : ℝ) =
      (Nat.card {f : OAI.SidorenkoCounterexample.PatternVertex → Fin (n s) //
        Function.Injective f ∧ ∀ a b, OAI.SidorenkoCounterexample.H.Adj a b → (F s).Adj (f a) (f b)} : ℝ) := by
    intro s
    rw [HB]
    exact congrArg (fun k : ℕ => (k : ℝ)) (Nat.card_congr
      { toFun := fun f => ⟨f.1, f.2, fun _ _ h => f.1.map_rel h⟩
        invFun := fun g => ⟨⟨g.1, fun {a b} h => g.2.2 a b h⟩, g.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  refine ⟨p, δ, ⟨hp0, hp1⟩, hδ, n, F, hn, hlim, ?_⟩
  filter_upwards [hev] with s hs
  rw [hi]; exact hs

open Filter Topology in
theorem closure_C_reading_cor_amplification_ii (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    type_of% @ReaderC.reading_cor_amplification_ii := by
  obtain ⟨p, hp0, hp1, δ, hδ, n, F, hn, hlim, hev⟩ := Closure.SidorenkoAmpLemmas.inj_fail hF
  have hd : ∀ s, ReaderC.edgeDens (F s) =
      (Nat.card (F s).edgeSet : ℝ) / ((n s).choose 2 : ℝ) := fun s => by
    simp [ReaderC.edgeDens, ReaderC.numEdges]
  have hi : ∀ s, (ReaderC.injHomCount ReaderC.incH (F s) : ℝ) =
      (Nat.card {f : OAI.SidorenkoCounterexample.PatternVertex → Fin (n s) //
        Function.Injective f ∧ ∀ a b, OAI.SidorenkoCounterexample.H.Adj a b → (F s).Adj (f a) (f b)} : ℝ) :=
    fun s => by rw [HC]; rfl
  refine ⟨p, δ, n, F, hp0, hp1, hδ, tendsto_natCast_atTop_atTop.comp hn,
    by simpa only [hd] using hlim, ?_⟩
  filter_upwards [hev] with s hs
  rw [hd, hi]; exact hs

end TargetO.SidorenkoAmp

#print axioms TargetO.SidorenkoAmp.closure_A_reading_corollary_amplification_i
#print axioms TargetO.SidorenkoAmp.closure_B_readingAmplification
#print axioms TargetO.SidorenkoAmp.closure_C_reading_cor_amplification_i
#print axioms TargetO.SidorenkoAmp.closure_A_reading_corollary_amplification_ii
#print axioms TargetO.SidorenkoAmp.closure_B_readingInjective
#print axioms TargetO.SidorenkoAmp.closure_C_reading_cor_amplification_ii
