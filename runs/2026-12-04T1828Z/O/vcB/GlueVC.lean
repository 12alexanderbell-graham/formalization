import Closure.VCBIface
import Closure.InBFrozen
import Closure.TM2Compose
import Closure.TM2Transducer
import Closure.UGamesBridgeCL

/-!
# O155 reader B's `reading_vc_gap` from the frozen gap reduction, the input bridge and a converter (run 2026-12-04T1828Z)

`f = conv.F ∘ (bits ∘ R.construct) ∘ InB.T`. On reader B's word `encCNF3 φ`, `InB.T` writes OpenAI's formula word
`fbits φ`, a YES word of the frozen `ThreeSAT` exactly when `φ` is satisfiable (`InBFrozen.vc_threeSAT_fbits`);
`τ (toG G) = G.coverNumber` (`tau_toG`: the same covers, `sInf` = `Nat.find`).
-/

open OAI OAI.VertexCover

namespace VCB

theorem isCover_toG (G : ExplicitGraph) (S : Finset (Fin G.n)) : ReaderB.IsCover (toG G) S ↔ G.Cover S := by
  constructor
  · intro h e he
    exact h e.1 e.2 (by simp [toG, he])
  · intro h i j hij
    simp only [toG, decide_eq_true_eq] at hij
    rcases hij with hij | hij
    · exact h _ hij
    · exact (h _ hij).symm

theorem tau_toG (G : ExplicitGraph) : (toG G).tau = G.coverNumber := by
  classical
  unfold ReaderB.Graph.tau ExplicitGraph.coverNumber
  have e : {k | ∃ S : Finset (Fin (toG G).n), ReaderB.IsCover (toG G) S ∧ S.card = k} =
      {k | ∃ S : Finset (Fin G.n), G.Cover S ∧ S.card = k} := by
    ext k
    exact exists_congr fun S => and_congr_left' (isCover_toG G S)
  rw [e]
  apply le_antisymm
  · exact Nat.sInf_le (Nat.find_spec _)
  · have hne : ({k | ∃ S : Finset (Fin G.n), G.Cover S ∧ S.card = k} : Set ℕ).Nonempty :=
      ⟨G.n, Finset.univ, by simp [ExplicitGraph.Cover], by simp⟩
    exact Nat.find_min' _ (Nat.sInf_mem hne)

/-- **Reader B's thm:gap of vertex cover, from the frozen gap reductions and the converter.** -/
theorem closure_B_vc_gap (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (GapReduction m)) (conv : ConvVC) :
    type_of% @ReaderB.reading_vc_gap := by
  intro m hm
  obtain ⟨R⟩ := hgap m hm
  let h3 : Turing.TM2ComputableInPolyTime ExplicitGraph.bits (id : List Bool → List Bool)
      (fun G => ReaderB.encGraph (toG G)) := TM2Transducer.ofWord conv.comp conv.spec
  let h23 := TM2Compose.Poly'.compPoly R.computation h3
  refine ⟨_, ⟨TM2Compose.Poly'.compPoly InB.computable h23,
    UGamesBridgeCL.compPoly_finite InB.computable h23 InB.computable_finite
      (UGamesBridgeCL.compPoly_finite R.computation h3 R.finiteAlphabet conv.fin)⟩, fun φ => ?_⟩
  set G := R.construct (InB.fbits φ) with hG
  refine ⟨toG G, ?_, fun hs => ?_, fun hs => ?_⟩
  · show ReaderB.encGraph (toG (R.construct (InB.T (ReaderB.encCNF3 φ)))) = _
    rw [InB.T_spec]
  · have h := R.completeness _ ((InBFrozen.vc_threeSAT_fbits φ).2 hs)
    rw [← hG, ← tau_toG] at h
    have : (((toG G).tau : ℚ) : ℝ) < (((1 / 2 + 1 / (m : ℚ)) * (toG G).n : ℚ) : ℝ) := by
      push_cast; exact h
    exact_mod_cast this
  · have h := R.soundness _ (fun h => hs ((InBFrozen.vc_threeSAT_fbits φ).1 h))
    rw [← hG, ← tau_toG] at h
    have : ((((1 - 1 / (m : ℚ)) * (toG G).n : ℚ)) : ℝ) < (((toG G).tau : ℚ) : ℝ) := by
      push_cast; exact h
    exact_mod_cast this

end VCB

#print axioms VCB.tau_toG
#print axioms VCB.closure_B_vc_gap
