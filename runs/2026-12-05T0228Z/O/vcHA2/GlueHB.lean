import Closure.VCHBGate
import Closure.VCHAGlue

/-!
# O155 reader A's `reading_vc_hardness` (first sentence: `InP ThreeSAT` in reader A's own code; run 2026-12-05T0228Z)

`VCHA.inP_of_approx` (fork L) gives a reader-A polynomial decider `d` of OpenAI's frozen binary 3SAT. Reader A's
3SAT is decided on every word by `w ↦ d (encFormula (toFrozenA (gF w)))`: the total gate `VCHB.gateComp`
(`Gate.lean`), reader A's input bridge `UGA.inA`, then `d`. Correct because
`binary3SAT (encFormula (toFrozenA φ)) ↔ Satisfiable3 φ` (`SameSATVC.binary3SAT_iff_vc`, `VCA.vc_threeSAT_A`) and
`Satisfiable3 (gF w) ↔ w ∈ ThreeSAT` (`VCHB.sat_gF`).
-/

open Turing OAI OAI.VertexCover

namespace VCHB

/-- **Reader A's 3SAT is in reader A's P once OpenAI's frozen 3SAT is.** -/
theorem inP_threeSAT (hfz : ReaderA.InP {w | OptimalMaxCut.binary3SAT w}) : ReaderA.InP ReaderA.ThreeSAT := by
  obtain ⟨d, ⟨hd, hdfin⟩, hdL⟩ := hfz
  let c1 := TM2Compose.Poly'.compPoly gateComp UGA.inA.comp
  let c2 := TM2Compose.Poly'.compPoly c1 hd
  refine ⟨_, ⟨c2, VCHA.compPoly_finite' _ _ (VCHA.compPoly_finite' _ _ gateComp_fin UGA.inA.fin) hdfin⟩,
    fun w => ?_⟩
  show w ∈ ReaderA.ThreeSAT ↔ d (ClosureUGT.encFormula (ClosureUGT.toFrozenA (gF w))) = true
  rw [← hdL]
  show _ ↔ OptimalMaxCut.binary3SAT _
  rw [SameSATVC.binary3SAT_iff_vc, VCA.vc_threeSAT_A, sat_gF]

/-- **Closed modulo the frozen gap.** Reader A's corollary thm:hardness, first sentence. -/
theorem closure_A_vc_hardness (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (GapReduction m)) (conv : VCA.ConvVCA) :
    type_of% @ReaderA.reading_vc_hardness := by
  intro α h1 h2 hA
  exact inP_threeSAT (VCHA.inP_of_approx hgap conv h1 h2 hA)

end VCHB

#print axioms VCHB.inP_threeSAT
#print axioms VCHB.closure_A_vc_hardness
