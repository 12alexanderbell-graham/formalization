import Closure.ColorA
import Closure.ColorConvB
import Closure.TM2Dup

/-!
# O105 reader B's colouring reading from reader B's distinguishing reading

Reader B's `reading_abstract_coloring` (for `c ≥ 3`: a polynomial-time `A` that outputs a proper `c`-colouring of
every encoded three-colourable graph puts every NP language in P) follows from reader B's
`reading_abstract_distinguish` (closed in run 2026-12-04T1028Z, `IndepSetsNPB`, replayed in O-cooklevin-bin) with
`δ = 1/(c+1)`. The decider is
`x ↦ chk c (convB c (kf A (enc (f x) ++ [false, false] ++ f x)))`:
`f` the distinguishing reduction, `TM2Dup.dup` writes the graph twice, `TM2Keep.keep` runs `A` on the first copy,
`ColorConvB.convB` brings reader B's codes into the checker's format, `ColorCheck` checks the colouring. Soundness
does not depend on what `A` answers on NO graphs (`convB_graph` holds for every answer).
-/

open Turing

namespace ColorB

/-- **Reader B's colouring reading follows from reader B's distinguishing reading.** -/
theorem coloringB_of_distinguish (hD : type_of% @ReaderB.reading_abstract_distinguish) :
    type_of% @ReaderB.reading_abstract_coloring := by
  intro c hc A hA hAcol L hL
  obtain ⟨hA⟩ := hA
  have : NeZero c := ⟨by omega⟩
  have hδ0 : (0 : ℝ) < 1 / ((c : ℝ) + 1) := by positivity
  have hδ1 : 1 / ((c : ℝ) + 1) < 1 / 3 := by
    have : (3 : ℝ) ≤ c := by exact_mod_cast hc
    apply one_div_lt_one_div_of_lt (by norm_num); linarith
  obtain ⟨f, ⟨hf⟩, hfx⟩ := hD _ hδ0 hδ1 L hL
  let d : List Bool → Bool := fun x =>
    ColorModel.chk c (ColorConvB.convB c (TM2Keep.kf A (TM2Keep.enc (f x) ++ [false, false] ++ f x)))
  refine ⟨d, ⟨TM2Transducer.ofWord
    (TM2Compose.Poly'.compPoly
      (TM2Compose.Poly'.compPoly
        (TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly hf TM2Dup.dup) (TM2Keep.keep hA))
        (ColorConvB.computable c))
      (ColorCheck.computable c)) (fun x => rfl)⟩, fun x => ?_⟩
  have hd : d x = ColorModel.chk c (ColorConvB.convB c
      (TM2Keep.enc (A (f x)) ++ [false, false] ++ f x)) := by
    simp only [d, TM2Keep.kf_enc]
  rw [hd]
  constructor
  · intro hx
    obtain ⟨G, hfG, hG3⟩ := (hfx x).1 hx
    obtain ⟨col, hcol, hAeq⟩ := hAcol G hG3
    rw [hfG, hAeq, ColorConvB.convB_coloring]
    exact ColorSem.chk_proper G.toSimpleGraph col hcol
  · intro hchk
    by_contra hx
    obtain ⟨G, hfG, hsmall⟩ := (hfx x).2 hx
    rw [hfG] at hchk
    obtain ⟨w', hw'⟩ := ColorConvB.convB_graph c (A G.encode) G
    rw [hw'] at hchk
    obtain ⟨col, hcol⟩ := ColorSem.colorable_of_chk G.toSimpleGraph w' hchk
    refine ColorA.no_coloring_of_small G.n_pos G.toSimpleGraph (fun s hs => ?_) col hcol
    have h1 := hs.card_le_indepNum
    calc (s.card : ℝ) ≤ G.alpha := by exact_mod_cast h1
      _ < _ := hsmall

end ColorB

#print axioms ColorB.coloringB_of_distinguish
