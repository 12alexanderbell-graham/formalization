import Closure.ColorSem
import Closure.ColorMachine
import Closure.TM2Keep
import Closure.TM2Transducer
import Closure.TM2Compose

/-!
# O105 reader A's colouring reading from the distinguishing reading (general: keep-input + colouring checker)

Reader A's `reading_abstract_coloring_np_hard` (for every `c ≥ 3`, every NP language is decided by a polynomial-time
`g` reading `x` and one answer of any solver `A` of "find a proper `c`-colouring of a three-colourable graph") follows
from reader A's `reading_abstract_distinguish_np_hard` (closed in run 2026-12-04T0828Z, `IndepSetsNP`, replayed in
O-cooklevin) with `δ = 1/(c+1)`:

* `f` is the distinguishing reduction for `δ`;
* `g u = chk c (kf f u)`: `TM2Keep.keep` runs `f` on the first part of the pair code and keeps the second (the
  solver's answer), `ColorCheck.computable` checks that the answer is a proper `c`-colouring of the graph `f x`;
* if `x ∈ L`, `f x` is three-colourable, so `A (f x)` is a proper `c`-colouring and `g` accepts (`chk_proper`);
* if `x ∉ L`, every independent set of `f x` has fewer than `n/(c+1)` vertices; an accepted answer would give a proper
  `c`-colouring (`colorable_of_chk`), whose `c` colour classes are independent sets covering all `n > 0` vertices:
  `n < c · n/(c+1)`, impossible. So `g` rejects whatever `A` answers.
-/

open Turing

namespace ColorA

/-- Colour classes of a proper colouring are independent; `c` classes cover the vertices, so one has at least
`n / c` of them; this contradicts every independent set being smaller than `n / (c + 1)` (for `n > 0`). -/
theorem no_coloring_of_small {n c : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hsmall : ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → (s.card : ℝ) < 1 / ((c : ℝ) + 1) * n)
    (col : Fin n → Fin c) (hcol : ReaderA.IsProperColoring G col) : False := by
  classical
  have hcls : ∀ k : Fin c, ((Finset.univ.filter fun v => col v = k).card : ℝ) < 1 / ((c : ℝ) + 1) * n := by
    intro k
    apply hsmall
    intro u hu v hv huv hadj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    exact hcol u v hadj (hu.trans hv.symm)
  have hsum : (Finset.univ : Finset (Fin n)).card =
      ∑ k : Fin c, (Finset.univ.filter fun v => col v = k).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (col x))
  have hsumR : (n : ℝ) = ∑ k : Fin c, ((Finset.univ.filter fun v => col v = k).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    exact_mod_cast hsum
  have hlt : (n : ℝ) ≤ ∑ _k : Fin c, 1 / ((c : ℝ) + 1) * n :=
    hsumR.le.trans (Finset.sum_le_sum fun k _ => (hcls k).le)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have : (c : ℝ) * (1 / ((c : ℝ) + 1) * n) < n := by
    rw [← mul_assoc, mul_one_div]
    have h1 : (c : ℝ) / ((c : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  linarith

theorem pairEncode_eq (x w : List Bool) :
    ReaderA.pairEncode x w = TM2Keep.enc x ++ [false, false] ++ w := rfl

/-- **Reader A's colouring reading follows from reader A's distinguishing reading.** -/
theorem coloring_of_distinguish
    (hD : type_of% @ReaderA.reading_abstract_distinguish_np_hard) :
    type_of% @ReaderA.reading_abstract_coloring_np_hard := by
  intro c hc L hL
  have : NeZero c := ⟨by omega⟩
  have hδ0 : (0 : ℝ) < 1 / ((c : ℝ) + 1) := by positivity
  have hδ1 : 1 / ((c : ℝ) + 1) < 1 / 3 := by
    have : (3 : ℝ) ≤ c := by exact_mod_cast hc
    apply one_div_lt_one_div_of_lt (by norm_num); linarith
  obtain ⟨f, ⟨hf⟩, hfx⟩ := hD _ hδ0 hδ1 L hL
  let g : List Bool → Bool := fun u => ColorModel.chk c (TM2Keep.kf f u)
  have hg : ReaderA.PolyTimeBool g :=
    ⟨TM2Transducer.ofWord (TM2Compose.Poly'.compPoly (TM2Keep.keep hf) (ColorCheck.computable c))
      (fun u => rfl)⟩
  refine ⟨f, g, ⟨hf⟩, hg, fun A hA x => ?_⟩
  have hkf : g (ReaderA.pairEncode x (A (f x))) =
      ColorModel.chk c (ReaderA.pairEncode (f x) (A (f x))) := by
    simp only [g, pairEncode_eq, TM2Keep.kf_enc]
  rw [hkf]
  constructor
  · intro hx
    obtain ⟨n, G, hn, hfG, hG3⟩ := (hfx x).1 hx
    obtain ⟨col, hcol, hAeq⟩ := hA n G hn hG3
    rw [hfG, hAeq]
    exact ColorSem.chk_proper G col hcol
  · intro hchk
    by_contra hx
    obtain ⟨n, G, hn, hfG, hsmall⟩ := (hfx x).2 hx
    rw [hfG] at hchk
    obtain ⟨col, hcol⟩ := ColorSem.colorable_of_chk G _ hchk
    exact no_coloring_of_small hn G hsmall col hcol

end ColorA

#print axioms ColorA.no_coloring_of_small
#print axioms ColorA.coloring_of_distinguish
