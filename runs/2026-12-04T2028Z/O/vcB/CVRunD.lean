import Closure.VCBConvRunC

/-!
# O155 reader B, `reading_vc_gap` converter: the run on valid words, part D (columns and rows)

`ph_moves`: the edge records to `E`, the names to `Rp`. `ph_col`: one column `b` of the row `a`: the
record of `b` to `B` and `Dn`, the key `frm a ++ frm b`, the scan, the restore, and the bit
`decide ((a, b) ∈ es)` pushed on `O`. `ph_cols`, `ph_row`, `ph_rows`: every pair of names in order.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

/-- The edge records to `E` (in order), the names from `R` to `Rp` (in order). -/
theorem ph_moves (X Rl : List Bool) (S : Fin 15 → List Bool) (h0 : S 0 = X) (h3 : S 3 = Rl)
    (h4 : S 4 = []) (h11 : S 11 = []) (h12 : S 12 = []) :
    Reach (.run .eMv S) (.run .rowS (Function.update (Function.update (Function.update
      (Function.update S 0 []) 3 []) 4 Rl.reverse) 11 X)) := by
  refine (mv (q := .eMv) (src := 0) (dst := 12) (by decide) rfl (fun _ => rfl) rfl X S h0).trans ?_
  refine (mv (q := .eMv2) (src := 12) (dst := 11) (by decide) rfl (fun _ => rfl) rfl X.reverse _
    (by simp [h12])).trans ?_
  refine (mv (q := .rRp) (src := 3) (dst := 4) (by decide) rfl (fun _ => rfl) rfl Rl _
    (by simp [h3])).trans (Reach.of_eq ?_)
  congr 1
  funext j; fin_cases j <;> simp [Function.update_apply, h4, h11, h12]

/-- A frame from `Rp` copied to `B` and `Dn` (reversed), from `colS` or `bM`. -/
theorem ph_bfr : ∀ (ds rest : List Bool) (q : VQ), (q = .colS ∨ q = .bM) → ∀ (S : Fin 15 → List Bool),
    S 4 = frm ds ++ rest →
    Reach (.run q S) (.run .kB (Function.update (Function.update (Function.update S 4 rest)
      8 ((frm ds).reverse ++ S 8)) 5 ((frm ds).reverse ++ S 5)))
  | [], rest, q, hq, S, h => by
    refine (one (k := 4) (b := false) (l := rest) (by rcases hq with rfl | rfl <;> rfl) (by simpa [frm] using h)
      (by rcases hq with rfl | rfl <;> rfl)).trans (Reach.of_eq ?_)
    congr 1; fe
  | d :: ds, rest, q, hq, S, h => by
    refine (one (k := 4) (b := true) (l := d :: (frm ds ++ rest)) (by rcases hq with rfl | rfl <;> rfl)
      (by simpa [frm] using h) (by rcases hq with rfl | rfl <;> rfl)).trans ?_
    refine (one (k := 4) (q := .bD) (b := d) (l := frm ds ++ rest) rfl (by simp [P2]) rfl).trans ?_
    refine (ph_bfr ds rest .bM (Or.inr rfl) _ (by simp [P2])).trans (Reach.of_eq ?_)
    congr 1; fe

/-- A frame from `Rp` to `A` (reversed), from `rowS` or `aM`. -/
theorem ph_afr : ∀ (ds rest : List Bool) (q : VQ), (q = .rowS ∨ q = .aM) → ∀ (S : Fin 15 → List Bool),
    S 4 = frm ds ++ rest →
    Reach (.run q S) (.run .colS (Function.update (Function.update S 4 rest) 6 ((frm ds).reverse ++ S 6)))
  | [], rest, q, hq, S, h => by
    refine (one (k := 4) (b := false) (l := rest) (by rcases hq with rfl | rfl <;> rfl) (by simpa [frm] using h)
      (by rcases hq with rfl | rfl <;> rfl)).trans (Reach.of_eq ?_)
    congr 1; fe
  | d :: ds, rest, q, hq, S, h => by
    refine (one (k := 4) (b := true) (l := d :: (frm ds ++ rest)) (by rcases hq with rfl | rfl <;> rfl)
      (by simpa [frm] using h) (by rcases hq with rfl | rfl <;> rfl)).trans ?_
    refine (one (k := 4) (q := .aD) (b := d) (l := frm ds ++ rest) rfl (by simp [P]) rfl).trans ?_
    refine (ph_afr ds rest .aM (Or.inr rfl) _ (by simp [P])).trans (Reach.of_eq ?_)
    congr 1; fe

/-- The stacks of the row phase that one column leaves unchanged. -/
structure ColOK (S : Fin 15 → List Bool) : Prop where
  h7 : S 7 = []
  h8 : S 8 = []
  h9 : S 9 = []
  h10 : S 10 = []
  h12 : S 12 = []

/-- **One column** `b` of the row `a`. -/
theorem ph_col (a b : List Bool) (es : List (List Bool × List Bool)) (rest : List Bool)
    (S : Fin 15 → List Bool) (hS : ColOK S) (h4 : S 4 = frm b ++ rest) (h6 : S 6 = (frm a).reverse)
    (h11 : S 11 = recs es) :
    Reach (.run .colS S) (.run .colS (Function.update (Function.update (Function.update S 4 rest)
      5 ((frm b).reverse ++ S 5)) 13 (decide ((a, b) ∈ es) :: S 13))) := by
  refine (ph_bfr b rest .colS (Or.inl rfl) S h4).trans ?_
  refine (mv (q := .kB) (src := 8) (dst := 9) (by decide) rfl (fun _ => rfl) rfl (frm b).reverse _
    (by simp [hS.h8])).trans ?_
  refine (mv2 (q := .kA) (src := 6) (d1 := 9) (d2 := 7) (by decide) (by decide) (by decide) rfl
    (fun _ => rfl) rfl (frm a).reverse _ (by simp [h6])).trans ?_
  refine (mv (q := .kA2) (src := 7) (dst := 6) (by decide) rfl (fun _ => rfl) rfl (frm a) _
    (by simp [hS.h7])).trans ?_
  refine (ph_scan a b es false _ (by simp [h11]) (by simp [hS.h9]) (by simp [hS.h10])).trans ?_
  refine (mv (q := .scE _) (src := 12) (dst := 11) (by decide) rfl (fun _ => rfl) rfl (recs es).reverse _
    (by simp [hS.h12])).trans ?_
  refine (clr (q := .cK _) (src := 9) rfl (fun _ => rfl) rfl _ _ rfl).trans ?_
  refine (one0 (q := .cKt _) (k := 10) rfl (by simp [hS.h10]) rfl).trans (Reach.of_eq ?_)
  congr 1
  funext j; fin_cases j <;> simp [Function.update_apply, P, hS.h7, hS.h8, hS.h9, hS.h10, hS.h12, h6, h11]

/-- The concatenated frames of a list of names. -/
def frs (L : List (List Bool)) : List Bool := L.flatMap frm

/-- **The columns** `L` of the row `a`. -/
theorem ph_cols (a : List Bool) (es : List (List Bool × List Bool)) : ∀ (L : List (List Bool))
    (S : Fin 15 → List Bool), ColOK S → S 4 = frs L → S 6 = (frm a).reverse → S 11 = recs es →
    Reach (.run .colS S) (.run .colS (Function.update (Function.update (Function.update S 4 [])
      5 ((frs L).reverse ++ S 5)) 13 ((L.map fun b => decide ((a, b) ∈ es)).reverse ++ S 13)))
  | [], S, _, h4, _, _ => Reach.of_eq (by congr 1; funext j; fin_cases j <;> simp [Function.update_apply, h4, frs])
  | b :: L, S, hS, h4, h6, h11 => by
    refine (ph_col a b es (frs L) S hS (by simpa [frs] using h4) h6 h11).trans ?_
    refine (ph_cols a es L _ ⟨by simp [hS.h7], by simp [hS.h8], by simp [hS.h9], by simp [hS.h10],
      by simp [hS.h12]⟩ (by simp) (by simp [h6]) (by simp [h11])).trans (Reach.of_eq ?_)
    congr 1
    funext j; fin_cases j <;> simp [Function.update_apply, frs]

/-- The bits of the pairs `(a, b)`, `a` before `b` in `L`, row-major. -/
def tri (es : List (List Bool × List Bool)) : List (List Bool) → List Bool
  | [] => []
  | a :: L => (L.map fun b => decide ((a, b) ∈ es)) ++ tri es L

/-- **One row** `a` (its columns are the names after it). -/
theorem ph_row (a : List Bool) (es : List (List Bool × List Bool)) (L : List (List Bool))
    (S : Fin 15 → List Bool) (hS : ColOK S) (h4 : S 4 = frm a ++ frs L) (h5 : S 5 = []) (h6 : S 6 = [])
    (h11 : S 11 = recs es) :
    Reach (.run .rowS S) (.run .rowS (Function.update (Function.update S 4 (frs L))
      13 ((L.map fun b => decide ((a, b) ∈ es)).reverse ++ S 13))) := by
  refine (ph_afr a (frs L) .rowS (Or.inl rfl) S h4).trans ?_
  refine (ph_cols a es L _ ⟨by simp [hS.h7], by simp [hS.h8], by simp [hS.h9], by simp [hS.h10],
    by simp [hS.h12]⟩ (by simp) (by simp [h6]) (by simp [h11])).trans ?_
  refine (one0 (q := .colS) (k := 4) rfl (by simp) rfl).trans ?_
  refine (mv (q := .rowE) (src := 5) (dst := 4) (by decide) rfl (fun _ => rfl) rfl (frs L).reverse _
    (by simp [P0, h5])).trans ?_
  refine (clr (q := .cA) (src := 6) rfl (fun _ => rfl) rfl _ _ rfl).trans (Reach.of_eq ?_)
  congr 1
  funext j; fin_cases j <;> simp [Function.update_apply, P0, h5, h6]

/-- **All rows**: from `rowS` with the names `L` on `Rp` to the end of the table. -/
theorem ph_rows (es : List (List Bool × List Bool)) : ∀ (L : List (List Bool)) (S : Fin 15 → List Bool),
    ColOK S → S 4 = frs L → S 5 = [] → S 6 = [] → S 11 = recs es →
    Reach (.run .rowS S) (.run .rowS (Function.update (Function.update S 4 [])
      13 ((tri es L).reverse ++ S 13)))
  | [], S, _, h4, _, _, _ => Reach.of_eq (by congr 1; funext j; fin_cases j <;>
      simp [Function.update_apply, h4, frs, tri])
  | a :: L, S, hS, h4, h5, h6, h11 => by
    refine (ph_row a es L S hS (by simpa [frs] using h4) h5 h6 h11).trans ?_
    refine (ph_rows es L _ ⟨by simp [hS.h7], by simp [hS.h8], by simp [hS.h9], by simp [hS.h10],
      by simp [hS.h12]⟩ (by simp) (by simp [h5]) (by simp [h6]) (by simp [h11])).trans (Reach.of_eq ?_)
    congr 1
    funext j; fin_cases j <;> simp [Function.update_apply, tri]

end VCBConv
