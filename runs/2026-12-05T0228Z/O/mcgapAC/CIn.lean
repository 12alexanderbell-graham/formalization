import Closure.MCCNorm
import Closure.UGCConvMachine

/-!
# O155 reader C, `reading_maxcut_gap`: reader C's code of `normC` and the input language (run 2026-12-05T0228Z, fork F)

* `ubC_streamE`: reader C's counting machine `UGC.ubC 0` turns the edge-list pair stream `streamE true` into
  `ReaderC.encWGraph (normC S)` (edge count `E + P = M` in the header, `encRat (1/M) = false :: encNum 1 ++ encNum M`).
* `langC`: reader C's formula, through the input bridge `UGC.inC` (OpenAI's formula word `ClosureUGT.encFormula`), is in
  the library's 3SAT language (`MaxCutGames.BinaryLanguage.language`, the language of `MCGap.gap_core`) exactly when
  it is satisfiable: the Unique Games challenge's formula word is the library's `formulaBits` of the same formula.
-/

open OAI OAI.OptimalMaxCut

namespace MCB

open UGB (tk lits)

theorem encRat_one_div (M : ℕ) (hM : 0 < M) :
    ReaderC.encRat (1 / (M : ℚ)) = false :: (ReaderC.encNum 1 ++ ReaderC.encNum M) := by
  unfold ReaderC.encRat
  have hpos : (0 : ℚ) < 1 / (M : ℚ) := by positivity
  rw [decide_eq_false (not_lt.2 hpos.le), one_div, Rat.inv_natCast_num, Rat.inv_natCast_den, if_neg (by omega),
    Int.sign_eq_one_of_pos (by exact_mod_cast hM)]
  rfl

theorem ubC_entry (M u v : ℕ) (hM : 0 < M) (w : List Bool) :
    UGC.ubC 0 (entry true M u v ++ w) =
      (ReaderC.encNum u ++ ReaderC.encNum v ++ ReaderC.encRat (1 / (M : ℚ))) ++ UGC.ubC 0 w := by
  rw [encRat_one_div M hM]
  simp only [entry, if_true, List.nil_append, List.append_assoc]
  rw [UGC.ubC_tk, UGC.ubC_tk, UGC.ubC_lits, UGC.ubC_tk, UGC.ubC_tk]
  simp

theorem ubC_flatMap {α : Type} (h h' : α → List Bool) (hh : ∀ x w, UGC.ubC 0 (h x ++ w) = h' x ++ UGC.ubC 0 w) :
    ∀ (L : List α) (w : List Bool), UGC.ubC 0 (L.flatMap h ++ w) = L.flatMap h' ++ UGC.ubC 0 w
  | [], w => rfl
  | x :: L, w => by
    simp only [List.flatMap_cons, List.append_assoc, hh, ubC_flatMap h h' hh L w]

/-- **Reader C's code of the normalised graph.** -/
theorem ubC_streamE (S : ScaledGraph) :
    UGC.ubC 0 (streamE true S.graph.vertices S.scale (MCGap.table S.graph)) = ReaderC.encWGraph (normC S) := by
  have hM := Mv_pos S
  unfold streamE ReaderC.encWGraph
  rw [normC_length]
  simp only [if_true, List.append_nil, List.append_assoc]
  rw [UGC.ubC_tk, UGC.ubC_tk]
  congr 2
  set L : List (ℕ × ℕ) := edgesOf S.graph.vertices (MCGap.table S.graph) ++
    List.replicate (Pv S.scale (MCGap.table S.graph)) (S.graph.vertices, S.graph.vertices) with hLdef
  have hE : (normC S).edges = L.map (fun e => (e.1, e.2, 1 / (Mv S.scale (MCGap.table S.graph) : ℚ))) := by
    simp [normC, L, List.map_append, List.map_replicate]
  have hL : (edgesOf S.graph.vertices (MCGap.table S.graph)).flatMap
        (fun e => entry true (Mv S.scale (MCGap.table S.graph)) e.1 e.2) ++
      (List.replicate (Pv S.scale (MCGap.table S.graph))
        (entry true (Mv S.scale (MCGap.table S.graph)) S.graph.vertices S.graph.vertices)).flatten =
      L.flatMap (fun e => entry true (Mv S.scale (MCGap.table S.graph)) e.1 e.2) := by
    simp [L, List.flatMap_append, List.flatMap_def, List.map_replicate]
  rw [hL, hE, List.flatMap_map, ← List.append_nil (L.flatMap _),
    ubC_flatMap _ _ (fun e w => ubC_entry _ e.1 e.2 hM w), UGC.ubC_nil, List.append_nil]
  simp only [List.append_assoc]

section Input
open OAI.MaxCutGames.BinaryFormula OAI.MaxCutGames.BinaryEncoding

theorem frame_eq_UGT (l : List Bool) : ClosureUGT.frame l = frame l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ClosureUGT.frame, frame, ih]

/-- Reader C's literal in the library's formula type (`positive = !neg`, as `UGC.litC`). -/
def litMCC (l : ReaderC.PLit) : Literal := ⟨l.var, !l.neg⟩

def clMCC (C : ReaderC.Clause3) : Clause := #v[litMCC C.l1, litMCC C.l2, litMCC C.l3]

def toMCC (φ : ReaderC.CNF3) : Formula := ⟨φ.map clMCC⟩

theorem encFormula_eq_MCC (φ : ReaderC.CNF3) :
    ClosureUGT.encFormula (UGC.toFrozenC φ) = formulaBits (toMCC φ) := by
  unfold ClosureUGT.encFormula formulaBits toMCC UGC.toFrozenC
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.map_cons, ClosureUGT.encClauses, clausesBits] at ih ⊢
    rw [ih]
    simp [ClosureUGT.encClause, ClosureUGT.encLit, clauseBits, literalBits, UGC.clC, UGC.litC, clMCC, litMCC,
      nameBits, frame_eq_UGT]

theorem litMCC_eval (a : ℕ → Bool) (l : ReaderC.PLit) : (litMCC l).eval a = true ↔ ReaderC.litTrue a l := by
  rcases l with ⟨v, n⟩
  cases n <;> cases h : a v <;> simp [Literal.eval, litMCC, ReaderC.litTrue, h]

theorem toMCC_sat (φ : ReaderC.CNF3) : (toMCC φ).Satisfiable ↔ ReaderC.Satisfiable3 φ := by
  simp only [Formula.Satisfiable, toMCC, List.mem_map, ReaderC.Satisfiable3, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, clMCC, ReaderC.clauseTrue, ← litMCC_eval, Bool.or_eq_true, or_assoc]

/-- **Reader C's formulas through the input bridge are in the library's 3SAT language exactly when satisfiable.** -/
theorem langC (φ : ReaderC.CNF3) :
    MaxCutGames.BinaryLanguage.language (ClosureUGT.encFormula (UGC.toFrozenC φ)) ↔ ReaderC.Satisfiable3 φ := by
  rw [encFormula_eq_MCC, ← toMCC_sat]
  unfold MaxCutGames.BinaryLanguage.language
  rw [decodeFormula_encoded]
  simp

end Input

end MCB

#print axioms MCB.ubC_streamE
#print axioms MCB.langC
