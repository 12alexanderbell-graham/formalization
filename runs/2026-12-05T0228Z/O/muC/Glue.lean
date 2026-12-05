import Closure.MUCMachine4
import Closure.MinUncutBGlue
import Closure.UGCIn
import Closure.UGCConvMachine

/-!
# O155 reader C's `reading_minuncut_main` from the frozen Min-UnCut theorem (run 2026-12-05T0228Z)

`f K φ = (toC G, G.threshold)` with `G = R.reduce K (toMU φ)` for a frozen `MinUncut.Reduction` `R`, computed by
`inC ; pre K ; R.machine ; convComp ; ubC 0`:
* `UGC.inC` (run 2026-12-05T0028Z): reader C's `encCNF3` to OpenAI's formula word, which is bit for bit the
  Min-UnCut challenge's `formulaBits (toMU φ)` (`encFormula_eq_MU`); `pre K` (a finite-state transducer) puts the
  constant `nameBits K` in front, giving `inputBits (K, toMU φ)`;
* the frozen machine at `K` (`MinUncutB.frozenAt`, its own time bound on valid words);
* `MUC.convComp` (`Machine*.lean`): the frozen `Output.bits` to a pair stream, then reader C's counting machine
  `UGC.ubCComp`: `encVGraph (toC G) ++ encNum G.threshold` (`ub_out`), `toC G` the edges `u < v` of the table;
* `optUncut (toC G) = G.opt` (`optUncut_toC`), `toC G` simple (`toC_WF`); the output size bound comes from the
  composed machine (`TM2Compose.output_length_le`).
-/

open Turing OAI OAI.MinUncut UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MUC

/-! ## Re-typing and finiteness -/

noncomputable def retypeIn {α α' β : Type} {ea : α → List Bool} {ea' : α' → List Bool} {eb : β → List Bool}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (g : α' → α) (hg : ∀ a, ea (g a) = ea' a) :
    TM2ComputableInPolyTime ea' eb (f ∘ g) where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun a := by
    have := h.outputsFun (g a)
    rw [hg] at this
    exact this

noncomputable def retypeOut {α β β' : Type} {ea : α → List Bool} {eb : β → List Bool} {eb' : β' → List Bool}
    {g : α → β} {f : α → β'} (h : TM2ComputableInPolyTime ea eb g) (hg : ∀ a, eb (g a) = eb' (f a)) :
    TM2ComputableInPolyTime ea eb' f where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun a := by
    have := h.outputsFun a
    rw [hg] at this
    exact this

theorem cfin {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) (h1 : ∀ k, Finite (hf.tm.Γ k))
    (h2 : ∀ k, Finite (hg.tm.Γ k)) : ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

/-- The output of a polynomial-time computation is polynomially bounded. -/
theorem out_bound {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (Polynomial.X + Polynomial.C (TM2Compose.pushConst h.tm) * h.time).eval (ea a).length := by
  have := TM2Compose.output_length_le h.tm _ _ _ (h.outputsFun a)
  simp only [List.length_map] at this
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  rw [Nat.mul_comm] at this
  exact this

/-! ## The prefix transducer `w ↦ nameBits K ++ w` -/

def δp (K : ℕ) : Bool → Bool → Bool × List Bool
  | false, b => (true, MinUncutGames.BinaryEncoding.nameBits K ++ [b])
  | true, b => (true, [b])

def finp (K : ℕ) : Bool → List Bool
  | false => MinUncutGames.BinaryEncoding.nameBits K
  | true => []

theorem runT_true (K : ℕ) : ∀ w : List Bool, StackMachines.runT (δp K) (finp K) true w = w
  | [] => rfl
  | b :: w => by simp [δp, runT_true K w]

theorem runT_pre (K : ℕ) (w : List Bool) :
    StackMachines.runT (δp K) (finp K) false w = MinUncutGames.BinaryEncoding.nameBits K ++ w := by
  cases w with
  | nil => simp [StackMachines.runT, finp]
  | cons b w => simp [δp, runT_true K w]

noncomputable def preComp (K : ℕ) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (StackMachines.runT (δp K) (finp K) false) :=
  StackMachines.transducer (δp K) (finp K) false ((MinUncutGames.BinaryEncoding.nameBits K).length + 1)
    (fun q b => by cases q <;> simp [δp]) (fun q => by cases q <;> simp [finp])

theorem preComp_fin (K : ℕ) : ∀ k, Finite ((preComp K).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

/-! ## Input: reader C's formula word is the Min-UnCut challenge's -/

section Input
open OAI.MinUncutGames.BinaryFormula OAI.MinUncutGames.BinaryEncoding

def litMU (l : ReaderC.PLit) : Literal := ⟨l.var, !l.neg⟩

def clMU (c : ReaderC.Clause3) : Clause := #v[litMU c.l1, litMU c.l2, litMU c.l3]

def toMU (φ : ReaderC.CNF3) : Formula := ⟨φ.map clMU⟩

theorem frame_eq_MU (l : List Bool) : ClosureUGT.frame l = frame l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ClosureUGT.frame, frame, ih]

theorem encFormula_eq_MU (φ : ReaderC.CNF3) :
    ClosureUGT.encFormula (UGC.toFrozenC φ) = formulaBits (toMU φ) := by
  unfold ClosureUGT.encFormula formulaBits UGC.toFrozenC toMU
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.map_cons, ClosureUGT.encClauses, clausesBits] at ih ⊢
    rw [ih]
    simp [ClosureUGT.encClause, ClosureUGT.encLit, clauseBits, literalBits, clMU, litMU, UGC.clC, UGC.litC,
      nameBits, frame_eq_MU]

theorem litMU_eval (a : ℕ → Bool) (l : ReaderC.PLit) : (litMU l).eval a = true ↔ ReaderC.litTrue a l := by
  rcases l with ⟨v, n⟩
  cases n <;> cases h : a v <;> simp [Literal.eval, ReaderC.litTrue, litMU, h]

theorem toMU_sat (φ : ReaderC.CNF3) : (toMU φ).Satisfiable ↔ ReaderC.Satisfiable3 φ := by
  simp only [Formula.Satisfiable, toMU, List.mem_map, ReaderC.Satisfiable3,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, clMU, ReaderC.clauseTrue, ← litMU_eval, Bool.or_eq_true, or_assoc]

theorem pre_inC (K : ℕ) (φ : ReaderC.CNF3) :
    StackMachines.runT (δp K) (finp K) false (ClosureUGT.encFormula (UGC.toFrozenC φ)) =
      inputBits (K, toMU φ) := by
  rw [runT_pre, encFormula_eq_MU]; rfl

end Input

/-! ## The graph -/

/-- The frozen output's adjacency table. -/
def tblOf (G : Output) : List Bool :=
  (List.finRange G.vertices).flatMap fun u => (List.finRange G.vertices).map fun v => G.adjacent u v

theorem tblOf_length (G : Output) : (tblOf G).length = G.vertices * G.vertices := by
  simp [tblOf, List.length_flatMap, List.sum_replicate]

theorem frm_eq_frame : ∀ l : List Bool, frm l = MinUncutGames.BinaryEncoding.frame l
  | [] => rfl
  | b :: l => by simp [frm, MinUncutGames.BinaryEncoding.frame, frm_eq_frame l]

def orawOf (G : Output) : ORaw := ⟨G.vertices, G.threshold, tblOf G, tblOf_length G⟩

theorem enc_orawOf (G : Output) : (orawOf G).enc = G.bits := by
  simp [ORaw.enc, orawOf, Output.bits, MinUncutGames.BinaryEncoding.nameBits, frm_eq_frame, tblOf]

/-- The frozen output graph as reader C's graph: its edges `u < v`, row by row. -/
def toC (G : Output) : ReaderC.VGraph := ⟨G.vertices, edgesOf G.vertices (tblOf G)⟩

theorem encNum_eq (k : ℕ) : ReaderC.encNum k = tr k.bits := by
  simp [ReaderC.encNum, tr, UGC.binDigits_eq]

theorem ub_out (G : Output) :
    UGC.ubC 0 (orawOf G).out = ReaderC.encVGraphK (toC G, G.threshold) := by
  have hE : ∀ E : List (ℕ × ℕ), ∀ w, UGC.ubC 0 (E.flatMap pc ++ w) =
      E.flatMap (fun e => ReaderC.encNum e.1 ++ ReaderC.encNum e.2) ++ UGC.ubC 0 w := by
    intro E; induction E with
    | nil => intro w; simp
    | cons e E ih => intro w; simp [List.flatMap_cons, pc, UGC.ubC_tk, ih, List.append_assoc]
  simp only [ORaw.out, orawOf, List.append_assoc, UGC.ubC_tk]
  have hl : ∀ x : List Bool, UGC.ubC 0 (lits x) = x := fun x => by
    simpa [UGC.ubC_nil] using UGC.ubC_lits 0 x []
  rw [hE, hl]
  simp [ReaderC.encVGraphK, ReaderC.encVGraph, toC, encNum_eq]

theorem getD_flatMap_uniform {α β : Type} (f : α → List β) (n : ℕ) (hf : ∀ a, (f a).length = n)
    (d : β) : ∀ (L : List α) (i j : ℕ) (hi : i < L.length), j < n →
    (L.flatMap f).getD (i * n + j) d = (f L[i]).getD j d
  | [], i, j, hi, _ => by simp at hi
  | a :: L, 0, j, _, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
    exact List.getD_append _ _ _ _ (by rw [hf]; exact hj)
  | a :: L, i + 1, j, hi, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by rw [hf]; nlinarith)]
    rw [hf, show (i + 1) * n + j - n = i * n + j by rw [Nat.add_mul, one_mul]; omega]
    exact getD_flatMap_uniform f n hf d L i j (by simpa using hi) hj

theorem tblOf_getD (G : Output) (i j : Fin G.vertices) :
    (tblOf G).getD (i.val * G.vertices + j.val) false = G.adjacent i j := by
  unfold tblOf
  rw [getD_flatMap_uniform _ G.vertices (fun a => by simp) false _ i j (by simp) j.isLt]
  simp

theorem countP_sum {α : Type} (p : α → Bool) : ∀ l : List α,
    l.countP p = (l.map fun a => if p a = true then 1 else 0).sum
  | [] => rfl
  | a :: l => by
    rw [List.countP_cons, countP_sum p l]; simp only [List.map_cons, List.sum_cons]; cases p a <;> simp <;> omega

theorem countP_edgesOf (n : ℕ) (tbl : List Bool) (p : ℕ → ℕ → Bool) :
    (edgesOf n tbl).countP (fun e => p e.1 e.2) =
      ∑ u : Fin n, ∑ v : Fin n,
        if (u : ℕ) < v ∧ tbl.getD (u * n + v) false = true ∧ p u v = true then 1 else 0 := by
  unfold edgesOf
  rw [List.countP_flatMap, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp, List.countP_map, List.countP_filter, List.filter_map, List.countP_map]
  rw [countP_sum, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases h1 : (u : ℕ) < v <;> by_cases h2 : tbl.getD (u * n + v) false = true <;>
    by_cases h3 : p u v = true <;> simp [h1, h2, h3]

theorem mem_edgesOf {n : ℕ} {tbl : List Bool} {e : ℕ × ℕ} (h : e ∈ edgesOf n tbl) : e.1 < e.2 ∧ e.2 < n := by
  unfold edgesOf at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨u, hu, v, ⟨hv, huv, _⟩, rfl⟩ := h
  exact ⟨huv, hv⟩

theorem edgesOf_nodup (n : ℕ) (tbl : List Bool) : (edgesOf n tbl).Nodup := by
  unfold edgesOf
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ((List.nodup_range).filter _).map (fun a b h => by simpa using h), ?_⟩
  refine (List.nodup_range).imp ?_
  intro u u' huu' x hx hx'
  simp only [List.mem_map] at hx hx'
  obtain ⟨v, _, rfl⟩ := hx
  obtain ⟨v', _, h⟩ := hx'
  exact huu' (congrArg Prod.fst h).symm

theorem sym2_inj {α : Type} {p p' : α × α} (h : (Sym2.mk p : α × α → Sym2 (α × α)) = Sym2.mk p') : p = p' := by
  have := congrFun h p
  simp at this
  aesop

theorem toC_WF (G : Output) : (toC G).WF := by
  refine ⟨fun e he => ?_, ?_⟩
  · have := mem_edgesOf he
    exact ⟨by simp only [toC]; omega, this.2, by omega⟩
  · exact (edgesOf_nodup _ _).map (fun a b h => sym2_inj h)

/-- Reader C's uncut count of a vertex set is the frozen uncut count of its indicator cut. -/
theorem uncut_toC (G : Output) (S : Finset ℕ) :
    (toC G).uncut S = G.uncut (fun u => decide (u.val ∈ S)) := by
  unfold ReaderC.VGraph.uncut toC
  rw [← List.countP_eq_length_filter]
  simp only
  rw [countP_edgesOf G.vertices (tblOf G) (fun a b => decide ((a ∈ S) = (b ∈ S)))]
  unfold Output.uncut
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
  rw [tblOf_getD]
  by_cases h1 : u < v <;> by_cases h2 : G.adjacent u v = true <;> by_cases h3 : (↑u ∈ S) <;>
    by_cases h4 : (↑v ∈ S) <;> simp [h1, h2, h3, h4, Fin.lt_def]

theorem optUncut_toC (G : Output) : (toC G).optUncut = G.opt := by
  apply le_antisymm
  · obtain ⟨cut, hc⟩ := ClosureMinUncut.exists_cut_opt G
    let S : Finset ℕ := (Finset.univ.filter fun u : Fin G.vertices => cut u = true).map Fin.valEmbedding
    have hS : S ⊆ Finset.range (toC G).n := by
      intro x hx
      simp only [S, Finset.mem_map, Fin.valEmbedding_apply] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact Finset.mem_range.2 i.isLt
    have hcut : (fun u : Fin G.vertices => decide (u.val ∈ S)) = cut := by
      funext u
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
      by_cases h : cut u = true
      · simp only [h, decide_eq_true_eq]; exact ⟨u, h, rfl⟩
      · simp only [Bool.not_eq_true] at h
        simp only [h, decide_eq_false_iff_not, not_exists, not_and]
        intro x hx hxu; rw [Fin.ext hxu] at hx; simp [h] at hx
    unfold ReaderC.VGraph.optUncut
    apply Nat.sInf_le
    exact ⟨S, hS, by rw [uncut_toC, hcut, hc]⟩
  · have hne : {c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range (toC G).n ∧ c = (toC G).uncut S}.Nonempty :=
      ⟨_, ∅, Finset.empty_subset _, rfl⟩
    obtain ⟨S, -, hS⟩ := Nat.sInf_mem hne
    unfold ReaderC.VGraph.optUncut
    rw [hS, uncut_toC]
    exact ClosureMinUncut.opt_le_uncut G _

/-! ## The closure -/

/-- **Reader C's thm:main of Min-UnCut, from any frozen reduction.** -/
theorem closure_C_minuncut_main (R : Reduction) : type_of% @ReaderC.reading_minuncut_main := by
  intro K hK
  let h01 := TM2Compose.Poly'.compPoly UGC.inC.comp (preComp K)
  let h1 : TM2ComputableInPolyTime ReaderC.encCNF3 (fun ψ : MinUncutGames.BinaryFormula.Formula => inputBits (K, ψ))
      toMU := retypeOut h01 (fun φ => pre_inC K φ)
  let h2 := TM2Compose.Poly'.compPoly h1 (MinUncutB.frozenAt R K)
  let h3 : TM2ComputableInPolyTime Output.bits (id : List Bool → List Bool) (ORaw.out ∘ orawOf) :=
    retypeIn convComp orawOf enc_orawOf
  let h4 := TM2Compose.Poly'.compPoly h3 UGC.ubCComp
  let h5 := TM2Compose.Poly'.compPoly h2 h4
  let h6 : TM2ComputableInPolyTime ReaderC.encCNF3 ReaderC.encVGraphK
      (fun φ => (toC (R.reduce K (toMU φ)), (R.reduce K (toMU φ)).threshold)) :=
    retypeOut h5 (fun φ => ub_out _)
  have f1 : ∀ k, Finite (h01.tm.Γ k) := cfin _ _ UGC.inC.fin (preComp_fin K)
  have f2 : ∀ k, Finite (h2.tm.Γ k) := cfin h1 _ f1 R.finiteAlphabet
  have f4 : ∀ k, Finite (h4.tm.Γ k) := cfin h3 _ convComp_fin UGC.ubCComp_fin
  have f5 : ∀ k, Finite (h5.tm.Γ k) := cfin _ _ f2 f4
  refine ⟨_, ⟨h6, f5⟩, ⟨_, fun φ => out_bound h6 φ⟩, fun φ => ⟨toC_WF _,
    (R.reduce K (toMU φ)).threshold_pos, fun hs => ?_, fun hs => ?_⟩⟩
  · show (toC _).optUncut ≤ _
    rw [optUncut_toC]; exact R.yes K hK _ ((toMU_sat φ).2 hs)
  · show _ < (toC _).optUncut
    rw [optUncut_toC]; exact R.no K hK _ (fun h => hs ((toMU_sat φ).1 h))

end MUC

#print axioms MUC.closure_C_minuncut_main
