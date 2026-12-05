import Closure.MUAMachine3
import Closure.MUAPre
import Closure.MinUncut
import Closure.UGAIn
import Closure.UGAGlue
import Closure.UGAConvMachine
import Closure.TM2Compose

/-!
# O155 reader A's `reading_minuncut_main` from OpenAI's frozen Min-UnCut theorem (run 2026-12-05T0228Z)

`MUA.closure_A_minuncut_main R`: from a frozen `MinUncut.Reduction` `R`, reader A's thm:main of Min-UnCut. At a fixed
`K`, reader A's formula word goes through
1. `UGA.inA` (reader A's formula word to OpenAI's formula word, run 2026-12-05T0028Z) and the constant prefix
   `nameBits K` (`PrefixM.prefixComp`): together `inputBits (K, toMUA φ)`;
2. OpenAI's frozen machine at `K` (`frozenAt`, as reader B's closure, run 2026-12-04T1628Z);
3. the generator `MUA.genU` (frozen `Output.bits` to a pair stream) and reader A's counting machine `UGA.ubAComp`;
the output is `encGraphK (toSAU G, G.threshold)`: the same graph (edges `u < v` of the table, row by row) and the
same threshold. `optUncut (toSAU G) = G.opt` (`optUncut_toSAU`), `toMUA φ` satisfiable iff `φ` is (`toMUA_sat`).
-/

open Turing OAI OAI.MinUncut OAI.MinUncutGames.BinaryEncoding OAI.MinUncutGames.BinaryFormula UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MUA

/-! ## 1. The machine's edge list is `edgesOf` -/

theorem entP_eq (u : ℕ) : ∀ (xs : List Bool) (c0 a : ℕ),
    entP u c0 a xs = ((List.range' c0 xs.length).filter
      (fun v => decide (c0 + a ≤ v) && xs.getD (v - c0) false)).map (fun v => (u, v))
  | [], c0, a => by simp [entP]
  | x :: xs, c0, a + 1 => by
    rw [entP, entP_eq u xs (c0 + 1) a, List.length_cons, List.range'_succ, List.filter_cons]
    simp only [show ¬ (c0 + (a + 1) ≤ c0) by omega, decide_false, Bool.false_and, Bool.false_eq_true,
      ite_false]
    congr 1
    apply List.filter_congr
    intro v hv
    rw [List.mem_range'_1] at hv
    rw [show v - c0 = (v - (c0 + 1)) + 1 by omega, List.getD_cons_succ, show c0 + (a + 1) = c0 + 1 + a by omega]
  | x :: xs, c0, 0 => by
    rw [entP, entP_eq u xs (c0 + 1) 0, List.length_cons, List.range'_succ, List.filter_cons]
    have hf : (List.range' (c0 + 1) xs.length).filter
        (fun v => decide (c0 + 0 ≤ v) && (x :: xs).getD (v - c0) false) =
        (List.range' (c0 + 1) xs.length).filter (fun v => decide (c0 + 1 + 0 ≤ v) && xs.getD (v - (c0 + 1)) false) := by
      apply List.filter_congr
      intro v hv
      rw [List.mem_range'_1] at hv
      rw [show v - c0 = (v - (c0 + 1)) + 1 by omega, List.getD_cons_succ]
      simp only [decide_eq_true (show c0 + 0 ≤ v by omega), decide_eq_true (show c0 + 1 + 0 ≤ v by omega)]
    rw [hf]
    cases x <;> simp

theorem row_eq (n : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) (u : ℕ) (hu : u < n) :
    ((List.range n).filter (fun v => decide (u < v) && tbl.getD (u * n + v) false)).map (fun v => (u, v)) =
    entP u 0 (u + 1) ((tbl.drop (u * n)).take n) := by
  have hun : u * n + n ≤ n * n := by nlinarith
  have hlen : ((tbl.drop (u * n)).take n).length = n := by simp [hl]; omega
  rw [entP_eq, hlen, ← List.range_eq_range']
  congr 1
  apply List.filter_congr
  intro v hv
  rw [List.mem_range] at hv
  rw [Nat.sub_zero, MCBE.getD_row n tbl hl u v hu hv]
  congr 1
  simp only [decide_eq_decide]; omega

theorem rowsP_eq' (n : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) : ∀ (r i : ℕ), i + r = n →
    (List.range' i r).flatMap (fun u => ((List.range n).filter
      (fun v => decide (u < v) && tbl.getD (u * n + v) false)).map (fun v => (u, v))) = rowsP n i r (tbl.drop (i * n))
  | 0, i, _ => by simp [rowsP]
  | r + 1, i, h => by
    rw [List.range'_succ, List.flatMap_cons, row_eq n tbl hl i (by omega), rowsP_eq' n tbl hl r (i + 1)
      (by omega), rowsP, List.drop_drop]
    congr 3; ring

theorem rowsP_eq (n : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) : rowsP n 0 n tbl = edgesOf n tbl := by
  have h := rowsP_eq' n tbl hl n 0 (by omega)
  rw [← List.range_eq_range', Nat.zero_mul, List.drop_zero] at h
  rw [← h]; rfl

/-! ## 2. The frozen table -/

def tableU (G : Output) : List Bool :=
  (List.finRange G.vertices).flatMap fun u => (List.finRange G.vertices).map fun v => G.adjacent u v

theorem tableU_length (G : Output) : (tableU G).length = G.vertices * G.vertices := by
  simp [tableU, List.length_flatMap, List.sum_replicate]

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

theorem tableU_getD (G : Output) (i j : Fin G.vertices) :
    (tableU G).getD (i.val * G.vertices + j.val) false = G.adjacent i j := by
  unfold tableU
  rw [getD_flatMap_uniform _ G.vertices (fun a => by simp) false _ i j (by simp) j.isLt]
  simp

theorem lsum_range (g : ℕ → ℕ) : ∀ n, ((List.range n).map g).sum = ∑ u ∈ Finset.range n, g u
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsum_range g n, Finset.sum_range_succ]; simp

theorem countP_sum {α : Type} (p : α → Bool) : ∀ l : List α,
    l.countP p = (l.map fun x => if p x = true then 1 else 0).sum
  | [] => rfl
  | a :: l => by
    rw [List.countP_cons, countP_sum p l]; simp only [List.map_cons, List.sum_cons]; cases p a <;> simp <;> omega

theorem countP_edgesOf (n : ℕ) (tbl : List Bool) (p : ℕ × ℕ → Bool) :
    (edgesOf n tbl).countP p = ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n,
      if u < v ∧ tbl.getD (u * n + v) false = true ∧ p (u, v) = true then 1 else 0 := by
  unfold edgesOf
  rw [List.countP_flatMap]
  simp only [Function.comp_def]
  rw [lsum_range]
  apply Finset.sum_congr rfl; intro u _
  rw [List.countP_map, List.countP_filter, countP_sum, lsum_range]
  apply Finset.sum_congr rfl; intro v _
  by_cases h1 : u < v <;> by_cases h2 : tbl.getD (u * n + v) false = true <;>
    by_cases h3 : p (u, v) = true <;> simp [h1, h2, h3, Function.comp_def]

theorem mem_edgesOf {n : ℕ} {tbl : List Bool} {e : ℕ × ℕ} (h : e ∈ edgesOf n tbl) :
    e.1 < n ∧ e.2 < n ∧ e.1 < e.2 := by
  simp only [edgesOf, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨u, hu, v, ⟨hv, huv, _⟩, rfl⟩ := h
  exact ⟨hu, hv, huv⟩

theorem edgesOf_nodup (n : ℕ) (tbl : List Bool) : (edgesOf n tbl).Nodup := by
  unfold edgesOf
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ((List.nodup_range).filter _).map (fun a b h => by simpa using h), ?_⟩
  refine (List.nodup_range (n := n)).imp ?_
  intro a b hab
  show List.Disjoint _ _
  rw [List.disjoint_left]
  intro x hxa hxb
  simp only [List.mem_map] at hxa hxb
  obtain ⟨v, _, rfl⟩ := hxa
  obtain ⟨v', _, h⟩ := hxb
  exact hab (congrArg Prod.fst h).symm

/-! ## 3. The frozen graph as reader A's graph -/

def toSAU (G : Output) : ReaderA.SGraph where
  n := G.vertices
  edges := edgesOf G.vertices (tableU G)
  valid e he := by
    obtain ⟨h1, h2, h3⟩ := mem_edgesOf he
    exact ⟨h1, h2, by omega⟩
  simple := (edgesOf_nodup _ _).map (fun a b h => UGB.sym2_inj h)

theorem uncut_toSAU (G : Output) (S : Finset ℕ) :
    (toSAU G).uncut S = G.uncut (fun u => decide (u.val ∈ S)) := by
  simp only [ReaderA.SGraph.uncut, toSAU]
  rw [countP_edgesOf, Finset.sum_range]
  simp only [Output.uncut]
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl; intro v _
  rw [tableU_getD]
  dsimp only
  have e1 : (u < v) ↔ (u.val < v.val) := Fin.lt_def
  by_cases h1 : u.val < v.val <;> have h1' := h1 <;> rw [← e1] at h1' <;> by_cases h2 : G.adjacent u v = true <;>
    by_cases h3 : u.val ∈ S <;> by_cases h4 : v.val ∈ S <;> simp [h1, h1', h2, h3, h4]

theorem optUncut_toSAU (G : Output) : (toSAU G).optUncut = G.opt := by
  classical
  apply le_antisymm
  · obtain ⟨cut, hc⟩ := ClosureMinUncut.exists_cut_opt G
    let S : Finset ℕ := (Finset.range G.vertices).filter fun u => ∃ h : u < G.vertices, cut ⟨u, h⟩ = true
    have hS : S ⊆ Finset.range G.vertices := Finset.filter_subset _ _
    have hcut : (fun u : Fin G.vertices => decide (u.val ∈ S)) = cut := by
      funext u
      have : u.val ∈ S ↔ cut u = true := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨u.isLt, u.isLt, h⟩⟩
      by_cases h : cut u = true <;> simp_all
    apply Nat.find_min'
    refine ⟨S, hS, ?_⟩
    rw [uncut_toSAU, hcut, hc]
  · have h := Nat.find_spec (⟨(toSAU G).edges.length, ∅, Finset.empty_subset _, List.countP_le_length⟩ :
      ∃ k, ∃ S : Finset ℕ, S ⊆ Finset.range (toSAU G).n ∧ (toSAU G).uncut S ≤ k)
    obtain ⟨S, _, hS⟩ := h
    rw [uncut_toSAU] at hS
    exact (ClosureMinUncut.opt_le_uncut G _).trans hS

/-! ## 4. Words -/

theorem frm_eq_frame : ∀ l : List Bool, frm l = MinUncutGames.BinaryEncoding.frame l
  | [] => rfl
  | b :: l => by simp [frm, MinUncutGames.BinaryEncoding.frame, frm_eq_frame l]

def rawOfU (G : Output) : RawU := ⟨G.vertices, tableU G, G.threshold, tableU_length G⟩

theorem enc_rawOfU (G : Output) : (rawOfU G).enc = G.bits := by
  simp [RawU.enc, rawOfU, Output.bits, nameBits, frm_eq_frame, tableU, List.append_assoc]

theorem encNatA_frm (l : List Bool) : (l.flatMap fun b => [true, b]) ++ [false] = frm l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [frm, ← ih]

theorem encNatA (k : ℕ) : ReaderA.encNat k = frm k.bits := encNatA_frm _

theorem ubA_entries : ∀ (L : List (ℕ × ℕ)) (w : List Bool),
    UGA.ubA 0 (L.flatMap (fun e => entryU e.1 e.2) ++ w) =
      (L.flatMap fun e => true :: (ReaderA.encNat e.1 ++ ReaderA.encNat e.2)) ++ UGA.ubA 0 w
  | [], w => by simp
  | e :: L, w => by
    have ih := ubA_entries L w
    rw [List.flatMap_cons, List.append_assoc, show entryU e.1 e.2 = lits [true] ++ (tk e.1 ++ (tk e.2 ++ [])) by
      simp [entryU]]
    rw [List.append_assoc, UGA.ubA_lits, List.append_assoc, UGA.ubA_tk, List.append_assoc, UGA.ubA_tk,
      List.nil_append, ih]
    simp

theorem ubA_out (G : Output) :
    UGA.ubA 0 (rawOfU G).out = ReaderA.encGraphK (toSAU G, G.threshold) := by
  simp only [RawU.out, rawOfU, streamU, rowsP_eq _ _ (tableU_length G), List.append_assoc]
  have hl : ∀ x, UGA.ubA 0 (lits x) = x := fun x => by simpa [UGA.ubA_nil] using UGA.ubA_lits 0 x []
  rw [UGA.ubA_tk, ubA_entries, UGA.ubA_lits, hl]
  simp [ReaderA.encGraphK, ReaderA.encSGraph, ReaderA.encList, toSAU, encNatA, List.append_assoc]

/-! ## 5. Reader A's formula words, as OpenAI's Min-UnCut formula words -/

def toMUA (φ : ReaderA.Formula3) : Formula :=
  ⟨φ.map fun c => #v[⟨c.1.var, !c.1.neg⟩, ⟨c.2.1.var, !c.2.1.neg⟩, ⟨c.2.2.var, !c.2.2.neg⟩]⟩

theorem frame_eq_UGT : ∀ l : List Bool, ClosureUGT.frame l = MinUncutGames.BinaryEncoding.frame l
  | [] => rfl
  | b :: l => by simp [ClosureUGT.frame, MinUncutGames.BinaryEncoding.frame, frame_eq_UGT l]

theorem encFormula_eq_MU (φ : ReaderA.Formula3) :
    ClosureUGT.encFormula (ClosureUGT.toFrozenA φ) = formulaBits (toMUA φ) := by
  unfold ClosureUGT.encFormula ClosureUGT.toFrozenA formulaBits toMUA
  simp only
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.map_cons, ClosureUGT.encClauses, clausesBits] at ih ⊢
    rw [ih]
    simp [ClosureUGT.encClause, ClosureUGT.encLit, clauseBits, literalBits, nameBits, frame_eq_UGT]

theorem litMU_eval (a : ℕ → Bool) (l : ReaderA.Lit) :
    (⟨l.var, !l.neg⟩ : Literal).eval a = l.eval a := by
  rcases l with ⟨v, n⟩
  cases n <;> simp [Literal.eval, ReaderA.Lit.eval]

theorem toMUA_sat (φ : ReaderA.Formula3) : (toMUA φ).Satisfiable ↔ ReaderA.Satisfiable3 φ := by
  simp only [Formula.Satisfiable, toMUA, List.mem_map, ReaderA.Satisfiable3,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, ReaderA.clause3Sat, ← litMU_eval, Bool.or_eq_true, or_assoc]

/-! ## 6. Machines -/

/-- Re-type the output encoding of a machine (same machine, same words). -/
noncomputable def retypeO {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} (g : α → γ) (h : TM2ComputableInPolyTime ea eb f) (e : ∀ a, ec (g a) = eb (f a)) :
    TM2ComputableInPolyTime ea ec g where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by rw [e a]; exact h.outputsFun a

noncomputable def frozenAt (R : Reduction) (K : ℕ) :
    TM2ComputableInPolyTime (fun ψ : Formula => inputBits (K, ψ)) Output.bits (R.reduce K) where
  toTM2ComputableAux := R.machine.toTM2ComputableAux
  time := R.time K
  outputsFun ψ := by
    refine TM2Compose.TM2OutputsInTime.mono (R.runtime K ψ) ?_
    apply TM2Compose.eval_mono_nat
    simp [inputBits]

theorem compPoly_fin {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g)
    (h1 : ∀ k, Finite (hf.tm.Γ k)) (h2 : ∀ k, Finite (hg.tm.Γ k)) :
    ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

/-- **Reader A's thm:main of Min-UnCut, from the frozen reduction.** -/
theorem closure_A_minuncut_main (R : Reduction) : type_of% @ReaderA.reading_minuncut_main := by
  intro K hK
  let c2 := TM2Compose.Poly'.compPoly UGA.inA.comp (PrefixM.prefixComp (nameBits K))
  let c2' : TM2ComputableInPolyTime ReaderA.encFormula3 (fun ψ : Formula => inputBits (K, ψ)) toMUA :=
    retypeO toMUA c2 (fun φ => by
      simp [Function.comp, inputBits, encFormula_eq_MU])
  let c3 := TM2Compose.Poly'.compPoly c2' (frozenAt R K)
  let c3' : TM2ComputableInPolyTime ReaderA.encFormula3 RawU.enc (fun φ => rawOfU (R.reduce K (toMUA φ))) :=
    retypeO _ c3 (fun φ => by simp [Function.comp, enc_rawOfU])
  let c4 := TM2Compose.Poly'.compPoly c3' genU
  let c5 := TM2Compose.Poly'.compPoly c4 UGA.ubAComp
  let c6 : TM2ComputableInPolyTime ReaderA.encFormula3 ReaderA.encGraphK
      (fun φ => (toSAU (R.reduce K (toMUA φ)), (R.reduce K (toMUA φ)).threshold)) :=
    retypeO _ c5 (fun φ => by simp [Function.comp, ubA_out])
  have f2 : ∀ k, Finite (c2.tm.Γ k) := compPoly_fin _ _ UGA.inA.fin (PrefixM.prefixComp_fin _)
  have f3 : ∀ k, Finite (c3.tm.Γ k) := compPoly_fin c2' (frozenAt R K) f2 R.finiteAlphabet
  have f4 : ∀ k, Finite (c4.tm.Γ k) := compPoly_fin c3' genU f3 genU_fin
  have f5 : ∀ k, Finite (c5.tm.Γ k) := compPoly_fin c4 UGA.ubAComp f4 UGA.ubAComp_fin
  refine ⟨_, ⟨c6, f5⟩, fun φ => ⟨(R.reduce K (toMUA φ)).threshold_pos, fun hs => ?_, fun hs => ?_⟩⟩
  · rw [optUncut_toSAU]; exact R.yes K hK _ ((toMUA_sat φ).2 hs)
  · rw [optUncut_toSAU]; exact R.no K hK _ (fun h => hs ((toMUA_sat φ).1 h))

end MUA

#print axioms MUA.optUncut_toSAU
#print axioms MUA.ubA_out
#print axioms MUA.toMUA_sat
#print axioms MUA.closure_A_minuncut_main
