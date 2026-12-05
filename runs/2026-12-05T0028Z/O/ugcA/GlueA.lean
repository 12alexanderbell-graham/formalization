import Closure.UGAIface
import Closure.UGBGlue
import Closure.TM2Compose
import Closure.TM2Transducer
import Closure.UGamesBridgeCL

/-!
# O155 reader A's `reading_ugc` and `reading_ugc_conjecture` from the frozen `theorem11` (run 2026-12-05T0028Z)

Reader A's map is `φ ↦ toConjA (construct (encFormula (toFrozenA φ)))` (resp. `transA e (construct …)`), computed by
the input bridge `inA`, the frozen machine and an output converter. `toFrozenA φ` is satisfiable exactly when `φ` is
(`toFrozenA_sat`); reader A's value of the converted game is the frozen ratio of the corresponding labeling
(`valueA_conj`, `valueA_vec`), so completeness and soundness carry over. Reader A's `IsSimple`, `IsBipartite` and
`IsTranslation` of `transA e g` follow from the frozen `SimpleBipartite` and `IsTranslationInstance`; reader A's
simplicity is distinctness of ordered pairs (curried `Sym2.mk`), weaker than the frozen injectivity.
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.Foundations.Complexity
open OAI.UniqueGamesTheorem.Explicit.MachineOutputContract

namespace UGA

/-! ## Input -/

section Input
open OAI.UniqueGamesTheorem.BinaryFormula

theorem litA_eval (a : ℕ → Bool) (l : ReaderA.Lit) :
    (⟨l.var, !l.neg⟩ : Literal).eval a = l.eval a := by
  rcases l with ⟨v, n⟩
  cases n <;> simp [Literal.eval, ReaderA.Lit.eval]

theorem toFrozenA_sat (φ : ReaderA.Formula3) :
    (ClosureUGT.toFrozenA φ).Satisfiable ↔ ReaderA.Satisfiable3 φ := by
  simp only [Formula.Satisfiable, ClosureUGT.toFrozenA, List.mem_map, ReaderA.Satisfiable3,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, ReaderA.clause3Sat, ← litA_eval, Bool.or_eq_true, or_assoc]

/-- **Reader A's formulas, translated, are exactly the frozen Unique Games 3SAT's YES words of satisfiable
formulas.** -/
theorem ug_language_A (φ : ReaderA.Formula3) :
    BinaryLanguage.language (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ)) ↔ ReaderA.Satisfiable3 φ := by
  rw [ClosureUGT.language_encFormula, toFrozenA_sat]

end Input

/-! ## Values -/

theorem valueA_conj {q : ℕ} (g : Instance (q + 1)) (L : Fin g.vertices → Fin (q + 1)) :
    (((toConjA g).value L : ℚ) : ℝ) = UGB.ratio g L := by
  unfold ReaderA.UGInst.value UGB.ratio
  rw [UGB.countSatisfied_eq]
  push_cast
  congr 2
  · simp only [toConjA, List.countP_map]
    congr 2
    funext c
    simp only [Function.comp_apply, Constraint.satisfied, ClosureUGT.tablePerm, Equiv.coe_fn_mk]
    exact decide_eq_decide.2 eq_comm
  · simp [toConjA]

theorem le_valA_conj {q : ℕ} (g : Instance (q + 1)) (L : Fin g.vertices → Fin (q + 1)) {x : ℝ}
    (h : x ≤ UGB.ratio g L) : x ≤ (((toConjA g).val : ℚ) : ℝ) := by
  refine h.trans ((valueA_conj g L) ▸ ?_)
  exact_mod_cast Finset.le_sup' (toConjA g).value (Finset.mem_univ L)

theorem valA_le_conj {q : ℕ} (g : Instance (q + 1)) {x : ℝ} (h : ∀ L, UGB.ratio g L ≤ x) :
    (((toConjA g).val : ℚ) : ℝ) ≤ x := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (toConjA g).value
  unfold ReaderA.UGInst.val
  rw [ha]
  convert h a using 1
  convert valueA_conj g a using 3

theorem valueA_vec {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (g : Instance q)
    (a : Fin g.vertices → ReaderA.F2Vec s) :
    (((ClosureUGT.transA e g).value a : ℚ) : ℝ) = UGB.ratio g (fun x => e.symm (a x)) := by
  unfold ReaderA.UGInst.value UGB.ratio
  rw [UGB.countSatisfied_eq]
  push_cast
  congr 2
  · simp only [ClosureUGT.transA, List.countP_map]
    congr 2
    funext c
    simp only [Function.comp_apply, Constraint.satisfied, ClosureUGT.tablePerm, Equiv.trans_apply,
      Equiv.coe_fn_mk]
    exact decide_eq_decide.2 ⟨fun h => by rw [h]; simp, fun h => by rw [h]; simp⟩
  · simp [ClosureUGT.transA]

theorem le_valA_vec {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (g : Instance q) (L : Fin g.vertices → Fin q)
    {x : ℝ} (h : x ≤ UGB.ratio g L) : x ≤ (((ClosureUGT.transA e g).val : ℚ) : ℝ) := by
  have hv := valueA_vec e g (fun v => e (L v))
  simp only [Equiv.symm_apply_apply] at hv
  refine h.trans (hv ▸ ?_)
  exact_mod_cast Finset.le_sup' (ClosureUGT.transA e g).value (Finset.mem_univ (fun v => e (L v)))

theorem valA_le_vec {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (g : Instance q) {x : ℝ}
    (h : ∀ L, UGB.ratio g L ≤ x) : (((ClosureUGT.transA e g).val : ℚ) : ℝ) ≤ x := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ClosureUGT.transA e g).value
  unfold ReaderA.UGInst.val
  rw [ha]
  convert h (fun x => e.symm (a x)) using 1
  convert valueA_vec e g a using 3

/-! ## Shape -/

theorem mem_transA {q s : ℕ} {e : Fin q ≃ ReaderA.F2Vec s} {g : Instance q} {x}
    (hx : x ∈ (ClosureUGT.transA e g).cons) :
    ∃ c ∈ g.constraints, x = (c.source, c.target,
      (e.symm.trans (ClosureUGT.tablePerm c.permutation)).trans e) := by
  have hx' : x ∈ g.constraints.map (fun c =>
      (c.source, c.target, (e.symm.trans (ClosureUGT.tablePerm c.permutation)).trans e)) := hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx'
  exact ⟨c, hc, rfl⟩

theorem mem_idx {q : ℕ} {g : Instance q} {c} (hc : c ∈ g.constraints) :
    ∃ i : Fin g.constraints.length, g.constraints[i] = c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact ⟨⟨i, hi⟩, rfl⟩

theorem isSimple_transA {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (g : Instance q) (h : SimpleBipartite g) :
    (ClosureUGT.transA e g).IsSimple := by
  unfold ReaderA.UGInst.IsSimple
  simp only [ClosureUGT.transA, List.map_map]
  have hnd : g.constraints.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    apply h.endpoints_injective
    simp only [List.get_eq_getElem] at hij
    simp [hij]
  refine hnd.map_on ?_
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := mem_idx hx
  obtain ⟨j, rfl⟩ := mem_idx hy
  have := UGB.sym2_inj hxy
  rw [h.endpoints_injective this]

theorem isBipartite_transA {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (g : Instance q) (h : SimpleBipartite g) :
    (ClosureUGT.transA e g).IsBipartite := by
  refine ⟨h.side, fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := mem_transA hx
  obtain ⟨i, rfl⟩ := mem_idx hc
  simp only
  rw [h.sourceSide i, h.targetSide i]
  decide

theorem isTranslation_transA {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (g : Instance q)
    (h : Integration.TranslationTarget.IsTranslationInstance e g) : (ClosureUGT.transA e g).IsTranslation := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_transA hx
  obtain ⟨shift, hs⟩ := h c hc
  refine ⟨shift, fun v => ?_⟩
  simp only [Equiv.trans_apply, ClosureUGT.tablePerm, Equiv.coe_fn_mk]
  have := hs (e.symm v)
  simp only [Equiv.apply_symm_apply] at this
  exact this

/-! ## The readings -/

/-- **Reader A's "the result resolves the Unique Games Conjecture"**, from the frozen `theorem11`, reader A's input
bridge and a converter. -/
theorem closure_A_ugc_conj (h11 : UGB.Thm11) (inA : InA) (conv : ∀ q, ConvAConj q) :
    type_of% @ReaderA.reading_ugc_conjecture := by
  intro ε δ hε hδ
  obtain ⟨R⟩ := h11 (min ε (1 / 4)) (min δ (1 / 4)) (lt_min hε (by norm_num))
    (min_lt_of_right_lt (by norm_num)) (lt_min hδ (by norm_num)) (min_lt_of_right_lt (by norm_num))
  obtain ⟨alphabet, h2, dim, hdim, coords, construct, sb, tr, comp, fin, compl, sound⟩ := R
  obtain ⟨q, rfl⟩ : ∃ q, alphabet = q + 1 := ⟨alphabet - 1, by omega⟩
  let h3 : Turing.TM2ComputableInPolyTime (gameBits (q := q + 1)) (ReaderA.encUGFin (q + 1))
      (fun g => toConjA g) :=
    TM2Transducer.ofWord (conv q).comp (conv q).spec
  let h23 := TM2Compose.Poly'.compPoly comp h3
  refine ⟨q, fun φ => toConjA (construct (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ))),
    ⟨TM2Compose.Poly'.compPoly inA.comp h23,
      UGamesBridgeCL.compPoly_finite inA.comp h23 inA.fin
        (UGamesBridgeCL.compPoly_finite comp h3 fin (conv q).fin)⟩, fun φ => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · obtain ⟨L, hL⟩ := compl _ ((ug_language_A φ).2 hs)
    exact le_valA_conj _ L ((sub_le_sub_left (min_le_left _ _) _).trans hL)
  · exact valA_le_conj _ fun L =>
      (sound _ (fun h => hs ((ug_language_A φ).1 h)) L).trans (min_le_left _ _)

/-- **Reader A's thm:ugc**, from the frozen `theorem11`, reader A's input bridge and a converter. -/
theorem closure_A_ugc (h11 : UGB.Thm11) (inA : InA)
    (conv : ∀ q s (e : Fin q ≃ ReaderA.F2Vec s), ConvA q s e) :
    type_of% @ReaderA.reading_ugc := by
  intro ε δ hε hε2 hδ hδ2
  obtain ⟨R⟩ := h11 ε δ hε hε2 hδ hδ2
  obtain ⟨q, h2, s, hs1, e, construct, sb, tr, comp, fin, compl, sound⟩ := R
  let Sub := {g : Instance q // Integration.TranslationTarget.IsTranslationInstance e g}
  let comp' : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun g : Sub => gameBits g.1)
      (fun x => (⟨construct x, tr x⟩ : Sub)) :=
    { toTM2ComputableAux := comp.toTM2ComputableAux
      time := comp.time
      outputsFun := comp.outputsFun }
  let h3 : Turing.TM2ComputableInPolyTime (fun g : Sub => gameBits g.1) (ReaderA.encUGF2 s)
      (fun g : Sub => ClosureUGT.transA e g.1) :=
    TM2Transducer.ofWord (conv q s e).comp (fun g => (conv q s e).spec g.1 g.2)
  let h23 := TM2Compose.Poly'.compPoly comp' h3
  let c := TM2Compose.Poly'.compPoly inA.comp h23
  have hc : ∀ k, Finite (c.tm.Γ k) := UGamesBridgeCL.compPoly_finite inA.comp h23 inA.fin
      (UGamesBridgeCL.compPoly_finite comp' h3 fin (conv q s e).fin)
  refine ⟨s, hs1, _, ⟨c, hc⟩, fun φ => ⟨fun hs => ?_, fun hs => ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨L, hL⟩ := compl _ ((ug_language_A φ).2 hs)
    exact le_valA_vec e _ L hL
  · exact valA_le_vec e _ fun L => sound _ (fun h => hs ((ug_language_A φ).1 h)) L
  · exact isSimple_transA e _ (sb _)
  · exact isBipartite_transA e _ (sb _)
  · exact isTranslation_transA e _ (tr _)

end UGA

#print axioms UGA.ug_language_A
#print axioms UGA.isSimple_transA
#print axioms UGA.isTranslation_transA
#print axioms UGA.closure_A_ugc_conj
#print axioms UGA.closure_A_ugc
