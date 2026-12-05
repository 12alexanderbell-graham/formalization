import Closure.UGCIface
import Closure.UGBGlue
import Closure.TM2Compose
import Closure.TM2Transducer
import Closure.UGamesBridgeCL

/-!
# O155 reader C's `reading_ugc` and `reading_ugc_conjecture` from the frozen `theorem11` (run 2026-12-05T0028Z)

Reader C's map is `φ ↦ toVecC e (construct (encFormula (toFrozenC φ)))`, computed by the input bridge `inC`, the
frozen machine and an output converter. `toFrozenC φ` is satisfiable exactly when `φ` is (`toFrozenC_sat`); reader
C's value of the converted game is the frozen ratio of the labeling `e.symm ∘ a` (`valueC_vec`), so completeness and
soundness carry over. Reader C's `SimpleBip` (key: the (false-side, true-side) pair) and `AllTrans` of `toVecC e g`
follow from the frozen `SimpleBipartite` and `IsTranslationInstance`; nonemptiness from the frozen `nonempty`.
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.Foundations.Complexity
open OAI.UniqueGamesTheorem.Explicit.MachineOutputContract

namespace UGC

/-! ## Input -/

section Input
open OAI.UniqueGamesTheorem.BinaryFormula

theorem litC_eval (a : ℕ → Bool) (l : ReaderC.PLit) : (litC l).eval a = true ↔ ReaderC.litTrue a l := by
  rcases l with ⟨v, n⟩
  cases n <;> cases h : a v <;> simp [Literal.eval, litC, ReaderC.litTrue, h]

theorem toFrozenC_sat (φ : ReaderC.CNF3) : (toFrozenC φ).Satisfiable ↔ ReaderC.Satisfiable3 φ := by
  simp only [Formula.Satisfiable, toFrozenC, List.mem_map, ReaderC.Satisfiable3, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, clC, ReaderC.clauseTrue, ← litC_eval, Bool.or_eq_true, or_assoc]

/-- **Reader C's formulas, translated, are exactly the frozen Unique Games 3SAT's YES words of satisfiable
formulas.** -/
theorem ug_language_C (φ : ReaderC.CNF3) :
    BinaryLanguage.language (ClosureUGT.encFormula (toFrozenC φ)) ↔ ReaderC.Satisfiable3 φ := by
  rw [ClosureUGT.language_encFormula, toFrozenC_sat]

end Input

/-! ## Values -/

theorem valueC_vec {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (g : Instance q)
    (a : Fin g.vertices → (Fin s → ZMod 2)) :
    (toVecC e g).ugValueAt a = UGB.ratio g (fun x => e.symm (a x)) := by
  unfold ReaderC.UGInst.ugValueAt UGB.ratio
  rw [UGB.countSatisfied_eq]
  congr 2
  · simp only [toVecC, List.countP_map]
    congr 1
    funext c
    simp only [Function.comp_apply, Constraint.satisfied, ClosureUGT.tablePerm, Equiv.trans_apply,
      Equiv.coe_fn_mk]
    exact decide_eq_decide.2 ⟨fun h => by rw [h]; simp, fun h => by rw [h]; simp⟩
  · simp [toVecC]

theorem le_valC_vec {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (g : Instance q) (L : Fin g.vertices → Fin q)
    {x : ℝ} (h : x ≤ UGB.ratio g L) : x ≤ (toVecC e g).val := by
  have hv := valueC_vec e g (fun v => e (L v))
  simp only [Equiv.symm_apply_apply] at hv
  exact h.trans (hv ▸ le_ciSup (Finite.bddAbove_range _) (fun v => e (L v)))

theorem valC_le_vec {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (g : Instance q) {x : ℝ}
    (h : ∀ L, UGB.ratio g L ≤ x) : (toVecC e g).val ≤ x :=
  ciSup_le fun a => (valueC_vec e g a) ▸ h _

/-! ## Shape -/

theorem mem_toVecC {q s : ℕ} {e : Fin q ≃ (Fin s → ZMod 2)} {g : Instance q} {x}
    (hx : x ∈ (toVecC e g).cons) :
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

theorem cons_ne_toVecC {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (g : Instance q) : (toVecC e g).cons ≠ [] := by
  simpa [toVecC] using g.nonempty

theorem simpleBip_toVecC {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (g : Instance q) (h : SimpleBipartite g) :
    (toVecC e g).SimpleBip := by
  refine ⟨h.side, fun x hx => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_toVecC hx
    obtain ⟨i, rfl⟩ := mem_idx hc
    simp only
    rw [h.sourceSide i, h.targetSide i]
    decide
  · simp only [toVecC, List.map_map]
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
    simp only [Function.comp_apply, h.sourceSide i, h.sourceSide j] at hxy
    have hij : i = j := h.endpoints_injective (by simpa using hxy)
    rw [hij]

theorem allTrans_toVecC {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (g : Instance q)
    (h : Integration.TranslationTarget.IsTranslationInstance e g) : (toVecC e g).AllTrans := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_toVecC hx
  obtain ⟨shift, hs⟩ := h c hc
  refine ⟨shift, fun v => ?_⟩
  simp only [Equiv.trans_apply, ClosureUGT.tablePerm, Equiv.coe_fn_mk]
  have := hs (e.symm v)
  simp only [Equiv.apply_symm_apply] at this
  exact this

/-! ## The readings -/

/-- The machine and the map shared by both readings. -/
theorem core (h11 : UGB.Thm11) (inC : InC) (conv : ∀ q s (e : Fin q ≃ (Fin s → ZMod 2)), ConvC q s e)
    (ε δ : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ f : ReaderC.CNF3 → ReaderC.UGInst (Fin s → ZMod 2),
      ReaderC.PolyTimeFinite ReaderC.encCNF3 (ReaderC.encUG s) f ∧
      ∀ φ, (f φ).cons ≠ [] ∧ (f φ).SimpleBip ∧ (f φ).AllTrans ∧
        (ReaderC.Satisfiable3 φ → 1 - ε ≤ (f φ).val) ∧
        (¬ ReaderC.Satisfiable3 φ → (f φ).val ≤ δ) := by
  obtain ⟨R⟩ := h11 ε δ hε hε2 hδ hδ2
  obtain ⟨q, h2, s, hs1, e, construct, sb, tr, comp, fin, compl, sound⟩ := R
  let Sub := {g : Instance q // Integration.TranslationTarget.IsTranslationInstance e g}
  let comp' : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun g : Sub => gameBits g.1)
      (fun x => (⟨construct x, tr x⟩ : Sub)) :=
    { toTM2ComputableAux := comp.toTM2ComputableAux
      time := comp.time
      outputsFun := comp.outputsFun }
  let h3 : Turing.TM2ComputableInPolyTime (fun g : Sub => gameBits g.1) (ReaderC.encUG s)
      (fun g : Sub => toVecC e g.1) :=
    TM2Transducer.ofWord (conv q s e).comp (fun g => (conv q s e).spec g.1 g.2)
  let h23 := TM2Compose.Poly'.compPoly comp' h3
  let c := TM2Compose.Poly'.compPoly inC.comp h23
  have hc : ∀ k, Finite (c.tm.Γ k) := UGamesBridgeCL.compPoly_finite inC.comp h23 inC.fin
      (UGamesBridgeCL.compPoly_finite comp' h3 fin (conv q s e).fin)
  refine ⟨s, hs1, _, ⟨c, hc⟩, fun φ => ⟨cons_ne_toVecC e _, simpleBip_toVecC e _ (sb _),
    allTrans_toVecC e _ (tr _), fun hs => ?_, fun hs => ?_⟩⟩
  · obtain ⟨L, hL⟩ := compl _ ((ug_language_C φ).2 hs)
    exact le_valC_vec e _ L hL
  · exact valC_le_vec e _ fun L => sound _ (fun h => hs ((ug_language_C φ).1 h)) L

/-- **Reader C's thm:ugc**, from the frozen `theorem11`, reader C's input bridge and a converter. -/
theorem closure_C_ugc (h11 : UGB.Thm11) (inC : InC)
    (conv : ∀ q s (e : Fin q ≃ (Fin s → ZMod 2)), ConvC q s e) :
    type_of% @ReaderC.reading_ugc :=
  fun ε δ hε hε2 hδ hδ2 => core h11 inC conv ε δ hε hε2 hδ hδ2

/-- **Reader C's "the result resolves the Unique Games Conjecture"** (no shape), from the same. -/
theorem closure_C_ugc_conj (h11 : UGB.Thm11) (inC : InC)
    (conv : ∀ q s (e : Fin q ≃ (Fin s → ZMod 2)), ConvC q s e) :
    type_of% @ReaderC.reading_ugc_conjecture := by
  intro ε δ hε hε2 hδ hδ2
  obtain ⟨s, hs, f, hf, h⟩ := core h11 inC conv ε δ hε hε2 hδ hδ2
  exact ⟨s, hs, f, hf, fun φ => ⟨(h φ).2.2.2.1, (h φ).2.2.2.2⟩⟩

end UGC

#print axioms UGC.ug_language_C
#print axioms UGC.simpleBip_toVecC
#print axioms UGC.allTrans_toVecC
#print axioms UGC.closure_C_ugc
#print axioms UGC.closure_C_ugc_conj
