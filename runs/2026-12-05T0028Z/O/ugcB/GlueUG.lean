import Closure.UGBIface
import Closure.InBFrozen
import Closure.TM2Compose
import Closure.TM2Transducer
import Closure.UGamesBridgeCL

/-!
# O155 reader B's `reading_ugc` and `reading_ugc_conjecture` from the frozen `theorem11` (run 2026-12-05T0028Z)

`f = conv.F ∘ (gameBits ∘ R.construct) ∘ InB.T`. On reader B's word `encCNF3 φ`, `InB.T` writes OpenAI's formula
word `fbits φ`, a YES word of the frozen Unique Games 3SAT exactly when `φ` is satisfiable (`ug_language_fbits`).
Reader B's value of the converted game is the frozen ratio of the corresponding labeling (`value_conj`,
`value_vec`: labelings `a ↦ a`, resp. `a ↦ e.symm ∘ a`), so completeness and soundness carry over
(`le_val_conj`, `val_le_conj`, `le_val_vec`, `val_le_vec`). Reader B's `SimpleBipartite` and `Translations` of
`toVecG e g` follow from the frozen ones (`simpleBipartite_vec`, `translations_vec`); reader B's simplicity is
distinctness of ordered pairs (curried `Sym2.mk`), weaker than the frozen injectivity.
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.Foundations.Complexity
open OAI.UniqueGamesTheorem.Explicit.MachineOutputContract

namespace UGB

/-! ## Input: reader B's formula words are the frozen 3SAT words -/

section Input
open OAI.UniqueGamesTheorem.BinaryFormula

def litUG (l : ReaderB.Lit) : Literal := ⟨l.1, l.2⟩

def clUG (c : ReaderB.Clause3) : Clause := #v[litUG c.1, litUG c.2.1, litUG c.2.2]

def toUGT (φ : ReaderB.CNF3) : Formula := ⟨φ.map clUG⟩

theorem frm_eq_frame (l : List Bool) : InB.frm l = ClosureUGT.frame l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [InB.frm, ClosureUGT.frame, ih]

theorem fbits_eq_UGT (φ : ReaderB.CNF3) : InB.fbits φ = ClosureUGT.encFormula (toUGT φ) := by
  unfold InB.fbits ClosureUGT.encFormula toUGT
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.flatMap_cons, List.map_cons, ClosureUGT.encClauses, List.cons_append,
      List.append_assoc] at ih ⊢
    rw [← ih]
    simp [ClosureUGT.encClause, ClosureUGT.encLit, clUG, litUG, InB.lit, frm_eq_frame]

theorem litUG_eval (a : ℕ → Bool) (l : ReaderB.Lit) : (litUG l).eval a = true ↔ ReaderB.litHolds a l := by
  rcases l with ⟨v, s⟩
  cases s <;> cases h : a v <;> simp [Literal.eval, litUG, ReaderB.litHolds, h]

theorem toUGT_sat (φ : ReaderB.CNF3) : (toUGT φ).Satisfiable ↔ ReaderB.Sat φ := by
  simp only [Formula.Satisfiable, toUGT, List.mem_map, ReaderB.Sat, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, clUG, ReaderB.clause3Holds, ← litUG_eval, Bool.or_eq_true, or_assoc]

/-- **Reader B's formula words, translated, are exactly the frozen Unique Games 3SAT's YES words of satisfiable
formulas.** -/
theorem ug_language_fbits (φ : ReaderB.CNF3) :
    BinaryLanguage.language (InB.fbits φ) ↔ ReaderB.Sat φ := by
  rw [fbits_eq_UGT, ClosureUGT.language_encFormula, toUGT_sat]

end Input

/-! ## Values -/

theorem countSatisfied_eq {n q : ℕ} (L : Fin n → Fin q) :
    ∀ cs : List (Constraint n q), countSatisfied L cs = cs.countP fun c => c.satisfied L
  | [] => rfl
  | c :: cs => by
    rw [countSatisfied, List.countP_cons, countSatisfied_eq L cs, Nat.add_comm]

/-- Frozen ratio of a labeling. -/
noncomputable def ratio {q : ℕ} (g : Instance q) (L : Fin g.vertices → Fin q) : ℝ :=
  (countSatisfied L g.constraints : ℝ) / g.constraints.length

theorem value_conj {q : ℕ} (g : Instance (q + 1)) (L : Fin g.vertices → Fin (q + 1)) :
    (toConj g).value L = ratio g L := by
  unfold ReaderB.UGInstance.value ratio
  rw [countSatisfied_eq]
  congr 2
  · simp only [toConj, List.countP_map]
    congr 1
    funext c
    simp only [Function.comp_apply, Constraint.satisfied, ClosureUGT.tablePerm, Equiv.coe_fn_mk]
    exact decide_eq_decide.2 eq_comm
  · simp [toConj]

theorem le_val_conj {q : ℕ} (g : Instance (q + 1)) (L : Fin g.vertices → Fin (q + 1)) {x : ℝ}
    (h : x ≤ ratio g L) : x ≤ (toConj g).val :=
  h.trans ((value_conj g L).symm ▸ le_ciSup (Finite.bddAbove_range _) L)

theorem val_le_conj {q : ℕ} (g : Instance (q + 1)) {x : ℝ} (h : ∀ L, ratio g L ≤ x) :
    (toConj g).val ≤ x :=
  ciSup_le fun a => (value_conj g a) ▸ h a

theorem value_vec {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (g : Instance q) (a : Fin g.vertices → ReaderB.Vec s) :
    (toVecG e g).value a = ratio g (fun x => e.symm (a x)) := by
  unfold ReaderB.UGInstance.value ratio
  rw [countSatisfied_eq]
  congr 2
  · simp only [toVecG, List.countP_map]
    congr 1
    funext c
    simp only [Function.comp_apply, Constraint.satisfied, ClosureUGT.tablePerm, Equiv.trans_apply,
      Equiv.coe_fn_mk]
    exact decide_eq_decide.2 ⟨fun h => by rw [h]; simp, fun h => by rw [h]; simp⟩
  · simp [toVecG]

theorem le_val_vec {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (g : Instance q) (L : Fin g.vertices → Fin q) {x : ℝ}
    (h : x ≤ ratio g L) : x ≤ (toVecG e g).val := by
  have hv := value_vec e g (fun v => e (L v))
  simp only [Equiv.symm_apply_apply] at hv
  exact h.trans (hv ▸ le_ciSup (Finite.bddAbove_range _) (fun v => e (L v)))

theorem val_le_vec {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (g : Instance q) {x : ℝ} (h : ∀ L, ratio g L ≤ x) :
    (toVecG e g).val ≤ x :=
  ciSup_le fun a => (value_vec e g a) ▸ h _

/-! ## Shape -/

theorem sym2_inj {α : Type} {p p' : α × α} (h : (Sym2.mk p : α × α → Sym2 (α × α)) = Sym2.mk p') : p = p' := by
  have := congrFun h p
  simp at this
  aesop

theorem simpleBipartite_vec {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (g : Instance q) (h : SimpleBipartite g) :
    (toVecG e g).SimpleBipartite := by
  have hmem : ∀ c ∈ g.constraints, ∃ i : Fin g.constraints.length, g.constraints[i] = c := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨i, hi⟩, rfl⟩
  refine ⟨⟨h.side, ?_⟩, ?_⟩
  · intro x hx
    have hx' : x ∈ g.constraints.map (fun c =>
        (c.source, c.target, (e.symm.trans (ClosureUGT.tablePerm c.permutation)).trans e)) := hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨i, rfl⟩ := hmem c hc
    simp only
    rw [h.sourceSide i, h.targetSide i]
    decide
  · simp only [toVecG, List.map_map]
    have hnd : g.constraints.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i j hij
      apply h.endpoints_injective
      simp only [List.get_eq_getElem] at hij
      simp [hij]
    refine hnd.map_on ?_
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := hmem x hx
    obtain ⟨j, rfl⟩ := hmem y hy
    have := sym2_inj hxy
    rw [h.endpoints_injective this]

theorem translations_vec {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (g : Instance q)
    (h : Integration.TranslationTarget.IsTranslationInstance e g) : ReaderB.Translations (toVecG e g) := by
  intro x hx
  have hx' : x ∈ g.constraints.map (fun c =>
      (c.source, c.target, (e.symm.trans (ClosureUGT.tablePerm c.permutation)).trans e)) := hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx'
  obtain ⟨shift, hs⟩ := h c hc
  refine ⟨shift, Equiv.ext fun v => ?_⟩
  simp only [Equiv.trans_apply, ClosureUGT.tablePerm, Equiv.coe_fn_mk, Equiv.coe_addRight]
  have := hs (e.symm v)
  simp only [Equiv.apply_symm_apply] at this
  exact this

/-! ## The readings -/

/-- The frozen `theorem11`, as a hypothesis. -/
def Thm11 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 → Nonempty (BinaryGapReduction ε δ)

/-- **Reader B's "the result resolves the Unique Games Conjecture"**, from the frozen `theorem11`, the input
bridge and a converter. -/
theorem closure_B_ugc_conj (h11 : Thm11) (conv : ∀ q, ConvConj q) :
    type_of% @ReaderB.reading_ugc_conjecture := by
  intro ε δ hε hδ
  obtain ⟨R⟩ := h11 (min ε (1 / 4)) (min δ (1 / 4)) (lt_min hε (by norm_num))
    (min_lt_of_right_lt (by norm_num)) (lt_min hδ (by norm_num)) (min_lt_of_right_lt (by norm_num))
  obtain ⟨alphabet, h2, dim, hdim, coords, construct, sb, tr, comp, fin, compl, sound⟩ := R
  obtain ⟨q, rfl⟩ : ∃ q, alphabet = q + 1 := ⟨alphabet - 1, by omega⟩
  let h3 : Turing.TM2ComputableInPolyTime (gameBits (q := q + 1)) (id : List Bool → List Bool)
      (fun g => ReaderB.encUGWith (List.finRange (q + 1)) (fun x => ReaderB.encNat x.val) (toConj g)) :=
    TM2Transducer.ofWord (conv q).comp (conv q).spec
  let h23 := TM2Compose.Poly'.compPoly comp h3
  refine ⟨q, fun w => ReaderB.encUGWith (List.finRange (q + 1)) (fun x => ReaderB.encNat x.val)
      (toConj (construct (InB.T w))), ⟨TM2Compose.Poly'.compPoly InB.computable h23,
    UGamesBridgeCL.compPoly_finite InB.computable h23 InB.computable_finite
      (UGamesBridgeCL.compPoly_finite comp h3 fin (conv q).fin)⟩, fun φ => ?_⟩
  refine ⟨toConj (construct (InB.fbits φ)), ?_, fun hs => ?_, fun hs => ?_⟩
  · simp only [InB.T_spec]
  · obtain ⟨L, hL⟩ := compl _ ((ug_language_fbits φ).2 hs)
    refine le_val_conj _ L ((sub_le_sub_left (min_le_left _ _) _).trans hL)
  · refine val_le_conj _ fun L => (sound _ (fun h => hs ((ug_language_fbits φ).1 h)) L).trans (min_le_left _ _)

/-- **Reader B's thm:ugc**, from the frozen `theorem11`, the input bridge and a converter. -/
theorem closure_B_ugc (h11 : Thm11) (conv : ∀ q s (e : Fin q ≃ ReaderB.Vec s), ConvUG q s e) :
    type_of% @ReaderB.reading_ugc := by
  intro ε δ hε hε2 hδ hδ2
  obtain ⟨R⟩ := h11 ε δ hε hε2 hδ hδ2
  obtain ⟨q, h2, s, hs1, e, construct, sb, tr, comp, fin, compl, sound⟩ := R
  let Sub := {g : Instance q // Integration.TranslationTarget.IsTranslationInstance e g}
  let comp' : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun g : Sub => gameBits g.1)
      (fun x => (⟨construct x, tr x⟩ : Sub)) :=
    { toTM2ComputableAux := comp.toTM2ComputableAux
      time := comp.time
      outputsFun := comp.outputsFun }
  let h3 : Turing.TM2ComputableInPolyTime (fun g : Sub => gameBits g.1) (id : List Bool → List Bool)
      (fun g : Sub => ReaderB.encUGVec s (toVecG e g.1)) :=
    TM2Transducer.ofWord (conv q s e).comp (fun g => (conv q s e).spec g.1 g.2)
  let h23 := TM2Compose.Poly'.compPoly comp' h3
  let c := TM2Compose.Poly'.compPoly InB.computable h23
  have hc : ∀ k, Finite (c.tm.Γ k) := UGamesBridgeCL.compPoly_finite InB.computable h23 InB.computable_finite
      (UGamesBridgeCL.compPoly_finite comp' h3 fin (conv q s e).fin)
  refine ⟨s, hs1, _, ⟨c, hc⟩, fun φ => ?_⟩
  refine ⟨toVecG e (construct (InB.fbits φ)), simpleBipartite_vec e _ (sb _), translations_vec e _ (tr _),
    ?_, fun hs => ?_, fun hs => ?_⟩
  · simp only [Function.comp_apply, InB.T_spec]
  · obtain ⟨L, hL⟩ := compl _ ((ug_language_fbits φ).2 hs)
    exact le_val_vec e _ L hL
  · exact val_le_vec e _ fun L => sound _ (fun h => hs ((ug_language_fbits φ).1 h)) L

end UGB

#print axioms UGB.ug_language_fbits
#print axioms UGB.simpleBipartite_vec
#print axioms UGB.translations_vec
#print axioms UGB.closure_B_ugc_conj
#print axioms UGB.closure_B_ugc
