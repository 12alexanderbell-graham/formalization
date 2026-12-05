import Closure.VCAIface
import Closure.UGAGlue
import Closure.InBFrozen
import Closure.TM2Compose
import Closure.TM2Transducer
import Closure.UGamesBridgeCL

/-!
# O155 reader A's `reading_vc_gap` from the frozen gap reduction, reader A's input bridge and a converter
(run 2026-12-05T0028Z)

`f = toSA ∘ R.construct ∘ (encFormula ∘ toFrozenA)`, computed by `inA ; R.computation ; conv`. Reader A's input
bridge writes the Unique Games challenge's formula word; it is bit for bit the Vertex Cover challenge's word of the
same formula (`encFormula_eq_VC`), a YES word of the frozen `ThreeSAT` exactly when reader A's formula is satisfiable
(`vc_threeSAT_A`); `τ (toSA G) = G.coverNumber` (`tau_toSA`).
-/

open OAI

namespace VCA

section Input
open OAI.UniqueGames.BinaryFormula

/-- Reader A's literal as a Vertex Cover challenge literal (`positive = !neg`). -/
def litVCA (l : ReaderA.Lit) : Literal := ⟨l.var, !l.neg⟩

def clVCA (c : ReaderA.Clause3) : Clause := #v[litVCA c.1, litVCA c.2.1, litVCA c.2.2]

/-- Reader A's formula as a Vertex Cover challenge formula. -/
def toVCA (φ : ReaderA.Formula3) : Formula := ⟨φ.map clVCA⟩

theorem frame_eq (l : List Bool) :
    ClosureUGT.frame l = OAI.UniqueGames.BinaryEncoding.frame l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ClosureUGT.frame, OAI.UniqueGames.BinaryEncoding.frame, ih]

/-- **Reader A's translated word is the Vertex Cover challenge's word of the same formula.** -/
theorem encFormula_eq_VC (φ : ReaderA.Formula3) :
    ClosureUGT.encFormula (ClosureUGT.toFrozenA φ) = ClosureVertexCover.encodeFormula (toVCA φ) := by
  unfold ClosureUGT.encFormula ClosureVertexCover.encodeFormula ClosureUGT.toFrozenA toVCA
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.map_cons, ClosureUGT.encClauses, ClosureVertexCover.clausesBits] at ih ⊢
    rw [ih]
    simp [ClosureUGT.encClause, ClosureUGT.encLit, ClosureVertexCover.clauseBits,
      ClosureVertexCover.literalBits, clVCA, litVCA, OAI.UniqueGames.BinaryEncoding.nameBits, frame_eq]

theorem litVCA_eval (a : ℕ → Bool) (l : ReaderA.Lit) : (litVCA l).eval a = l.eval a := by
  rcases l with ⟨v, n⟩
  cases n <;> simp [Literal.eval, ReaderA.Lit.eval, litVCA]

theorem toVCA_sat (φ : ReaderA.Formula3) : (toVCA φ).Satisfiable ↔ ReaderA.Satisfiable3 φ := by
  simp only [Formula.Satisfiable, toVCA, List.mem_map, ReaderA.Satisfiable3,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, clVCA, ReaderA.clause3Sat, ← litVCA_eval, Bool.or_eq_true, or_assoc]

/-- **Reader A's formulas, translated, are exactly the frozen VC 3SAT's YES words of satisfiable formulas.** -/
theorem vc_threeSAT_A (φ : ReaderA.Formula3) :
    VertexCover.ThreeSAT (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ)) ↔ ReaderA.Satisfiable3 φ := by
  rw [encFormula_eq_VC, ClosureVertexCover.threeSAT_encode, toVCA_sat]

end Input

/-! ## The cover number -/

theorem tau_toSA (G : VertexCover.ExplicitGraph) : (toSA G).tau = G.coverNumber := by
  classical
  apply le_antisymm
  · -- a frozen minimum cover, as a set of naturals
    obtain ⟨S, hS, hcard⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ S : Finset (Fin G.n), G.Cover S ∧ S.card = k from
      ⟨G.n, Finset.univ, by simp [VertexCover.ExplicitGraph.Cover], by simp⟩)
    unfold ReaderA.SGraph.tau
    refine Nat.find_min' _ ⟨S.map Fin.valEmbedding, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact Finset.mem_range.2 i.isLt
    · rw [Finset.card_map]
      exact hcard.le
    · intro e he
      simp only [toSA, List.mem_map] at he
      obtain ⟨d, hd, rfl⟩ := he
      rcases hS d hd with h | h
      · exact Or.inl (Finset.mem_map_of_mem _ h)
      · exact Or.inr (Finset.mem_map_of_mem _ h)
  · -- a minimum cover of reader A, as a set of vertices
    unfold ReaderA.SGraph.tau
    obtain ⟨S, -, hcard, hcov⟩ := Nat.find_spec (⟨(toSA G).n, Finset.range (toSA G).n, subset_rfl, by simp,
      fun e he => Or.inl (Finset.mem_range.2 ((toSA G).valid e he).1)⟩ :
        ∃ k, ∃ S : Finset ℕ, S ⊆ Finset.range (toSA G).n ∧ S.card ≤ k ∧ (toSA G).IsCover S)
    let T : Finset (Fin G.n) := Finset.univ.filter fun i => i.val ∈ S
    have hT : T.card ≤ S.card := by
      have : T.map Fin.valEmbedding ⊆ S := by
        intro x hx
        simp only [Finset.mem_map, Fin.valEmbedding_apply, T, Finset.mem_filter] at hx
        obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
        exact hi
      have := Finset.card_le_card this
      rwa [Finset.card_map] at this
    have hcovT : G.Cover T := by
      intro d hd
      have := hcov (d.1.val, d.2.val) (by simp only [toSA, List.mem_map]; exact ⟨d, hd, rfl⟩)
      rcases this with h | h
      · exact Or.inl (by simp [T, h])
      · exact Or.inr (by simp [T, h])
    exact (Nat.find_min' _ ⟨T, hcovT, rfl⟩).trans (hT.trans hcard)

/-! ## The reading -/

/-- **Reader A's thm:gap of vertex cover**, from the frozen gap reductions, reader A's input bridge and a
converter. -/
theorem closure_A_vc_gap (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (VertexCover.GapReduction m)) (inA : UGA.InA)
    (conv : ConvVCA) : type_of% @ReaderA.reading_vc_gap := by
  intro m hm
  obtain ⟨R⟩ := hgap m hm
  let h3 : Turing.TM2ComputableInPolyTime VertexCover.ExplicitGraph.bits ReaderA.encSGraph toSA :=
    TM2Transducer.ofWord conv.comp conv.spec
  let h23 := TM2Compose.Poly'.compPoly R.computation h3
  refine ⟨_, ⟨TM2Compose.Poly'.compPoly inA.comp h23,
    UGamesBridgeCL.compPoly_finite inA.comp h23 inA.fin
      (UGamesBridgeCL.compPoly_finite R.computation h3 R.finiteAlphabet conv.fin)⟩, fun φ => ?_⟩
  set G := R.construct (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ)) with hG
  simp only [Function.comp_apply, ← hG]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have h := R.completeness _ ((vc_threeSAT_A φ).2 hs)
    rw [← hG, ← tau_toSA] at h
    have : (((toSA G).tau : ℚ) : ℝ) < (((1 / 2 + 1 / (m : ℚ)) * (toSA G).n : ℚ) : ℝ) := by
      push_cast; exact h
    exact_mod_cast this
  · have h := R.soundness _ (fun h => hs ((vc_threeSAT_A φ).1 h))
    rw [← hG, ← tau_toSA] at h
    have : ((((1 - 1 / (m : ℚ)) * (toSA G).n : ℚ)) : ℝ) < (((toSA G).tau : ℚ) : ℝ) := by
      push_cast; exact h
    exact_mod_cast this

end VCA

#print axioms VCA.encFormula_eq_VC
#print axioms VCA.vc_threeSAT_A
#print axioms VCA.tau_toSA
#print axioms VCA.closure_A_vc_gap
