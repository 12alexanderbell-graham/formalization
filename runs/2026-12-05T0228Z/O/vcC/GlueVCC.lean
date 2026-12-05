import Closure.VCCMachine
import Closure.VCAConv
import Closure.VCAGlue

/-!
# O155 reader C's `reading_vc_gap` from the frozen gap reduction, reader C's input bridge and a converter
(run 2026-12-05T0228Z)

`f = toSC ∘ R.construct ∘ (encFormula ∘ toFrozenC)`, computed by `inC ; R.computation ; conv`, where the converter
is `ubC 0 ∘ gS ∘ F_A`: run 2026-12-05T0028Z's `VCA.convVCA` (frozen `ExplicitGraph.bits` to reader A's `encSGraph`),
this run's `VCC.comp` (reader A's graph word to a pair stream) and reader C's counting machine `UGC.ubCComp`.
Reader C's input bridge writes the Unique Games challenge's formula word; it is bit for bit the Vertex Cover
challenge's word of the same formula (`encFormula_eq_VCC`), a YES word of the frozen `ThreeSAT` exactly when reader
C's formula is satisfiable (`vc_threeSAT_C`); `τ (toSC G) = G.coverNumber` (`tau_toSC`).
-/

open OAI UGB

namespace VCC

/-- The frozen explicit graph as reader C's graph (same vertices, same edge list). -/
def toSC (G : VertexCover.ExplicitGraph) : ReaderC.VGraph where
  n := G.n
  edges := G.edges.map fun e => (e.1.val, e.2.val)

theorem toSC_WF (G : VertexCover.ExplicitGraph) : (toSC G).WF :=
  ⟨fun e he => (VCA.toSA G).valid e he, (VCA.toSA G).simple⟩

/-! ## The converter -/

theorem ubC_gS (G : ReaderA.SGraph) :
    UGC.ubC 0 (gS G) = ReaderC.encNum G.n ++ ReaderC.encNum G.edges.length ++
      G.edges.flatMap (fun e => ReaderC.encNum e.1 ++ ReaderC.encNum e.2) := by
  have hE : ∀ E : List (ℕ × ℕ), UGC.ubC 0 (E.flatMap (fun e => lits (tr e.1.bits ++ tr e.2.bits))) =
      E.flatMap (fun e => ReaderC.encNum e.1 ++ ReaderC.encNum e.2) := by
    intro E; induction E with
    | nil => simp [UGC.ubC_nil]
    | cons e E ih => simp [List.flatMap_cons, UGC.ubC_lits, ih, encNum_eq]
  simp only [gS, List.append_assoc, UGC.ubC_lits, UGC.ubC_tk, hE, encNum_eq]

theorem conv_spec (G : VertexCover.ExplicitGraph) :
    UGC.ubC 0 (gS (VCA.toSA G)) = ReaderC.encVGraph (toSC G) := by
  rw [ubC_gS]
  simp [ReaderC.encVGraph, toSC, VCA.toSA, List.flatMap_map]

/-- Re-type the output encoding of a machine whose output encoding is the identity. -/
noncomputable def retypeOut {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {g : α → List Bool} (h : Turing.TM2ComputableInPolyTime ea (id : List Bool → List Bool) g)
    (hg : ∀ a, g a = eb (f a)) : Turing.TM2ComputableInPolyTime ea eb f where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun a := by
    have := h.outputsFun a
    simp only [id] at this
    rw [hg] at this
    exact this

/-- **The converter**: frozen `ExplicitGraph.bits` to reader C's `encVGraph` of the same graph. -/
noncomputable def convC : Turing.TM2ComputableInPolyTime VertexCover.ExplicitGraph.bits ReaderC.encVGraph toSC :=
  retypeOut (TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly
    (TM2Transducer.ofWord VCA.convVCA.comp VCA.convVCA.spec) comp) UGC.ubCComp) (fun G => conv_spec G)

theorem convC_fin : ∀ k, Finite (convC.tm.Γ k) :=
  UGamesBridgeCL.compPoly_finite _ _
    (UGamesBridgeCL.compPoly_finite _ _ VCA.convVCA.fin comp_fin) UGC.ubCComp_fin

/-! ## Input -/

section Input
open OAI.UniqueGames.BinaryFormula

def litVCC (l : ReaderC.PLit) : Literal := ⟨l.var, !l.neg⟩

def clVCC (c : ReaderC.Clause3) : Clause := #v[litVCC c.l1, litVCC c.l2, litVCC c.l3]

def toVCC (φ : ReaderC.CNF3) : Formula := ⟨φ.map clVCC⟩

/-- **Reader C's translated word is the Vertex Cover challenge's word of the same formula.** -/
theorem encFormula_eq_VCC (φ : ReaderC.CNF3) :
    ClosureUGT.encFormula (UGC.toFrozenC φ) = ClosureVertexCover.encodeFormula (toVCC φ) := by
  unfold ClosureUGT.encFormula ClosureVertexCover.encodeFormula UGC.toFrozenC toVCC
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.map_cons, ClosureUGT.encClauses, ClosureVertexCover.clausesBits] at ih ⊢
    rw [ih]
    simp [ClosureUGT.encClause, ClosureUGT.encLit, ClosureVertexCover.clauseBits,
      ClosureVertexCover.literalBits, clVCC, litVCC, UGC.clC, UGC.litC,
      OAI.UniqueGames.BinaryEncoding.nameBits, VCA.frame_eq]

theorem litVCC_eval (a : ℕ → Bool) (l : ReaderC.PLit) : (litVCC l).eval a = true ↔ ReaderC.litTrue a l := by
  rcases l with ⟨v, n⟩
  cases n <;> cases h : a v <;> simp [Literal.eval, ReaderC.litTrue, litVCC, h]

theorem toVCC_sat (φ : ReaderC.CNF3) : (toVCC φ).Satisfiable ↔ ReaderC.Satisfiable3 φ := by
  simp only [Formula.Satisfiable, toVCC, List.mem_map, ReaderC.Satisfiable3,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, clVCC, ReaderC.clauseTrue, ← litVCC_eval, Bool.or_eq_true, or_assoc]

/-- **Reader C's formulas, translated, are exactly the frozen VC 3SAT's YES words of satisfiable formulas.** -/
theorem vc_threeSAT_C (φ : ReaderC.CNF3) :
    VertexCover.ThreeSAT (ClosureUGT.encFormula (UGC.toFrozenC φ)) ↔ ReaderC.Satisfiable3 φ := by
  rw [encFormula_eq_VCC, ClosureVertexCover.threeSAT_encode, toVCC_sat]

end Input

/-! ## The cover number -/

theorem tau_toSC (G : VertexCover.ExplicitGraph) : (toSC G).tau = G.coverNumber := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ S : Finset (Fin G.n), G.Cover S ∧ S.card = k from
      ⟨G.n, Finset.univ, by simp [VertexCover.ExplicitGraph.Cover], by simp⟩)
    unfold ReaderC.VGraph.tau
    apply Nat.sInf_le
    refine ⟨S.map Fin.valEmbedding, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact Finset.mem_range.2 i.isLt
    · intro e he
      simp only [toSC, List.mem_map] at he
      obtain ⟨d, hd, rfl⟩ := he
      rcases hS d hd with h | h
      · exact Or.inl (Finset.mem_map_of_mem _ h)
      · exact Or.inr (Finset.mem_map_of_mem _ h)
    · rw [Finset.card_map]; exact hcard
  · unfold ReaderC.VGraph.tau
    have hne : {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range (toSC G).n ∧ (toSC G).IsCover S ∧ S.card = k}.Nonempty :=
      ⟨_, Finset.range (toSC G).n, subset_rfl, fun e he => by
        simp only [toSC, List.mem_map] at he
        obtain ⟨d, -, rfl⟩ := he
        exact Or.inl (Finset.mem_range.2 d.1.isLt), rfl⟩
    obtain ⟨S, -, hcov, hcard⟩ := Nat.sInf_mem hne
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
      have := hcov (d.1.val, d.2.val) (by simp only [toSC, List.mem_map]; exact ⟨d, hd, rfl⟩)
      rcases this with h | h
      · exact Or.inl (by simp [T, h])
      · exact Or.inr (by simp [T, h])
    rw [← hcard]
    exact (Nat.find_min' _ ⟨T, hcovT, rfl⟩).trans hT

/-! ## The reading -/

/-- **Reader C's thm:gap of vertex cover**, from the frozen gap reductions, reader C's input bridge and the
converter. -/
theorem closure_C_vc_gap (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (VertexCover.GapReduction m)) (inC : UGC.InC) :
    type_of% @ReaderC.reading_vc_gap := by
  intro m hm
  obtain ⟨R⟩ := hgap m hm
  let h23 := TM2Compose.Poly'.compPoly R.computation convC
  refine ⟨_, ⟨TM2Compose.Poly'.compPoly inC.comp h23,
    UGamesBridgeCL.compPoly_finite inC.comp h23 inC.fin
      (UGamesBridgeCL.compPoly_finite R.computation convC R.finiteAlphabet convC_fin)⟩, fun φ => ?_⟩
  set G := R.construct (ClosureUGT.encFormula (UGC.toFrozenC φ)) with hG
  simp only [Function.comp_apply, ← hG]
  refine ⟨toSC_WF G, fun hs => ?_, fun hs => ?_⟩
  · have h := R.completeness _ ((vc_threeSAT_C φ).2 hs)
    rw [← hG, ← tau_toSC] at h
    exact h
  · have h := R.soundness _ (fun h => hs ((vc_threeSAT_C φ).1 h))
    rw [← hG, ← tau_toSC] at h
    exact h

end VCC

#print axioms VCC.convC
#print axioms VCC.vc_threeSAT_C
#print axioms VCC.tau_toSC
#print axioms VCC.closure_C_vc_gap
