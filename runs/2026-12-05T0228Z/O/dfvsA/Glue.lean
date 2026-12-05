import Closure.DFAMachine
import Closure.DFVSBEq
import Closure.PairCode
import Closure.TM2Transducer
import Closure.TM2Compose

/-!
# O155 reader A, DFVS: the glue of `reading_dfvs_main` (run 2026-12-05T0228Z)

For every `A ≥ 1` and every language `L` in reader A's NP: reader A's verifier, after the pair-code translator
`pairA` (OpenAI's `pairBits = 1^|x| 0 x c` to reader A's `encBoolPair = flagged x, false, c`; run 0828Z's
`PairCode` machine), is an OpenAI `NPVerifier` for `L`; OpenAI's frozen `DirectedFeedback.main` gives a
`GapReduction A L`; reader A's map is `x ↦ (toDA (construct x).graph, (construct x).k)`, computed by
`construct ; DFVSA.comp ; UGA.ubAComp` (`ubA_stream`). Reader A's DFVS of `toDA G` is OpenAI's (`dfvs_toDA`, through
run 2028Z's reader-B equality `DFVSB.dfvs_toD`: same feedback sets, closed walks vs simple cycles).
-/

open Turing OAI OAI.DirectedFeedback UGB

namespace DFVSA

theorem compPoly_fin {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) (h1 : ∀ k, Finite (hf.tm.Γ k))
    (h2 : ∀ k, Finite (hg.tm.Γ k)) : ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

noncomputable def retypeO {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} (g : α → γ) (h : TM2ComputableInPolyTime ea eb f) (e : ∀ a, ec (g a) = eb (f a)) :
    TM2ComputableInPolyTime ea ec g where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by rw [e a]; exact h.outputsFun a

/-! ## Reader A's digraph of a frozen digraph -/

theorem mem_arcsN (G : Digraph) (a b : Fin G.n) : (a.val, b.val) ∈ arcsN G ↔ (a, b) ∈ G.arcs := by
  simp only [arcsN, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    have : e = (a, b) := Prod.ext (Fin.ext h1) (Fin.ext h2)
    exact this ▸ he
  · intro h; exact ⟨(a, b), h, rfl, rfl⟩

def toDA (G : Digraph) : ReaderA.Digraph where
  n := G.n
  arcs := arcsN G
  valid a ha := by
    simp only [arcsN, List.mem_map] at ha
    obtain ⟨e, he, rfl⟩ := ha
    exact ⟨e.1.isLt, e.2.isLt, fun h => G.loopless e he (Fin.ext h)⟩
  nodup := by
    unfold arcsN
    refine List.Nodup.map (fun x y h => ?_) G.nodup
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem mem_map_val {n : ℕ} (F : Finset (Fin n)) (a : Fin n) : a.val ∈ F.map Fin.valEmbedding ↔ a ∈ F := by
  simp only [Finset.mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨b, hb, h⟩; exact (Fin.ext h) ▸ hb
  · intro h; exact ⟨a, h, rfl⟩

theorem acyc_iff (G : Digraph) (F : Finset (Fin G.n)) :
    (toDA G).AcyclicAfter (F.map Fin.valEmbedding) ↔ ReaderB.IsFVS (DFVSB.toD G) F := by
  constructor
  · intro hA v _ ht
    apply hA v.val
    have P : ∀ a b : Fin G.n, (a ∉ F ∧ b ∉ F ∧ (DFVSB.toD G).adj a b = true) →
        ((a.val, b.val) ∈ (toDA G).arcs ∧ a.val ∉ F.map Fin.valEmbedding ∧ b.val ∉ F.map Fin.valEmbedding) := by
      intro a b h
      obtain ⟨ha, hb, hab⟩ := h
      refine ⟨(mem_arcsN G a b).2 ?_, (mem_map_val F a).not.2 ha, (mem_map_val F b).not.2 hb⟩
      simpa [DFVSB.toD] using hab
    have lift : ∀ {a b : Fin G.n}, Relation.TransGen (fun a b : Fin (DFVSB.toD G).n =>
        a ∉ F ∧ b ∉ F ∧ (DFVSB.toD G).adj a b = true) a b →
        Relation.TransGen (fun u w => (u, w) ∈ (toDA G).arcs ∧ u ∉ F.map Fin.valEmbedding ∧
          w ∉ F.map Fin.valEmbedding) a.val b.val := by
      intro a b h
      induction h with
      | single h => exact .single (P _ _ h)
      | tail _ h ih => exact ih.tail (P _ _ h)
    exact lift ht
  · intro hB v ht
    have key : ∀ {x y : ℕ}, Relation.TransGen (fun u w => (u, w) ∈ (toDA G).arcs ∧
        u ∉ F.map Fin.valEmbedding ∧ w ∉ F.map Fin.valEmbedding) x y →
        ∃ (hx : x < G.n) (hy : y < G.n), Relation.TransGen (fun a b : Fin (DFVSB.toD G).n =>
          a ∉ F ∧ b ∉ F ∧ (DFVSB.toD G).adj a b = true) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y h
      induction h with
      | @single y h =>
        obtain ⟨hm, hx, hy⟩ := h
        have hv := (toDA G).valid _ hm
        refine ⟨hv.1, hv.2.1, Relation.TransGen.single ⟨?_, ?_, ?_⟩⟩
        · exact fun h' => hx ((mem_map_val F ⟨_, hv.1⟩).2 h')
        · exact fun h' => hy ((mem_map_val F ⟨_, hv.2.1⟩).2 h')
        · simpa [DFVSB.toD] using (mem_arcsN G ⟨_, hv.1⟩ ⟨_, hv.2.1⟩).1 hm
      | @tail y z _ h ih =>
        obtain ⟨hx, hy, ih⟩ := ih
        obtain ⟨hm, hy', hz⟩ := h
        have hv := (toDA G).valid _ hm
        refine ⟨hx, hv.2.1, ih.tail ⟨?_, ?_, ?_⟩⟩
        · exact fun h' => hy' ((mem_map_val F ⟨_, hy⟩).2 h')
        · exact fun h' => hz ((mem_map_val F ⟨_, hv.2.1⟩).2 h')
        · simpa [DFVSB.toD] using (mem_arcsN G ⟨_, hy⟩ ⟨_, hv.2.1⟩).1 hm
    obtain ⟨hx, _, ht'⟩ := key ht
    obtain ⟨c, hc, _⟩ := Relation.TransGen.head'_iff.1 ht'
    exact hB ⟨v, hx⟩ hc.1 ht'

open Classical in
theorem dfvsA_le (H : ReaderA.Digraph) (k : ℕ) (F : Finset ℕ) (h1 : F ⊆ Finset.range H.n) (h2 : F.card ≤ k)
    (h3 : H.AcyclicAfter F) : H.dfvs ≤ k := by
  unfold ReaderA.Digraph.dfvs
  exact Nat.find_min' _ ⟨F, h1, h2, h3⟩

open Classical in
theorem dfvsA_spec (H : ReaderA.Digraph) :
    ∃ F : Finset ℕ, F ⊆ Finset.range H.n ∧ F.card ≤ H.dfvs ∧ H.AcyclicAfter F := by
  unfold ReaderA.Digraph.dfvs
  exact Nat.find_spec (p := fun k => ∃ F : Finset ℕ, F ⊆ Finset.range H.n ∧ F.card ≤ k ∧ H.AcyclicAfter F) _

/-- **Reader A's DFVS of the frozen digraph is OpenAI's.** -/
theorem dfvs_toDA (G : Digraph) : (toDA G).dfvs = G.dfvs := by
  rw [← DFVSB.dfvs_toD]
  have hne : ({k | ∃ F : Finset (Fin (DFVSB.toD G).n), ReaderB.IsFVS (DFVSB.toD G) F ∧ F.card = k} :
      Set ℕ).Nonempty := ⟨_, Finset.univ, fun v hv => absurd (Finset.mem_univ v) hv, rfl⟩
  apply le_antisymm
  · obtain ⟨F, hF, hc⟩ := Nat.sInf_mem hne
    refine (dfvsA_le _ F.card (F.map Fin.valEmbedding) ?_ (Finset.card_map _).le ((acyc_iff G F).2 hF)).trans_eq hc
    intro x hx
    simp only [Finset.mem_map, Fin.valEmbedding_apply] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact Finset.mem_range.2 a.isLt
  · obtain ⟨F', hsub, hcard, hac⟩ := dfvsA_spec (toDA G)
    let F : Finset (Fin G.n) := Finset.univ.filter (fun i => i.val ∈ F')
    have hmap : F.map Fin.valEmbedding = F' := by
      ext x
      simp only [F, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        exact ⟨⟨x, Finset.mem_range.1 (hsub hx)⟩, hx, rfl⟩
    have hF : ReaderB.IsFVS (DFVSB.toD G) F := (acyc_iff G F).1 (hmap ▸ hac)
    unfold ReaderB.Digraph.dfvs
    refine (Nat.sInf_le (show F.card ∈ {k | ∃ F : Finset (Fin (DFVSB.toD G).n),
      ReaderB.IsFVS (DFVSB.toD G) F ∧ F.card = k} from ⟨F, hF, rfl⟩)).trans ?_
    rw [← Finset.card_map Fin.valEmbedding, hmap]
    exact hcard

/-! ## The output: reader A's code of the frozen instance -/

theorem ubA_arcs (w : List Bool) : ∀ L : List (ℕ × ℕ),
    UGA.ubA 0 (arcsS L ++ w) = L.flatMap (fun a => true :: (ReaderA.encNat a.1 ++ ReaderA.encNat a.2)) ++
      UGA.ubA 0 w
  | [] => by simp [arcsS]
  | e :: L => by
    simp only [arcsS, List.flatMap_cons, arcS, List.append_assoc] at *
    rw [UGA.ubA_lits, UGA.ubA_tk, UGA.ubA_tk]
    have := ubA_arcs w L
    simp only [arcsS] at this
    rw [this]
    simp

theorem ubA_stream (I : GapInstance) :
    UGA.ubA 0 (streamD I) = ReaderA.encDigraphK (toDA I.graph, I.k) := by
  unfold streamD
  rw [List.append_assoc, UGA.ubA_tk, ubA_arcs, UGA.ubA_lits, ← List.append_nil (tk I.k), UGA.ubA_tk, UGA.ubA_nil]
  simp [ReaderA.encDigraphK, ReaderA.encDigraph, ReaderA.encList, toDA, List.append_assoc]

/-! ## Reader A's NP inside the frozen NP -/

/-- OpenAI's DFVS pair code to reader A's `encBoolPair`. -/
noncomputable def pairA : TM2ComputableInPolyTime DirectedFeedback.pairBits ReaderA.encBoolPair
    (id : List Bool × List Bool → List Bool × List Bool) :=
  TM2Transducer.ofWord (PairCode.computable (fun b => [true, b]) [false] 2 (fun b => by simp))
    fun p => by
      simp only [DirectedFeedback.pairBits, DirectedFeedback.natBits, id]
      rw [PairCode.pairF_code]
      simp [ReaderA.encBoolPair, ReaderA.encList, ReaderA.encBool]

theorem pairA_finite : ∀ k, Finite (pairA.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

theorem inNP_A (L : Set (List Bool)) (h : L ∈ ReaderA.ClassNP) : DirectedFeedback.InNP (fun x => x ∈ L) := by
  obtain ⟨q, V, ⟨M, hM⟩, hq⟩ := h
  exact ⟨{ witnessBound := q
           verify := V
           computation := TM2Compose.Poly'.compPoly pairA M
           finiteAlphabet := compPoly_fin pairA M pairA_finite hM }, fun x => hq x⟩

/-! ## The closure -/

/-- **Reader A's thm:main of the DFVS paper, from OpenAI's frozen statement.** -/
theorem closure_A_dfvs_main (hmain : MainStatement) : type_of% @ReaderA.reading_dfvs_main := by
  intro A hA L hL
  obtain ⟨R⟩ := hmain A hA _ (inNP_A L hL)
  let c1 := TM2Compose.Poly'.compPoly R.computation comp
  let c2 := TM2Compose.Poly'.compPoly c1 UGA.ubAComp
  let g : List Bool → ReaderA.Digraph × ℕ := fun x => (toDA (R.construct x).graph, (R.construct x).k)
  let c3 : TM2ComputableInPolyTime (id : List Bool → List Bool) ReaderA.encDigraphK g :=
    retypeO g c2 (fun x => by simp [g, Function.comp, ubA_stream])
  have f1 : ∀ k, Finite (c1.tm.Γ k) := compPoly_fin _ _ R.finiteAlphabet comp_fin
  have f2 : ∀ k, Finite (c2.tm.Γ k) := compPoly_fin _ _ f1 UGA.ubAComp_fin
  refine ⟨g, ⟨c3, f2⟩, fun x => ⟨(R.construct x).k_pos, fun hx => ?_, fun hx => ?_⟩⟩
  · show (toDA (R.construct x).graph).dfvs ≤ (R.construct x).k
    rw [dfvs_toDA]; exact R.completeness x hx
  · show A * ((R.construct x).k : ℝ) < ((toDA (R.construct x).graph).dfvs : ℝ)
    rw [dfvs_toDA]; exact R.soundness x hx

end DFVSA

#print axioms DFVSA.dfvs_toDA
#print axioms DFVSA.inNP_A
#print axioms DFVSA.closure_A_dfvs_main
