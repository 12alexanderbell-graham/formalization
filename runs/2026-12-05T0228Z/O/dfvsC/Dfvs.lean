import Readings.ugames
import ComparatorChallenges.DirectedFeedback

/-!
# O155 reader C, DFVS: reader C's digraph of a frozen digraph has the same DFVS (run 2026-12-05T0228Z)

Reader C's cycles are lists of distinct vertices whose cyclic successive pairs are arcs (`HasCycleOn`); OpenAI's are
injective maps `Fin (r+1) → Fin n` with every `(c i, c (i+1))` an arc. A list and a map index each other
(`List.ofFn`, `getElem`; `l.rotate 1` is `i ↦ l[(i+1) % len]`), so the feedback sets agree (`acyclic_iff`) and so do
the minima (`dfvs_toC`).
-/

open OAI.DirectedFeedback

namespace DFC

/-- OpenAI's digraph as reader C's. -/
def toC (G : Digraph) : ReaderC.DGraph := ⟨G.n, G.arcs.map fun e => (e.1.val, e.2.val)⟩

theorem toC_WF (G : Digraph) : (toC G).WF := by
  refine ⟨fun a ha => ?_, ?_⟩
  · simp only [toC, List.mem_map] at ha
    obtain ⟨e, he, rfl⟩ := ha
    exact ⟨e.1.isLt, e.2.isLt, fun h => G.loopless e he (Fin.ext h)⟩
  · refine G.nodup.map ?_
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem acyclic_iff (G : Digraph) (F : Finset (Fin G.n)) :
    (toC G).IsAcyclicAfter (F.map Fin.valEmbedding) ↔ G.Feedback F := by
  constructor
  · intro h r c hc
    by_contra hno
    push Not at hno
    apply h
    refine ⟨List.ofFn (fun i => (c i).val), by simp, ?_, ?_, ?_⟩
    · exact List.nodup_ofFn.mpr (Fin.val_injective.comp hc.1)
    · intro v hv
      simp only [List.mem_ofFn] at hv
      obtain ⟨i, rfl⟩ := hv
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_map, Fin.valEmbedding_apply, not_exists,
        not_and]
      exact ⟨(c i).isLt, fun j hj e => hno i (by rw [← Fin.ext e]; exact hj)⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simp only [List.length_zip, List.length_rotate, List.length_ofFn, min_self] at hi
      simp only [List.getElem_zip, List.getElem_rotate, List.getElem_ofFn, List.length_ofFn, toC, List.mem_map]
      refine ⟨(c ⟨i, hi⟩, c ⟨(i + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩), ?_, rfl⟩
      have := hc.2 ⟨i, hi⟩
      have e : (⟨i, hi⟩ : Fin (r + 1)) + 1 = ⟨(i + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_one', Nat.add_mod_mod]
      rwa [e] at this
  · rintro hF ⟨l, hne, hnd, hin, hz⟩
    obtain ⟨r, hr⟩ : ∃ r, l.length = r + 1 := ⟨l.length - 1, by
      have := List.length_pos_of_ne_nil hne; omega⟩
    have hlt : ∀ i : Fin (r + 1), l[i.val]'(by omega) < G.n := fun i => by
      have := hin _ (List.getElem_mem (l := l) (n := i.val) (h := by omega))
      simp only [Finset.mem_sdiff, Finset.mem_range] at this
      exact this.1
    let c : Fin (r + 1) → Fin G.n := fun i => ⟨l[i.val]'(by omega), hlt i⟩
    have hcyc : G.IsCycle c := by
      refine ⟨fun a b he => ?_, fun i => ?_⟩
      · have he' : l[a.val]'(by omega) = l[b.val]'(by omega) := congrArg Fin.val he
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 he')
      · have hp : (l[i.val]'(by omega), l[(i.val + 1) % (r + 1)]'(Nat.mod_lt _ (by omega) |>.trans_eq hr.symm))
            ∈ l.zip (l.rotate 1) := by
          have hi : i.val < (l.zip (l.rotate 1)).length := by simp; omega
          have := List.getElem_mem hi
          simpa [List.getElem_zip, List.getElem_rotate, hr] using this
        have := hz _ hp
        simp only [toC, List.mem_map] at this
        obtain ⟨e, he, hev⟩ := this
        simp only [Prod.mk.injEq] at hev
        have e1 : (i + 1 : Fin (r + 1)).val = (i.val + 1) % (r + 1) := by
          rw [Fin.val_add]; simp only [Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt i.isLt]
        have : e = (c i, c (i + 1)) := Prod.ext (Fin.ext hev.1) (Fin.ext (by simp only [c, e1]; exact hev.2))
        rw [← this]; exact he
    obtain ⟨i, hi⟩ := hF r c hcyc
    have := hin _ (List.getElem_mem (l := l) (n := i.val) (h := by omega))
    simp only [Finset.mem_sdiff, Finset.mem_map, Fin.valEmbedding_apply, not_exists, not_and] at this
    exact this.2 (c i) hi rfl

/-- The two minima agree. -/
theorem dfvs_toC (G : Digraph) : (toC G).dfvs = G.dfvs := by
  classical
  unfold ReaderC.DGraph.dfvs Digraph.dfvs
  have e : {c | ∃ F : Finset ℕ, F ⊆ Finset.range (toC G).n ∧ (toC G).IsAcyclicAfter F ∧ c = F.card} =
      {k | ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = k} := by
    ext k
    constructor
    · rintro ⟨F, hF, hac, rfl⟩
      refine ⟨Finset.univ.filter (fun i : Fin G.n => i.val ∈ F), ?_, ?_⟩
      · have hm : (Finset.univ.filter (fun i : Fin G.n => i.val ∈ F)).map Fin.valEmbedding = F := by
          ext v
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hv
            have := Finset.mem_range.1 (hF hv)
            exact ⟨⟨v, this⟩, hv, rfl⟩
        rw [← acyclic_iff, hm]; exact hac
      · rw [← Finset.card_map Fin.valEmbedding]
        congr 1
        ext v
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv
          have := Finset.mem_range.1 (hF hv)
          exact ⟨⟨v, this⟩, hv, rfl⟩
    · rintro ⟨F, hF, rfl⟩
      refine ⟨F.map Fin.valEmbedding, ?_, (acyclic_iff G F).2 hF, (Finset.card_map _).symm⟩
      intro v hv
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hv
      obtain ⟨i, -, rfl⟩ := hv
      exact Finset.mem_range.2 i.isLt
  rw [e]
  apply le_antisymm
  · exact Nat.sInf_le (Nat.find_spec _)
  · have hne : ({k | ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = k} : Set ℕ).Nonempty :=
      ⟨_, Nat.find_spec (show ∃ k : ℕ, ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = k from
        ⟨_, Finset.univ, fun r c _ => ⟨0, Finset.mem_univ _⟩, rfl⟩)⟩
    exact Nat.find_min' _ (Nat.sInf_mem hne)

end DFC

#print axioms DFC.toC_WF
#print axioms DFC.dfvs_toC
