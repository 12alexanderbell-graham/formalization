import Closure.DFConvRows
import ComparatorChallenges.DirectedFeedback

/-!
# O155 reader B, DFVS converter: the run on every frozen gap-instance word (run 2026-12-04T2228Z)

`run_valid wk I`: from `init (GapInstance.bits I)` the machine halts with every stack empty but the output stack 13,
which holds `out wk I = encN n ++ tableF G ++ (if wk then encN k else [])`: the binary of `n`, the full `n × n`
table of `decide ((i, j) ∈ G.arcs)` row-major, and the binary of `k` when `wk`.
-/

open StackMachine OAI OAI.DirectedFeedback

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

/-- The full adjacency table of a frozen digraph, row-major. -/
def tableF (G : Digraph) : List Bool :=
  (List.finRange G.n).flatMap fun i => (List.finRange G.n).map fun j => decide ((i, j) ∈ G.arcs)

def out (wk : Bool) (I : GapInstance) : List Bool :=
  encN I.graph.n ++ tableF I.graph ++ (if wk then encN I.k else [])

/-- The frozen arcs as pairs of numbers. -/
def arcsN (G : Digraph) : List (ℕ × ℕ) := G.arcs.map fun e => (e.1.val, e.2.val)

theorem tableBits_eq (G : Digraph) : tableBits (arcsN G) G.n 0 G.n = tableF G := by
  unfold tableBits tableF rowBits
  rw [← List.range_eq_range', ← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext i
  rw [List.map_map]
  congr 1
  funext j
  simp only [Function.comp_apply, arcsN, List.mem_map, Prod.mk.injEq, decide_eq_decide]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    have : e = (i, j) := Prod.ext (Fin.ext h1) (Fin.ext h2)
    exact this ▸ he
  · intro h; exact ⟨_, h, rfl, rfl⟩

theorem bits_eq (I : GapInstance) : I.bits = ur I.k ++ ur I.graph.n ++ (List.range I.graph.n).flatMap ur ++
    ur I.graph.arcs.length ++ arcsW (arcsN I.graph) := by
  have hn : natBits = ur := rfl
  simp [GapInstance.bits, Digraph.bits, hn, ur, arcsW, arcsN, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_map]

/-! ## Drain and flip -/

theorem dr_run (wk : Bool) (j : Fin 12) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S ⟨j.val, by omega⟩ = l →
    Reach wk (.run (.dr j) S) (.run (nextDr j) (Function.update S ⟨j.val, by omega⟩ []))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; simp [P0, Function.update_apply]
  | b :: l, S, h => by
    refine Reach.trans (b := .run (.dr j) (Function.update S ⟨j.val, by omega⟩ l)) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext k; simp [P0]
    · refine (dr_run wk j l _ (by simp)).trans (Reach.of_eq ?_)
      simp

theorem drain_aux (wk : Bool) : ∀ (n j : ℕ) (hj : j + n = 11) (S : Fin 14 → List Bool),
    Reach wk (.run (.dr ⟨j, by omega⟩) S) (.run .fl (fun k => if j ≤ k.val ∧ k.val < 12 then [] else S k))
  | 0, j, hj, S => by
    refine (dr_run wk ⟨j, by omega⟩ _ S rfl).trans (Reach.of_eq ?_)
    have : nextDr ⟨j, by omega⟩ = .fl := by simp [nextDr, show ¬ j + 1 < 12 by omega]
    rw [this]
    congr 1
    funext k
    by_cases hk : k = ⟨j, by omega⟩
    · subst hk; simp; intro h; exfalso; omega
    · rw [Function.update_of_ne hk]
      have : ¬ (j ≤ k.val ∧ k.val < 12) := by
        intro ⟨h1, h2⟩; exact hk (Fin.ext (by simp; omega))
      simp [this]
  | n + 1, j, hj, S => by
    refine (dr_run wk ⟨j, by omega⟩ _ S rfl).trans ?_
    have : nextDr ⟨j, by omega⟩ = .dr ⟨j + 1, by omega⟩ := by simp [nextDr, show j + 1 < 12 by omega]
    rw [this]
    refine (drain_aux wk n (j + 1) (by omega) _).trans (Reach.of_eq ?_)
    congr 1
    funext k
    by_cases hk : k = ⟨j, by omega⟩
    · subst hk; simp; intro h; exfalso; omega
    · rw [Function.update_of_ne hk]
      have : (j + 1 ≤ k.val ∧ k.val < 12) ↔ (j ≤ k.val ∧ k.val < 12) := by
        constructor
        · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · intro ⟨h1, h2⟩; refine ⟨?_, h2⟩
          rcases Nat.lt_or_ge j k.val with h | h
          · omega
          · exact absurd (Fin.ext (by simp; omega)) hk
      simp only [this]

theorem drain (wk : Bool) (S : Fin 14 → List Bool) :
    Reach wk (.run (.dr 0) S) (.run .fl (fun k => if k.val < 12 then [] else S k)) := by
  refine (drain_aux wk 11 0 rfl S).trans (Reach.of_eq ?_)
  simp

theorem fl_run (wk : Bool) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S 12 = l →
    Reach wk (.run .fl S) (.done (Function.update (Function.update S 12 []) 13 (l.reverse ++ S 13)))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq]
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, h]
  | b :: l, S, h => by
    refine Reach.trans (b := .run .fl (Function.update (Function.update S 12 l) 13 (b :: S 13))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext k; fin_cases k <;> simp [P, Function.update_apply]
    · refine (fl_run wk l _ (by simp [Function.update_apply])).trans (Reach.of_eq ?_)
      congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

theorem fin_step (wk : Bool) (S : Fin 14 → List Bool) :
    Reach wk (.run .fin S) (.run (if wk then .hS true else .dr 0) S) := by
  apply Reach.single
  simp only [step, popS, spec, Option.some.injEq, Cfg.run.injEq, true_and]
  funext k; simp [P0]

/-- **The run on every frozen word.** -/
theorem run_valid (wk : Bool) (I : GapInstance) :
    Reach wk (init I.bits) (.done (Function.update (fun _ => []) 13 (out wk I))) := by
  have hb := bits_eq I
  unfold init
  refine (kR_run wk I.k (ur I.graph.n ++ (List.range I.graph.n).flatMap ur ++ ur I.graph.arcs.length ++ arcsW (arcsN I.graph)) _
    (by simp [hb, ur])).trans ?_
  refine (nR_run wk I.graph.n ((List.range I.graph.n).flatMap ur ++ ur I.graph.arcs.length ++ arcsW (arcsN I.graph)) _
    (by simp [Function.update_apply, src, ur])).trans ?_
  refine (halve_run wk false I.graph.n _ (by simp [src, addN, Function.update_apply])
    (by simp [addN, src, Function.update_apply])).trans ?_
  refine (skS_run wk (List.range I.graph.n) (ur I.graph.arcs.length ++ arcsW (arcsN I.graph)) _ (by simp [after, addN, src, Function.update_apply])
    (by simp [addN, src, Function.update_apply])).trans ?_
  refine (mS_run wk I.graph.arcs.length (arcsW (arcsN I.graph)) _ (by simp [addN, src, Function.update_apply, ur])).trans ?_
  refine (rowLoop wk (arcsN I.graph) I.graph.n I.graph.n 0 _ (by simp [addN, src, Function.update_apply]) (by simp [addN, src, Function.update_apply])
    (by simp [addN, src, Function.update_apply]) (by simp [addN, src, Function.update_apply])
    (by simp [addN, src, Function.update_apply]) (by simp [addN, src, Function.update_apply])
    (by simp [addN, src, Function.update_apply]) (by simp [addN, src, Function.update_apply])).trans ?_
  refine (fin_step wk _).trans ?_
  cases wk
  · refine (drain false _).trans ?_
    refine (fl_run false _ _ rfl).trans (Reach.of_eq ?_)
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, addN, out, tableBits_eq, src]
  · simp only [ite_true]
    refine (halve_run true true I.k _ (by simp [src, addN, Function.update_apply])
      (by simp [addN, src, Function.update_apply])).trans ?_
    refine (drain true _).trans ?_
    refine (fl_run true _ _ rfl).trans (Reach.of_eq ?_)
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, addN, out, tableBits_eq, src, after]

end DFConv

#print axioms DFConv.run_valid
