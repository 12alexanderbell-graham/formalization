import Closure.VCBConvRunD
import Closure.VCBIface

/-!
# O155 reader B, `reading_vc_gap` converter: the run on valid words, part E (drain, flip, the whole run)

`run_valid G`: from the frozen `ExplicitGraph.bits G` the machine halts with reader B's `encGraph (toG G)` on the
output stack and every other stack empty. Encoding facts: `bits_decomp` (the frozen word as header, names,
edge count and edge records), `tri_eq` (the row-major table of the machine is reader B's `pairsLt` table).
-/

open StackMachine OAI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

/-! ## Drain and flip -/

theorem ph_drain : ∀ (d j : ℕ) (hj : j < 13), j + d = 12 → ∀ S : Fin 15 → List Bool,
    Reach (.run (.dr ⟨j, hj⟩) S) (.run .fl (fun k => if j ≤ k.val ∧ k.val < 13 then [] else S k))
  | 0, j, hj, h, S => by
    refine (clr (q := .dr ⟨j, hj⟩) (src := ⟨j, by omega⟩) rfl (fun _ => rfl) rfl _ _ rfl).trans
      (Reach.of_eq ?_)
    have : nextDr ⟨j, hj⟩ = .fl := by unfold nextDr; rw [dif_neg (by simp; omega)]
    rw [this]
    congr 1
    funext k
    by_cases hk : k = ⟨j, by omega⟩
    · subst hk; simp; intro; omega
    · rw [Function.update_of_ne hk]
      have : k.val ≠ j := fun e => hk (Fin.ext e)
      rw [if_neg (by omega)]
  | d + 1, j, hj, h, S => by
    refine (clr (q := .dr ⟨j, hj⟩) (src := ⟨j, by omega⟩) rfl (fun _ => rfl) rfl _ _ rfl).trans ?_
    have : nextDr ⟨j, hj⟩ = .dr ⟨j + 1, by omega⟩ := by unfold nextDr; rw [dif_pos (by simp; omega)]
    rw [this]
    refine (ph_drain d (j + 1) (by omega) (by omega) _).trans (Reach.of_eq ?_)
    congr 1
    funext k
    by_cases hk : k = ⟨j, by omega⟩
    · subst hk; simp; intro; omega
    · rw [Function.update_of_ne hk]
      have : k.val ≠ j := fun e => hk (Fin.ext e)
      by_cases h1 : j + 1 ≤ k.val ∧ k.val < 13
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

theorem ph_flip : ∀ (l : List Bool) (S : Fin 15 → List Bool), S 13 = l →
    Reach (.run .fl S) (.done (Function.update (Function.update S 13 []) 14 (l.reverse ++ S 14)))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq]
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, h]
  | b :: l, S, h => by
    refine (one (q := .fl) (k := 13) (b := b) (l := l) rfl h rfl).trans ?_
    refine (ph_flip l _ (by simp [P])).trans (Reach.of_eq ?_)
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, P]

/-! ## The frozen word -/

theorem frame_eq : ∀ l : List Bool, UniqueGames.BinaryEncoding.frame l = frm l
  | [] => rfl
  | b :: l => by simp [UniqueGames.BinaryEncoding.frame, frm, frame_eq l]

/-- The edges as pairs of digit lists. -/
def esOf (G : VertexCover.ExplicitGraph) : List (List Bool × List Bool) :=
  G.edges.map fun e => (e.1.val.bits, e.2.val.bits)

theorem recs_esOf (G : VertexCover.ExplicitGraph) :
    recs (esOf G) = (G.edges.flatMap fun e => [e.1.val, e.2.val]).flatMap fun x => frm x.bits := by
  simp only [recs, esOf, List.flatMap_map, List.flatMap_assoc]
  congr 1; funext e; simp

theorem bits_decomp (G : VertexCover.ExplicitGraph) :
    G.bits = frm G.n.bits ++ (((List.range G.n).flatMap fun r => frm r.bits) ++
      (frm G.edges.length.bits ++ recs (esOf G))) := by
  have hn : UniqueGames.BinaryEncoding.nameBits = fun x => frm x.bits := funext fun x => frame_eq _
  simp only [VertexCover.ExplicitGraph.bits, hn, List.flatMap_append, recs_esOf, List.append_assoc]
  simp

/-! ## The whole run -/

theorem frs_range (n : ℕ) : frs ((List.range n).map Nat.bits) = (List.range n).flatMap fun r => frm r.bits := by
  simp [frs, List.flatMap_map]

/-- **The run on a valid word.** -/
theorem run_valid_raw (G : VertexCover.ExplicitGraph) :
    Reach (init G.bits) (.done (Function.update (fun _ => []) 14
      (encB G.n.bits ++ tri (esOf G) ((List.range G.n).map Nat.bits)))) := by
  unfold init
  rw [bits_decomp]
  refine (ph_h G.n.bits _ _ (Function.update_self _ _ _)).trans ?_
  refine (mv (q := .nMv) (src := 2) (dst := 1) (by decide) rfl (fun _ => rfl) rfl G.n.bits.reverse _
    (by simp)).trans ?_
  refine (ph_range G.n (frm G.edges.length.bits ++ recs (esOf G)) _ (by simp) (by simp) (by simp)).trans ?_
  refine (ph_skip G.edges.length.bits (recs (esOf G)) _ (by simp)).trans ?_
  refine (ph_moves (recs (esOf G)) ((List.range G.n).flatMap fun r => frm r.bits).reverse _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans ?_
  refine (ph_rows (esOf G) ((List.range G.n).map Nat.bits) _ ⟨by simp, by simp, by simp, by simp, by simp⟩
    (by simp [frs_range]) (by simp) (by simp) (by simp)).trans ?_
  refine (one0 (q := .rowS) (k := 4) rfl (by simp) rfl).trans ?_
  refine (ph_drain 12 0 (by omega) rfl _).trans ?_
  refine (ph_flip _ _ rfl).trans (Reach.of_eq ?_)
  congr 1
  funext k; fin_cases k <;> simp [Function.update_apply, P0]

/-! ## The table is reader B's -/

/-- The table over a list of names given as numbers. -/
def triN (g : ℕ → ℕ → Bool) : List ℕ → List Bool
  | [] => []
  | a :: L => (L.map fun b => g a b) ++ triN g L

theorem tri_map (es : List (List Bool × List Bool)) : ∀ L : List ℕ,
    tri es (L.map Nat.bits) = triN (fun a b => decide ((a.bits, b.bits) ∈ es)) L
  | [] => rfl
  | a :: L => by simp [tri, triN, tri_map es L]

theorem triN_range' (g : ℕ → ℕ → Bool) : ∀ c k : ℕ,
    triN g (List.range' k c) = (List.range' k c).flatMap fun i => ((List.range' k c).filter (i < ·)).map (g i)
  | 0, k => rfl
  | c + 1, k => by
    rw [List.range'_succ, triN, triN_range' g c (k + 1), List.flatMap_cons]
    congr 1
    · congr 1
      rw [List.filter_cons, if_neg (by simp), List.filter_eq_self.2]
      intro x hx; simp [List.mem_range'] at hx; simp; omega
    · refine List.flatMap_congr fun i hi => ?_
      simp [List.mem_range'] at hi
      rw [List.filter_cons, if_neg (by simp; omega)]

theorem mem_esOf (G : VertexCover.ExplicitGraph) (i j : Fin G.n) :
    ((i.val.bits, j.val.bits) ∈ esOf G) ↔ (i, j) ∈ G.edges := by
  simp only [esOf, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, h, h1, h2⟩
    have ha : a = i := Fin.ext (bits_inj h1)
    have hb : b = j := Fin.ext (bits_inj h2)
    subst ha hb; exact h
  · intro h; exact ⟨(i, j), h, rfl, rfl⟩

theorem finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (by simp)

theorem flatMap_single {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun j => [f j]) = l.map f := by
  induction l <;> simp_all

theorem tri_eq (G : VertexCover.ExplicitGraph) :
    tri (esOf G) ((List.range G.n).map Nat.bits) =
      (ReaderB.pairsLt G.n).flatMap fun p => [(VCB.toG G).adj p.1 p.2] := by
  rw [tri_map, List.range_eq_range', triN_range', ← List.range_eq_range', ← finRange_val, List.flatMap_map]
  rw [ReaderB.pairsLt, List.flatMap_assoc]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.flatMap_map, flatMap_single, List.filter_map, List.map_map]
  have hf : List.filter ((fun x => decide (i.val < x)) ∘ Fin.val) (List.finRange G.n) =
      List.filter (fun j => decide (i < j)) (List.finRange G.n) :=
    List.filter_congr fun j _ => rfl
  rw [hf]
  refine List.map_congr_left fun j hj => ?_
  have hij : i < j := by simpa using (List.mem_filter.1 hj).2
  simp only [Function.comp_apply, VCB.toG]
  rw [decide_eq_decide, mem_esOf]
  constructor
  · exact Or.inl
  · rintro (h | h)
    · exact h
    · exact absurd (lt_trans hij (G.increasing _ h)) (lt_irrefl _)

/-- **The run on a valid word, with reader B's encoding.** -/
theorem run_valid (G : VertexCover.ExplicitGraph) :
    Reach (init G.bits) (.done (Function.update (fun _ => []) 14 (ReaderB.encGraph (VCB.toG G)))) := by
  have e : ReaderB.encGraph (VCB.toG G) = encB G.n.bits ++ tri (esOf G) ((List.range G.n).map Nat.bits) := by
    rw [tri_eq]; rfl
  rw [e]; exact run_valid_raw G

end VCBConv

#print axioms VCBConv.run_valid
