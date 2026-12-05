import Closure.MCBNorm
import Closure.MCEIface
import Closure.UGAConvMachine

/-!
# O155 reader A, `reading_maxcut_gap`: the semantic normalisation (run 2026-12-05T0228Z, fork E)

`normA S`: reader A's weighted graph (edge list, weights summing to one) of OpenAI's scaled graph `S`: `n + 1`
vertices, every edge `u < v` of the table with weight `1/M`, then `P` loops `(n, n)` of weight `1/M`
(`M = max scale E`, `P = M - E`). Proved: a valid distribution (`normA`'s fields), reader A's value is
`maxCut / M` (`normA_Val`), reader A's code is `UGA.ubA 0` of the edge-list pair stream (`ubA_streamE`).
-/

open OAI OAI.OptimalMaxCut Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MCB

theorem lsum_range (g : ℕ → ℕ) : ∀ n, ((List.range n).map g).sum = ∑ u ∈ Finset.range n, g u
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsum_range g n, Finset.sum_range_succ]; simp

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

theorem countP_edges_G (G : Graph) (p : ℕ × ℕ → Bool) :
    (edgesOf G.vertices (MCGap.table G)).countP p = ∑ u : Fin G.vertices, ∑ v : Fin G.vertices,
      if u < v ∧ G.adj u v = true ∧ p (u.val, v.val) = true then 1 else 0 := by
  rw [countP_edgesOf, Finset.sum_range]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl; intro v _
  rw [table_getD]
  simp only [Fin.lt_def]

theorem edgesOf_length (G : Graph) : (edgesOf G.vertices (MCGap.table G)).length = MCGap.edgeCount G := by
  rw [← List.countP_true, countP_edges_G]
  simp [MCGap.edgeCount]

theorem mem_edgesOf {n : ℕ} {tbl : List Bool} {e : ℕ × ℕ} (h : e ∈ edgesOf n tbl) : e.1 < n ∧ e.2 < n := by
  simp only [edgesOf, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h
  obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := h
  exact ⟨hu, hv⟩

/-- The weighted edge list of reader A's normalised graph. -/
def edgesA (S : ScaledGraph) : List (ℕ × ℕ × ℚ) :=
  (edgesOf S.graph.vertices (MCGap.table S.graph)).map
      (fun e => (e.1, e.2, 1 / (Mv S.scale (MCGap.table S.graph) : ℚ))) ++
    List.replicate (Pv S.scale (MCGap.table S.graph))
      (S.graph.vertices, S.graph.vertices, 1 / (Mv S.scale (MCGap.table S.graph) : ℚ))

theorem sum_const_weight (w : ℚ) : ∀ (L : List (ℕ × ℕ × ℚ)), (∀ e ∈ L, e.2.2 = w) →
    (L.map fun e => e.2.2).sum = L.length * w
  | [], _ => by simp
  | e :: L, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [sum_const_weight w L (fun x hx => h x (List.mem_cons_of_mem _ hx)), h e (List.mem_cons_self ..)]
    push_cast; ring

theorem edgesA_weight (S : ScaledGraph) :
    ∀ e ∈ edgesA S, e.2.2 = 1 / (Mv S.scale (MCGap.table S.graph) : ℚ) := by
  intro e he
  simp only [edgesA, List.mem_append, List.mem_map, List.mem_replicate] at he
  rcases he with ⟨x, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- **Item 1.** Reader A's normalised graph. -/
def normA (S : ScaledGraph) : ReaderA.WGraph where
  n := S.graph.vertices + 1
  edges := edgesA S
  valid e he := by
    simp only [edgesA, List.mem_append, List.mem_map, List.mem_replicate] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨_, rfl⟩
    · have := mem_edgesOf hx; exact ⟨by simp; omega, by simp; omega⟩
    · exact ⟨by simp, by simp⟩
  nonneg e he := by rw [edgesA_weight S e he]; positivity
  sum_one := by
    rw [sum_const_weight _ _ (edgesA_weight S)]
    have hM : (0 : ℚ) < Mv S.scale (MCGap.table S.graph) := by exact_mod_cast Mv_pos S
    have hl : (edgesA S).length = Mv S.scale (MCGap.table S.graph) := by
      simp only [edgesA, List.length_append, List.length_map, List.length_replicate, edgesOf_length]
      exact E_add_P S
    rw [hl]; field_simp

theorem filter_map_sum (w : ℚ) (q : ℕ × ℕ × ℚ → Bool) (L : List (ℕ × ℕ × ℚ)) (h : ∀ e ∈ L, e.2.2 = w) :
    ((L.filter q).map fun e => e.2.2).sum = (L.countP q) * w := by
  rw [sum_const_weight w _ (fun e he => h e (List.mem_of_mem_filter he)), List.countP_eq_length_filter]

theorem cutWeight_normA (S : ScaledGraph) (T : Finset ℕ) :
    (normA S).cutWeight T =
      (S.graph.cutSize (fun u => decide (u.val ∈ T)) : ℚ) / (Mv S.scale (MCGap.table S.graph) : ℚ) := by
  unfold ReaderA.WGraph.cutWeight
  rw [show (normA S).edges = edgesA S from rfl, filter_map_sum _ _ _ (edgesA_weight S)]
  have hc : (edgesA S).countP (fun e => decide (e.1 ∈ T) != decide (e.2.1 ∈ T)) =
      S.graph.cutSize (fun u => decide (u.val ∈ T)) := by
    simp only [edgesA, List.countP_append, List.countP_map, List.countP_replicate, Function.comp_def,
      bne_self_eq_false, Bool.false_eq_true, ite_false, add_zero]
    rw [countP_edges_G]
    unfold Graph.cutSize
    apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
    by_cases h1 : u < v <;> by_cases h2 : S.graph.adj u v = true <;>
      by_cases h3 : (u.val ∈ T) <;> by_cases h4 : (v.val ∈ T) <;> simp [h1, h2, h3, h4]
  rw [hc]; ring

/-- **Item 2.** Reader A's value of the normalised graph is `maxCut / M`. -/
theorem normA_Val (S : ScaledGraph) :
    (normA S).Val = (S.graph.maxCut : ℚ) / (Mv S.scale (MCGap.table S.graph) : ℚ) := by
  have hMp : (0 : ℚ) < Mv S.scale (MCGap.table S.graph) := by exact_mod_cast Mv_pos S
  apply le_antisymm
  · apply Finset.sup'_le
    intro T _
    rw [cutWeight_normA S T]
    apply div_le_div_of_nonneg_right _ hMp.le
    exact_mod_cast cutSize_le_maxCut _ _
  · obtain ⟨σ, hσ⟩ := Unweighted.graph_max_attained S.graph
    let T : Finset ℕ := (Finset.univ.filter fun u : Fin S.graph.vertices => σ u = true).map ⟨Fin.val, Fin.val_injective⟩
    have hT : (fun u : Fin S.graph.vertices => decide (u.val ∈ T)) = σ := by
      funext u; simp [T, Fin.val_injective.eq_iff]
    have hmem : T ∈ (Finset.range (normA S).n).powerset := by
      rw [Finset.mem_powerset]; intro x hx
      simp only [T, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk] at hx
      obtain ⟨u, _, rfl⟩ := hx
      simp [normA] <;> omega
    refine le_trans ?_ (Finset.le_sup' (normA S).cutWeight hmem)
    rw [cutWeight_normA S T, hT, hσ]

/-! ## Item 3: reader A's code is `ubA 0` of the edge-list stream -/

theorem encRat_one_div (M : ℕ) (hM : 0 < M) :
    ReaderA.encRat (1 / (M : ℚ)) = false :: (ReaderA.encNat 1 ++ ReaderA.encNat M) := by
  unfold ReaderA.encRat ReaderA.encInt ReaderA.encBool
  rw [one_div, Rat.inv_natCast_num, Rat.inv_natCast_den, if_neg (by omega),
    Int.sign_eq_one_of_pos (by exact_mod_cast hM)]
  rfl

theorem ubA_entry (M u v : ℕ) (hM : 0 < M) (w : List Bool) :
    UGA.ubA 0 (entry false M u v ++ w) =
      (true :: (ReaderA.encNat u ++ ReaderA.encNat v ++ ReaderA.encRat (1 / (M : ℚ)))) ++ UGA.ubA 0 w := by
  unfold entry
  simp only [Bool.false_eq_true, ite_false, List.append_assoc]
  rw [UGA.ubA_lits, UGA.ubA_tk, UGA.ubA_tk, UGA.ubA_lits, UGA.ubA_tk, UGA.ubA_tk, encRat_one_div M hM]
  simp

theorem ubA_flatMap {α : Type} (h h' : α → List Bool) (hh : ∀ x w, UGA.ubA 0 (h x ++ w) = h' x ++ UGA.ubA 0 w) :
    ∀ (L : List α) (w : List Bool), UGA.ubA 0 (L.flatMap h ++ w) = L.flatMap h' ++ UGA.ubA 0 w
  | [], w => rfl
  | x :: L, w => by
    simp only [List.flatMap_cons, List.append_assoc, hh, ubA_flatMap h h' hh L w]

theorem flatten_replicate_eq {α : Type} (x : List α) (P : ℕ) : (List.replicate P x).flatten =
    (List.replicate P ()).flatMap (fun _ => x) := by
  induction P with
  | zero => rfl
  | succ P ih => simp [List.replicate_succ, ih]

theorem flatMap_replicate_const {α : Type} (y : α) (g : α → List Bool) :
    ∀ P : ℕ, (List.replicate P y).flatMap g = (List.replicate P ()).flatMap (fun _ => g y)
  | 0 => rfl
  | P + 1 => by simp only [List.replicate_succ, List.flatMap_cons, flatMap_replicate_const y g P]

/-- **Item 3.** -/
theorem ubA_streamE (S : ScaledGraph) :
    UGA.ubA 0 (streamE false S.graph.vertices S.scale (MCGap.table S.graph)) = ReaderA.encWGraph (normA S) := by
  have hM := Mv_pos S
  set M := Mv S.scale (MCGap.table S.graph)
  set n := S.graph.vertices
  set f : ℕ × ℕ × ℚ → List Bool := fun e => ReaderA.encNat e.1 ++ ReaderA.encNat e.2.1 ++ ReaderA.encRat e.2.2
  have hent : ∀ (e : ℕ × ℕ) (w : List Bool), UGA.ubA 0 (entry false M e.1 e.2 ++ w) =
      (fun e : ℕ × ℕ => true :: f (e.1, e.2, 1 / (M : ℚ))) e ++ UGA.ubA 0 w := fun e w => ubA_entry M _ _ hM w
  have hent' : ∀ (_u : Unit) (w : List Bool), UGA.ubA 0 (entry false M n n ++ w) =
      (fun _ : Unit => true :: f (n, n, 1 / (M : ℚ))) () ++ UGA.ubA 0 w := fun _ w => ubA_entry M _ _ hM w
  unfold streamE ReaderA.encWGraph ReaderA.encList
  simp only [Bool.false_eq_true, ite_false, List.append_nil]
  have hl : UGA.ubA 0 (UGB.lits [false]) = [false] := by
    simpa [UGA.ubA_nil] using UGA.ubA_lits 0 [false] []
  rw [List.append_assoc, List.append_assoc, UGA.ubA_tk, ubA_flatMap _ _ hent, flatten_replicate_eq,
    ubA_flatMap _ _ hent', hl]
  simp only [normA, edgesA, List.flatMap_append, List.flatMap_map, List.append_assoc, List.append_nil,
    flatMap_replicate_const]
  simp only [f, List.append_assoc]
  rfl

end MCB

#print axioms MCB.normA
#print axioms MCB.normA_Val
#print axioms MCB.ubA_streamE
