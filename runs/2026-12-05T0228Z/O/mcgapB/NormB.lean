import Closure.MCDefs
import Closure.MCBIface

/-!
# O155 reader B, `reading_maxcut_gap`: the semantic normalisation (run 2026-12-05T0228Z, fork A)

`normB S`: reader B's weighted graph of OpenAI's scaled graph `S` (`n + P` vertices, weight `1/M` on every edge and
on every padding loop, `M = max scale E`, `P = M - E`). Proved: total weight `1` (`normB_total`), maximum cut
`maxCut / M` (`normB_maxCut`), reader B's code is `ub 0` of the pair stream `MCB.stream` (`ub_stream`), the table's
edge count (`ecnt_table`, `Mv_eq`).
-/

open OAI OAI.OptimalMaxCut Finset

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace MCB

theorem getD_flatMap_uniform {α β : Type} (f : α → List β) (n : ℕ) (hf : ∀ a, (f a).length = n)
    (d : β) : ∀ (L : List α) (i j : ℕ) (hi : i < L.length), j < n →
    (L.flatMap f).getD (i * n + j) d = (f L[i]).getD j d
  | [], i, j, hi, _ => by simp at hi
  | a :: L, 0, j, _, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
    exact List.getD_append _ _ _ _ (by rw [hf]; exact hj)
  | a :: L, i + 1, j, hi, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by rw [hf]; nlinarith)]
    rw [hf, show (i + 1) * n + j - n = i * n + j by rw [Nat.add_mul, one_mul]; omega]
    exact getD_flatMap_uniform f n hf d L i j (by simpa using hi) hj

theorem table_getD (G : Graph) (i j : Fin G.vertices) :
    (MCGap.table G).getD (i.val * G.vertices + j.val) false = G.adj i j := by
  unfold MCGap.table
  rw [getD_flatMap_uniform _ G.vertices (fun a => by simp) false _ i j (by simp) j.isLt]
  simp

theorem countP_sum {α : Type} (p : α → Bool) : ∀ l : List α,
    l.countP p = (l.map fun a => if p a = true then 1 else 0).sum
  | [] => rfl
  | a :: l => by
    rw [List.countP_cons, countP_sum p l]; simp only [List.map_cons, List.sum_cons]; cases p a <;> simp <;> omega

theorem count_table (G : Graph) :
    (MCGap.table G).count true = ∑ u : Fin G.vertices, ∑ v : Fin G.vertices, if G.adj u v = true then 1 else 0 := by
  unfold MCGap.table
  rw [List.count_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro u _
  rw [Fin.sum_univ_def]
  simp only [Function.comp, List.count_eq_countP, List.countP_map]
  rw [countP_sum]
  congr 1
  apply List.map_congr_left
  intro v _
  simp


theorem sum_adj_eq (G : Graph) :
    (∑ u : Fin G.vertices, ∑ v : Fin G.vertices, if G.adj u v = true then 1 else 0) = 2 * MCGap.edgeCount G := by
  have h : ∀ u v : Fin G.vertices, (if G.adj u v = true then 1 else 0) =
      (if u < v ∧ G.adj u v = true then 1 else 0) + (if v < u ∧ G.adj v u = true then 1 else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [G.loopless]
    · simp [h, not_lt.2 h.le, G.symmetric v u]
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if v < u ∧ G.adj v u = true then 1 else 0)]
  unfold MCGap.edgeCount; ring

/-- **Item 1.** -/
theorem ecnt_table (G : Graph) : ecnt (MCGap.table G) = MCGap.edgeCount G := by
  unfold ecnt; rw [count_table, sum_adj_eq]; omega

theorem Mv_eq (S : ScaledGraph) : Mv S.scale (MCGap.table S.graph) = max S.scale (MCGap.edgeCount S.graph) := by
  simp [Mv, ecnt_table]

theorem cellmm (G : Graph) (a b : ℕ) :
    cell G.vertices (MCGap.table G) (min a b) (max a b) =
      if h : a < G.vertices ∧ b < G.vertices then G.adj ⟨a, h.1⟩ ⟨b, h.2⟩ else decide (a = b) := by
  unfold cell
  by_cases h : a < G.vertices ∧ b < G.vertices
  · rw [dif_pos h, if_pos (max_lt h.1 h.2)]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, max_eq_right hab]
      exact table_getD G ⟨a, h.1⟩ ⟨b, h.2⟩
    · rw [min_eq_right hab, max_eq_left hab, G.symmetric]
      exact table_getD G ⟨b, h.2⟩ ⟨a, h.1⟩
  · rw [dif_neg h, if_neg (by omega)]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hab, max_eq_left hab]; simp [eq_comm]

/-- **Item 2.** Reader B's normalised graph: `n + P` vertices, `1/M` on every edge and on every padding loop. -/
def normB (S : ScaledGraph) : ReaderB.WGraph where
  n := S.graph.vertices + Pv S.scale (MCGap.table S.graph)
  w i j := if cell S.graph.vertices (MCGap.table S.graph) (min i.val j.val) (max i.val j.val) = true
    then 1 / (Mv S.scale (MCGap.table S.graph) : ℚ) else 0
  symm i j := by rw [min_comm, max_comm]
  nonneg i j := by split_ifs <;> positivity

theorem E_add_P (S : ScaledGraph) :
    MCGap.edgeCount S.graph + Pv S.scale (MCGap.table S.graph) = Mv S.scale (MCGap.table S.graph) := by
  unfold Pv; rw [ecnt_table]; have : MCGap.edgeCount S.graph ≤ Mv S.scale (MCGap.table S.graph) := by
    rw [Mv_eq]; exact le_max_right _ _
  omega

theorem Mv_pos (S : ScaledGraph) : 0 < Mv S.scale (MCGap.table S.graph) := by
  rw [Mv_eq]; exact lt_of_lt_of_le S.scale_pos (le_max_left _ _)

theorem edgeCount_cast (G : Graph) : (MCGap.edgeCount G : ℚ) =
    ∑ u : Fin G.vertices, ∑ v : Fin G.vertices, if u < v ∧ G.adj u v = true then 1 else 0 := by
  unfold MCGap.edgeCount; push_cast; rfl

theorem sum_split (n P : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ i : Fin (n + P), ∑ j : Fin (n + P), f i j =
      (∑ i : Fin n, ∑ j : Fin n, f i j) + (∑ i : Fin n, ∑ k : Fin P, f i (n + k)) +
      ((∑ k : Fin P, ∑ j : Fin n, f (n + k) j) + ∑ k : Fin P, ∑ l : Fin P, f (n + k) (n + l)) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add (fun j : Fin (n + P) => f _ j), Fin.coe_castAdd, Fin.coe_natAdd,
    Finset.sum_add_distrib]

def Fv (G : Graph) (M : ℕ) (a b : ℕ) : ℚ :=
  if a ≤ b then (if (if h : a < G.vertices ∧ b < G.vertices then G.adj ⟨a, h.1⟩ ⟨b, h.2⟩
    else decide (a = b)) = true then 1 / (M : ℚ) else 0) else 0

/-- **Item 3.** -/
theorem normB_total (S : ScaledGraph) : (normB S).total = 1 := by
  have key : (normB S).total = ∑ i : Fin (S.graph.vertices + Pv S.scale (MCGap.table S.graph)),
      ∑ j : Fin (S.graph.vertices + Pv S.scale (MCGap.table S.graph)),
      Fv S.graph (Mv S.scale (MCGap.table S.graph)) i.val j.val := by
    unfold ReaderB.WGraph.total
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    simp only [normB, cellmm, Fv]; rfl
  rw [key, sum_split]
  have hMp : (0 : ℚ) < Mv S.scale (MCGap.table S.graph) := by exact_mod_cast Mv_pos S
  have b2 : (∑ i : Fin S.graph.vertices, ∑ k : Fin (Pv S.scale (MCGap.table S.graph)),
      Fv S.graph (Mv S.scale (MCGap.table S.graph)) i (S.graph.vertices + k)) = 0 := by
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro k _
    have h1 : ¬ ((i : ℕ) < S.graph.vertices ∧ S.graph.vertices + (k : ℕ) < S.graph.vertices) := by omega
    have h2 : (i : ℕ) ≠ S.graph.vertices + k := by omega
    simp [Fv, dif_neg h1, h2]
  have b3 : (∑ k : Fin (Pv S.scale (MCGap.table S.graph)), ∑ j : Fin S.graph.vertices,
      Fv S.graph (Mv S.scale (MCGap.table S.graph)) (S.graph.vertices + k) j) = 0 := by
    apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro j _
    have : ¬ (S.graph.vertices + (k : ℕ) ≤ j) := by omega
    simp only [Fv, if_neg this]
  have b4 : (∑ k : Fin (Pv S.scale (MCGap.table S.graph)), ∑ l : Fin (Pv S.scale (MCGap.table S.graph)),
      Fv S.graph (Mv S.scale (MCGap.table S.graph)) (S.graph.vertices + k) (S.graph.vertices + l)) =
      (Pv S.scale (MCGap.table S.graph) : ℚ) * (1 / (Mv S.scale (MCGap.table S.graph) : ℚ)) := by
    have : ∀ k l : Fin (Pv S.scale (MCGap.table S.graph)),
        Fv S.graph (Mv S.scale (MCGap.table S.graph)) (S.graph.vertices + k) (S.graph.vertices + l) =
        if k = l then 1 / (Mv S.scale (MCGap.table S.graph) : ℚ) else 0 := by
      intro k l
      have h1 : ¬ (S.graph.vertices + (k : ℕ) < S.graph.vertices ∧ S.graph.vertices + (l : ℕ) < S.graph.vertices) := by
        omega
      by_cases hkl : k = l
      · subst hkl; simp [Fv]
      · have : (k : ℕ) ≠ l := Fin.val_ne_of_ne hkl
        simp [Fv, dif_neg h1, hkl, this]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have b1 : (∑ i : Fin S.graph.vertices, ∑ j : Fin S.graph.vertices,
      Fv S.graph (Mv S.scale (MCGap.table S.graph)) i j) =
      (MCGap.edgeCount S.graph : ℚ) * (1 / (Mv S.scale (MCGap.table S.graph) : ℚ)) := by
    rw [edgeCount_cast, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
    simp only [Fv, dif_pos (And.intro i.isLt j.isLt), Fin.eta]
    rcases lt_trichotomy i j with h | rfl | h
    · have : (i : ℕ) ≤ j := h.le
      simp [h, this]
    · simp [S.graph.loopless]
    · have : ¬ (i : ℕ) ≤ j := by have := Fin.lt_def.mp h; omega
      simp [this, not_lt.2 h.le]
  rw [b1, b2, b3, b4, add_zero, zero_add, ← add_mul]
  have hEP : (MCGap.edgeCount S.graph : ℚ) + Pv S.scale (MCGap.table S.graph) = Mv S.scale (MCGap.table S.graph) := by
    exact_mod_cast E_add_P S
  rw [hEP]; field_simp

def Cv (G : Graph) (M : ℕ) (c : ℕ → Bool) (a b : ℕ) : ℚ :=
  if a < b ∧ c a ≠ c b then (if (if h : a < G.vertices ∧ b < G.vertices then G.adj ⟨a, h.1⟩ ⟨b, h.2⟩
    else decide (a = b)) = true then 1 / (M : ℚ) else 0) else 0

theorem cutWeight_normB (S : ScaledGraph)
    (T : Fin (S.graph.vertices + Pv S.scale (MCGap.table S.graph)) → Bool) :
    (normB S).cutWeight T =
      (S.graph.cutSize (fun u => T (Fin.castAdd _ u)) : ℚ) / (Mv S.scale (MCGap.table S.graph) : ℚ) := by
  set c : ℕ → Bool := fun a => if h : a < S.graph.vertices + Pv S.scale (MCGap.table S.graph) then T ⟨a, h⟩ else false
    with hc
  have key : (normB S).cutWeight T = ∑ i : Fin (S.graph.vertices + Pv S.scale (MCGap.table S.graph)),
      ∑ j : Fin (S.graph.vertices + Pv S.scale (MCGap.table S.graph)),
      Cv S.graph (Mv S.scale (MCGap.table S.graph)) c i.val j.val := by
    unfold ReaderB.WGraph.cutWeight
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    have hi : (i : ℕ) < S.graph.vertices + Pv S.scale (MCGap.table S.graph) := i.isLt
    have hj : (j : ℕ) < S.graph.vertices + Pv S.scale (MCGap.table S.graph) := j.isLt
    simp only [normB, cellmm, Cv, hc, hi, hj, dite_true]
    exact if_congr Iff.rfl rfl rfl
  rw [key, sum_split]
  have b2 : (∑ i : Fin S.graph.vertices, ∑ k : Fin (Pv S.scale (MCGap.table S.graph)),
      Cv S.graph (Mv S.scale (MCGap.table S.graph)) c i (S.graph.vertices + k)) = 0 := by
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro k _
    have h1 : ¬ ((i : ℕ) < S.graph.vertices ∧ S.graph.vertices + (k : ℕ) < S.graph.vertices) := by omega
    have h2 : (i : ℕ) ≠ S.graph.vertices + k := by omega
    simp [Cv, h2]
  have b3 : (∑ k : Fin (Pv S.scale (MCGap.table S.graph)), ∑ j : Fin S.graph.vertices,
      Cv S.graph (Mv S.scale (MCGap.table S.graph)) c (S.graph.vertices + k) j) = 0 := by
    apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro j _
    have : ¬ (S.graph.vertices + (k : ℕ) < j ∧ c (S.graph.vertices + k) ≠ c j) := by omega
    simp only [Cv, if_neg this]
  have b4 : (∑ k : Fin (Pv S.scale (MCGap.table S.graph)), ∑ l : Fin (Pv S.scale (MCGap.table S.graph)),
      Cv S.graph (Mv S.scale (MCGap.table S.graph)) c (S.graph.vertices + k) (S.graph.vertices + l)) = 0 := by
    apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro l _
    have h1 : ¬ (S.graph.vertices + (k : ℕ) < S.graph.vertices ∧ S.graph.vertices + (l : ℕ) < S.graph.vertices) := by
      omega
    by_cases hlt : S.graph.vertices + (k : ℕ) < S.graph.vertices + l
    · have hne : (S.graph.vertices + (k : ℕ)) ≠ S.graph.vertices + l := by omega
      simp [Cv, h1, hne]
      intro _ _ h; omega
    · simp [Cv, hlt]
  have b1 : (∑ i : Fin S.graph.vertices, ∑ j : Fin S.graph.vertices,
      Cv S.graph (Mv S.scale (MCGap.table S.graph)) c i j) =
      (S.graph.cutSize (fun u => T (Fin.castAdd _ u)) : ℚ) * (1 / (Mv S.scale (MCGap.table S.graph) : ℚ)) := by
    unfold Graph.cutSize; push_cast
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
    have ci : c i = T (Fin.castAdd _ i) := by
      rw [hc]; simp only [show (i : ℕ) < S.graph.vertices + Pv S.scale (MCGap.table S.graph) by omega, dite_true]; rfl
    have cj : c j = T (Fin.castAdd _ j) := by
      rw [hc]; simp only [show (j : ℕ) < S.graph.vertices + Pv S.scale (MCGap.table S.graph) by omega, dite_true]; rfl
    simp only [Cv, dif_pos (And.intro i.isLt j.isLt), Fin.eta, ci, cj, ← Fin.lt_def]
    by_cases h1 : i < j <;> by_cases h2 : S.graph.adj i j = true <;>
      by_cases h3 : T (Fin.castAdd _ i) = T (Fin.castAdd _ j) <;> simp [h1, h2, h3]
  rw [b1, b2, b3, b4]; ring

theorem cutSize_le_maxCut (G : Graph) (σ : Fin G.vertices → Bool) : G.cutSize σ ≤ G.maxCut :=
  Unweighted.graph_cut_le_max G σ

/-- **Item 4.** -/
theorem normB_maxCut (S : ScaledGraph) :
    (normB S).maxCut = (S.graph.maxCut : ℚ) / (Mv S.scale (MCGap.table S.graph) : ℚ) := by
  have hMp : (0 : ℚ) < Mv S.scale (MCGap.table S.graph) := by exact_mod_cast Mv_pos S
  apply le_antisymm
  · apply Finset.sup'_le
    intro T _
    rw [cutWeight_normB S T]
    apply div_le_div_of_nonneg_right _ hMp.le
    exact_mod_cast cutSize_le_maxCut _ _
  · obtain ⟨σ, hσ⟩ := Unweighted.graph_max_attained S.graph
    let T : Fin (S.graph.vertices + Pv S.scale (MCGap.table S.graph)) → Bool :=
      fun i => if h : i.val < S.graph.vertices then σ ⟨i, h⟩ else false
    have hT : (fun u => T (Fin.castAdd _ u)) = σ := by
      funext u; simp [T, Fin.castAdd]
    refine le_trans ?_ (Finset.le_sup' (normB S).cutWeight (Finset.mem_univ T))
    rw [cutWeight_normB S T, hT, hσ]

theorem encQ_one_div (M : ℕ) (hM : 0 < M) :
    ReaderB.encQ (1 / (M : ℚ)) = ReaderB.encNat 1 ++ ReaderB.encNat M := by
  unfold ReaderB.encQ
  rw [one_div, Rat.inv_natCast_num, Rat.inv_natCast_den, if_neg (by omega),
    Int.sign_eq_one_of_pos (by exact_mod_cast hM)]
  rfl

theorem encQ_zero : ReaderB.encQ 0 = ReaderB.encNat 0 ++ ReaderB.encNat 1 := rfl

theorem ub_wt (M : ℕ) (hM : 0 < M) (b : Bool) (w : List Bool) :
    UGB.ub 0 (wt M b ++ w) = ReaderB.encQ (if b = true then 1 / (M : ℚ) else 0) ++ UGB.ub 0 w := by
  cases b
  · show UGB.ub 0 ((UGB.tk 0 ++ UGB.tk 1) ++ w) = ReaderB.encQ 0 ++ UGB.ub 0 w
    rw [encQ_zero, List.append_assoc, UGB.ub_tk, UGB.ub_tk, List.append_assoc]
  · show UGB.ub 0 ((UGB.tk 1 ++ UGB.tk M) ++ w) = ReaderB.encQ (1 / (M : ℚ)) ++ UGB.ub 0 w
    rw [encQ_one_div M hM, List.append_assoc, UGB.ub_tk, UGB.ub_tk, List.append_assoc]

theorem ub_flatMap {α : Type} (h h' : α → List Bool) (hh : ∀ x w, UGB.ub 0 (h x ++ w) = h' x ++ UGB.ub 0 w) :
    ∀ (L : List α) (w : List Bool), UGB.ub 0 (L.flatMap h ++ w) = L.flatMap h' ++ UGB.ub 0 w
  | [], w => rfl
  | x :: L, w => by
    simp only [List.flatMap_cons, List.append_assoc, hh, ub_flatMap h h' hh L w]

theorem enum_eq (n : ℕ) (F : ℕ → ℕ → List Bool) :
    (List.range n).flatMap (fun i => ((List.range n).filter (fun j => decide (i ≤ j))).flatMap (fun j => F i j)) =
      (ReaderB.pairsLe n).flatMap (fun p => F p.1 p.2) := by
  unfold ReaderB.pairsLe
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.flatMap_assoc]
  apply List.flatMap_congr; intro i _
  rw [List.filter_map, List.flatMap_map, List.flatMap_map]
  congr 1

/-- **Item 5.** -/
theorem ub_stream (S : ScaledGraph) :
    UGB.ub 0 (stream S.graph.vertices S.scale (MCGap.table S.graph)) = ReaderB.encWGraph (normB S) := by
  unfold stream ReaderB.encWGraph
  rw [UGB.ub_tk, ← List.append_nil ((List.range _).flatMap _),
    ub_flatMap _ (fun i => ((List.range (S.graph.vertices + Pv S.scale (MCGap.table S.graph))).filter
        (fun j => decide (i ≤ j))).flatMap (fun j => ReaderB.encQ
          (if cell S.graph.vertices (MCGap.table S.graph) i j = true then 1 / (Mv S.scale (MCGap.table S.graph) : ℚ) else 0)))
      (fun i w => ub_flatMap _ _ (fun j w => ub_wt _ (Mv_pos S) _ w) _ w),
    UGB.ub_nil, List.append_nil, enum_eq]
  congr 1
  apply List.flatMap_congr; intro p hp
  have hle : (p.1 : ℕ) ≤ p.2 := by
    simp only [ReaderB.pairsLe, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hp
    obtain ⟨i, j, hij, rfl⟩ := hp
    exact hij
  simp only [normB, min_eq_left hle, max_eq_right hle]

end MCB
#print axioms MCB.ecnt_table
#print axioms MCB.Mv_eq
#print axioms MCB.normB
#print axioms MCB.normB_total
#print axioms MCB.normB_maxCut
#print axioms MCB.ub_stream
